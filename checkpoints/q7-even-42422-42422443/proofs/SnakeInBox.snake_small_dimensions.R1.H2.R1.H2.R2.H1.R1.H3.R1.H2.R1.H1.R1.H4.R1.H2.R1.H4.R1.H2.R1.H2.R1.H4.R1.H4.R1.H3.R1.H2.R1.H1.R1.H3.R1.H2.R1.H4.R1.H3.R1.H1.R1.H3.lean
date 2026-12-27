import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s32260 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162411) (lf 8560172049193664806954) (lf 77978150488493595035746308)) (node (lf 188431) (lf 136352529055840) (lf 188431) (lf 188431)) (node (lf 1035945575865442498) (lf 1135009369000837178) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16443580645) (lf 7231790286609372577804) (lf 16443580645) (lf 16443580645))) (node (node (lf 83572548509828) (lf 3359067) (lf 9002956961756329164850) (lf 83572548509828)) (node (lf 7046897701) (lf 702645109585575960) (lf 7046897701) (lf 7046897701)) (node (lf 7583965263) (lf 1004400583371014164) (lf 7583965263) (lf 7583965263)) (node (lf 1135037413930598572) (lf 9003056020057410568204) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 114909770817673) (lf 107212048171024) (lf 9003002010946742485066) (lf 114909770817673)) (node (lf 130853629149350) (lf 8043555121041219354652) (lf 130853629149350) (lf 130853629149350)) (node (lf 14832804037) (lf 1004413780866187334) (lf 14832804037) (lf 14832804037)) (node (lf 16712130803) (lf 7748569341049868779540) (lf 16712130803) (lf 16712130803))) (node (node (lf 10330428896601853558792) (lf 981891932828155950) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8120639513) (lf 963864884029227052) (lf 8120639513) (lf 8120639513)) (node (lf 53332555767837) (lf 6789149491433807593480) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980484317) (lf 8117450188125295378468) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 1089541) (lf 3391797) (lf 1044936275599491120) (lf 1089541)) (node (lf 2214797329) (lf 6346382602065745772560) (lf 2214797329) (lf 2214797329)) (node (lf 12101532530700077006856) (lf 138546787385416) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16577798375) (lf 9002749775282748817420) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624500363) (lf 3342691) (lf 7748569360841078079544) (lf 13624500363)) (node (lf 102816082665643) (lf 774702706307989528) (lf 102816082665643) (lf 102816082665643)) (node (lf 62127843385361) (lf 1004418176631062564) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129454063665) (lf 747678905225494548) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161207443) (lf 963859940656201752) (lf 9003074078436385194076) (lf 14161207443)) (node (lf 3959873587) (lf 837755300114546716) (lf 3959873587) (lf 3959873587)) (node (lf 16577650899) (lf 1044957723861254236) (lf 16577650899) (lf 16577650899)) (node (lf 13872528070710125199416) (lf 7453232293481722200100) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10805780617) (lf 107214598438966) (lf 10805780617) (lf 10805780617)) (node (lf 16845856939) (lf 981879284283686956) (lf 16845856939) (lf 16845856939)) (node (lf 1135028616763703452) (lf 936823494652854280) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2023663) (lf 9002947946860493013028) (lf 2023663) (lf 2023663)))) (node (node (node (lf 11074183301) (lf 3547567) (lf 1062960569982206000) (lf 11074183301)) (node (lf 1351717) (lf 9297933711458680799248) (lf 1351717) (lf 1351717)) (node (lf 7315628107) (lf 138546787516512) (lf 7315628107) (lf 7315628107)) (node (lf 8121098345) (lf 990868890009862156) (lf 8121098345) (lf 8121098345))) (node (node (lf 774698310208405636) (lf 3473785) (lf 8560199085085080240196) (lf 774698310208405636)) (node (lf 26941055082509) (lf 9297996766251510611992) (lf 26941055082509) (lf 26941055082509)) (node (lf 102158438020455122562727954) (lf 1062972118746890278) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880243) (lf 990873288056373268) (lf 16577880243) (lf 16577880243))) (node (node (lf 117108257235091) (lf 981891931620196380) (lf 117108257235091) (lf 117108257235091)) (node (lf 3825508373) (lf 9298140883638609985564) (lf 3825508373) (lf 3825508373)) (node (lf 51133398278219) (lf 8707493781512778776584) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056315) (lf 9002776810074652622884) (lf 2056315) (lf 2056315))) (node (node (lf 14698111123) (lf 119859854393416) (lf 14698111123) (lf 14698111123)) (node (lf 516151) (lf 9150422825756193669166) (lf 516151) (lf 516151)) (node (lf 942183) (lf 7453313342881852227592) (lf 942183) (lf 942183)) (node (lf 3219847) (lf 1098969576328527910) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7305658333200028598407) (lf 3408207) (lf 8560118010396182773810) (lf 7305658333200028598407)) (node (lf 1035927981061849222) (lf 79172353982480) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 43435743043599) (lf 1099000913752653832) (lf 43435743043599) (lf 43435743043599)) (node (lf 15906726059) (lf 8707745985290935238668) (lf 15906726059) (lf 15906726059))) (node (node (lf 13892968591) (lf 3506559) (lf 9003074065242245660740) (lf 13892968591)) (node (lf 15906218125) (lf 981868288093667352) (lf 15906218125) (lf 15906218125)) (node (lf 64327135158341) (lf 1062972119552196658) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028069) (lf 8117396136133673811988) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10268893319) (lf 107213927219244) (lf 10268893319) (lf 10268893319)) (node (lf 135802102669479) (lf 9297942734051098345516) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675210) (lf 6125057697579801018376) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14020102025499227619420) (lf 7674647265562168016932) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10537361549) (lf 981901280086278228) (lf 10537361549) (lf 10537361549)) (node (lf 5704818693) (lf 837769591081353270) (lf 5704818693) (lf 5704818693)) (node (lf 1925283) (lf 8560199052099731406856) (lf 1925283) (lf 1925283)) (node (lf 3424537) (lf 9002956955159259398182) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335429) (lf 3375405) (lf 8560226092389193351210) (lf 1335429)) (node (lf 1319055) (lf 138551552344176) (lf 1319055) (lf 1319055)) (node (lf 8486466157489704943750) (lf 1116994970223247418) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906676933) (lf 9002677717688710758412) (lf 15906676933) (lf 15906676933))) (node (node (lf 5033271307) (lf 3318163) (lf 9003056040948131495986) (lf 5033271307)) (node (lf 7046832137) (lf 702645111196188696) (lf 7046832137) (lf 7046832137)) (node (lf 44535523123217) (lf 1004418175557320724) (lf 44535523123217) (lf 44535523123217)) (node (lf 7584210991) (lf 738671705970737172) (lf 7584210991) (lf 7584210991))) (node (node (lf 936836693155233928) (lf 1135014318145765392) (lf 8117513262709334491216) (lf 936836693155233928)) (node (lf 3288719405) (lf 9297933718055750565916) (lf 3288719405) (lf 3288719405)) (node (lf 14295802005) (lf 1099000917913403462) (lf 14295802005) (lf 14295802005)) (node (lf 16577880279) (lf 9002956945263654748180) (lf 16577880279) (lf 16577880279))) (node (node (lf 101715094462613) (lf 107214061568046) (lf 101715094462613) (lf 101715094462613)) (node (lf 136901614297241) (lf 1135001672419442732) (lf 136901614297241) (lf 136901614297241)) (node (lf 8389369941) (lf 8707610875103090622472) (lf 8389369941) (lf 8389369941)) (node (lf 1056879) (lf 7453376408669798318116) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1409392645) (lf 3408183) (lf 936856480001851440) (lf 1409392645)) (node (lf 10805813393) (lf 9150287701274697891856) (lf 10805813393) (lf 10805813393)) (node (lf 1053962173398212802) (lf 113257214640206) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040911015) (lf 8560036924712169029644) (lf 16040911015) (lf 16040911015))) (node (node (lf 24740957921293) (lf 3408241) (lf 9002956965054864048184) (lf 24740957921293)) (node (lf 6862972516324592599178) (lf 8043564126041450856472) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027440272) (lf 1099000915631702052) (lf 14027440272) (lf 14027440272)) (node (lf 111225898279995991998988336) (lf 7748380189865518874644) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 7748434236364146507923) (lf 107212585173016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 133602945163411) (lf 954848888547246108) (lf 133602945163411) (lf 133602945163411)) (node (lf 9076798001593970114710) (lf 1099005867393450088) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775456441) (lf 9002758795676143108132) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1269787) (lf 927848738104918074) (lf 1269787) (lf 1269787)) (node (lf 1532077) (lf 1116987273641721900) (lf 1532077) (lf 1532077)) (node (lf 778331) (lf 1098953083654111240) (lf 778331) (lf 778331)) (node (lf 2105473) (lf 8707854084876131860516) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2617319431) (lf 3293509) (lf 1044949469739221040) (lf 2617319431)) (node (lf 125355399856260) (lf 783705507516235792) (lf 125355399856260) (lf 125355399856260)) (node (lf 7315529797) (lf 122606687084582) (lf 7315529797) (lf 7315529797)) (node (lf 136355080093924) (lf 8560090967907697573900) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1171471) (lf 3219847) (lf 8117504248913009967172) (lf 1171471)) (node (lf 11068262641749675245580) (lf 1134990677303164952) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 133605361361107) (lf 1004411579963850794) (lf 133605361361107) (lf 133605361361107)) (node (lf 2007157) (lf 6789203541226405904404) (lf 2007157) (lf 2007157))) (node (node (lf 117108257235077) (lf 1135014318951071772) (lf 117108257235077) (lf 117108257235077)) (node (lf 1387172460663029796) (lf 1116978477548830748) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 104576584825608357357961242) (lf 6272559592575707807752) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255332411) (lf 891802890870849572) (lf 8255332411) (lf 8255332411))) (node (node (lf 8043618171440365453450) (lf 136352529055816) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 17181376672) (lf 1116988373153153070) (lf 17181376672) (lf 17181376672)) (node (lf 106994141370981130044981282) (lf 8560117987306438590472) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326211) (lf 9002812839971183280166) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1677860873) (lf 3162451) (lf 7453367409167124955186) (lf 1677860873)) (node (lf 2617548809) (lf 927820695592353808) (lf 2617548809) (lf 2617548809)) (node (lf 131405666967755) (lf 1004410478438940684) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846250155) (lf 7674755338759085572108) (lf 16846250155) (lf 16846250155))) (node (node (lf 44533509398537) (lf 878285499884830736) (lf 9003002008747719229510) (lf 44533509398537)) (node (lf 61026184060971) (lf 1116976278525444120) (lf 61026184060971) (lf 61026184060971)) (node (lf 51132995510293) (lf 1004411580903374904) (lf 51132995510293) (lf 51132995510293)) (node (lf 9298276040563618513108) (lf 7305793440084505690132) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14429642899) (lf 1116987276527599660) (lf 14429642899) (lf 14429642899)) (node (lf 1107986675685277846) (lf 7896026213243641315372) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 9224371956382669815962) (lf 6789140484234552836104) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599029) (lf 8707664933691781955620) (lf 16980599029) (lf 16980599029))) (node (node (lf 10805813389) (lf 1135023667417153620) (lf 10805813389) (lf 10805813389)) (node (lf 116561454579844) (lf 100063074910262) (lf 116561454579844) (lf 116561454579844)) (node (lf 8929278100447367282850) (lf 8707800026287440527368) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244315) (lf 882798990016774186) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1335431) (lf 3506477) (lf 8707908131370195288106) (lf 1335431)) (node (lf 1826971) (lf 6715299469142098378768) (lf 1826971) (lf 1826971)) (node (lf 57729796874311) (lf 113257214492744) (lf 57729796874311) (lf 57729796874311)) (node (lf 15369543845) (lf 6567779557548658819084) (lf 15369543845) (lf 15369543845))) (node (node (lf 9597722763) (lf 3473761) (lf 7674728341350577111096) (lf 9597722763)) (node (lf 10920940896786848202760) (lf 6420241640352802766872) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 6510223433) (lf 1098959680724262932) (lf 6510223433) (lf 6510223433)) (node (lf 16040911055) (lf 7305649324896429572116) (lf 16040911055) (lf 16040911055))) (node (node (lf 3422724115) (lf 783715955561054232) (lf 8707854109065387671632) (lf 3422724115)) (node (lf 7583703087) (lf 9150368772665060474908) (lf 7583703087) (lf 7583703087)) (node (lf 134705007206549) (lf 1062972121162809418) (lf 134705007206549) (lf 134705007206549)) (node (lf 9150697582724241866934) (lf 8707908119275567382548) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12416393367) (lf 1135014320159031342) (lf 12416393367) (lf 12416393367)) (node (lf 11584834533905444192282) (lf 954857685445673004) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 139103053766869) (lf 7305676339897124077576) (lf 139103053766869) (lf 139103053766869)) (node (lf 115457138689183988937637950) (lf 9002902910864219226148) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4630814725) (lf 3522871) (lf 1062957271447273520) (lf 4630814725)) (node (lf 1319057) (lf 774698305577123856) (lf 1319057) (lf 1319057)) (node (lf 8634058124478159274122) (lf 9150566961834990714964) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9076870068535266164902) (lf 7305676342096147333132) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 80999653353768227677749252) (lf 3506545) (lf 7453376426261984362564) (lf 80999653353768227677749252)) (node (lf 8633913991695749628042) (lf 7822239225953552613400) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1728595) (lf 1004403883113906214) (lf 1728595) (lf 1728595)) (node (lf 7852679251) (lf 8707628896098669903892) (lf 7852679251) (lf 7852679251))) (node (node (lf 1946361877) (lf 783715955829489692) (lf 1946361877) (lf 1946361877)) (node (lf 1089973376418857106) (lf 1134992876326420508) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16711852185) (lf 6124949611188743929864) (lf 16711852185) (lf 16711852185)) (node (lf 16712114409) (lf 7231889378995314442276) (lf 16712114409) (lf 16712114409))) (node (node (lf 6107127819) (lf 107214866743354) (lf 6107127819) (lf 6107127819)) (node (lf 16980074669) (lf 9298276000423524368428) (lf 16980074669) (lf 16980074669)) (node (lf 1827031) (lf 7674647250169005228040) (lf 1827031) (lf 1827031)) (node (lf 8658034801) (lf 9003074047650059616292) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 10134560903) (lf 3260743) (lf 1044956066809086000) (lf 10134560903)) (node (lf 6912598055) (lf 9150404794865009737744) (lf 6912598055) (lf 6912598055)) (node (lf 7315529741) (lf 1004393985495842824) (lf 7315529741) (lf 7315529741)) (node (lf 16644907238) (lf 8560117989505461846028) (lf 16644907238) (lf 16644907238))) (node (node (lf 9731956875) (lf 3441021) (lf 8117513256112264724548) (lf 9731956875)) (node (lf 11611234469) (lf 9150512885654113337368) (lf 11611234469) (lf 11611234469)) (node (lf 8043744303020015894674) (lf 122608834625584) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121131109) (lf 7748434233061047418900) (lf 8121131109) (lf 8121131109))) (node (node (lf 954846693886673028) (lf 878304193461829676) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93694038668630720082395158) (lf 6862972516317008347180) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510733439131) (lf 7231790284410349322248) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846315739) (lf 990882084149395492) (lf 16846315739) (lf 16846315739))) (node (node (lf 10477894764999764770828) (lf 981897981551394894) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 680003) (lf 9298113871936450363438) (lf 680003) (lf 680003)) (node (lf 1876163) (lf 7674728314962298044424) (lf 1876163) (lf 1876163)) (node (lf 3326217) (lf 8707691956389057855526) (lf 3326217) (lf 3326217)))) (node (node (node (lf 79791760533807327459983364) (lf 3342675) (lf 8560172053591711318066) (lf 79791760533807327459983364)) (node (lf 7046832167) (lf 1116971880478933008) (lf 7046832167) (lf 7046832167)) (node (lf 8781650092566125297862) (lf 1004418175020449804) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8389533805) (lf 9002920912068589207564) (lf 8389533805) (lf 8389533805))) (node (node (lf 82209907429036952849072136) (lf 878304191582781456) (lf 8560226109981379395658) (lf 82209907429036952849072136)) (node (lf 91277957943850287122169894) (lf 9298275989428408090648) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14832804051) (lf 1004411581708681284) (lf 14832804051) (lf 14832804051)) (node (lf 1135041812513980628) (lf 8707745989688981749780) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 7896026202252887867526) (lf 878301994572759086) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 466999) (lf 9150404810258172526636) (lf 466999) (lf 466999)) (node (lf 68725987057755) (lf 7674584199774221926408) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224719069) (lf 7674674287159932289060) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14832345237) (lf 1117010368419266646) (lf 14832345237) (lf 14832345237)) (node (lf 1630279) (lf 1116992771199860790) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 9003001974662858768392) (lf 7047258181) (lf 7047258181)) (node (lf 3490077) (lf 1062942977795948586) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597579) (lf 3440943) (lf 1044932977064558640) (lf 1597579)) (node (lf 999887088542466190) (lf 684626314640162832) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 44535120437257) (lf 1135023662652096584) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274567) (lf 7453223273088327909388) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476787339) (lf 3162467) (lf 9002893914660080746552) (lf 11476787339)) (node (lf 32438613270539) (lf 7822194189957278826520) (lf 32438613270539) (lf 32438613270539)) (node (lf 6510223377) (lf 1004410480049553444) (lf 6510223377) (lf 6510223377)) (node (lf 62129856913489) (lf 8117306064141126238228) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10403094675) (lf 107212584845336) (lf 8707854110164899299410) (lf 10403094675)) (node (lf 62125695672337) (lf 819740901605031964) (lf 62125695672337) (lf 62125695672337)) (node (lf 65426781003847) (lf 1004423677276291154) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955258445950943288) (lf 747687701318516772) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 101715094446217) (lf 954870335600754742) (lf 101715094446217) (lf 101715094446217)) (node (lf 12550824107) (lf 963864884700430380) (lf 12550824107) (lf 12550824107)) (node (lf 138553297944788) (lf 828737101985349640) (lf 138553297944788) (lf 138553297944788)) (node (lf 2105567) (lf 8707773020082839044132) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13221568645) (lf 3473723) (lf 1062958370958917680) (lf 13221568645)) (node (lf 1351843) (lf 8043555114444149587984) (lf 1351843) (lf 1351843)) (node (lf 5436432397) (lf 1135023662652325972) (lf 5436432397) (lf 5436432397)) (node (lf 8121032807) (lf 828739301008605196) (lf 8121032807) (lf 8121032807))) (node (node (lf 95117487743109) (lf 3375481) (lf 9002902928456405270596) (lf 95117487743109)) (node (lf 59926672416811) (lf 7822257240352062128152) (lf 59926672416811) (lf 59926672416811)) (node (lf 50033618214931) (lf 1004417077253636134) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846332147) (lf 882786895388868628) (lf 16846332147) (lf 16846332147))) (node (node (lf 1946329093) (lf 107212853280796) (lf 1946329093) (lf 1946329093)) (node (lf 7852204083) (lf 954848889352650780) (lf 7852204083) (lf 7852204083)) (node (lf 136353804877976) (lf 7231754255613330292744) (lf 136353804877976) (lf 136353804877976)) (node (lf 141303956185273) (lf 7748398213060121411620) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10537361547) (lf 113262784528456) (lf 10537361547) (lf 10537361547)) (node (lf 2072733) (lf 837765193034842158) (lf 2072733) (lf 2072733)) (node (lf 12987084341976450695200) (lf 8707664918298619166728) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105597) (lf 882796790993518630) (lf 2105597) (lf 2105597)))) (node (node (node (lf 13355835527) (lf 3424585) (lf 1099005860212703280) (lf 13355835527)) (node (lf 100617059360903) (lf 9150422809263519252496) (lf 100617059360903) (lf 100617059360903)) (node (lf 7315628045) (lf 1004418174752014344) (lf 7315628045) (lf 7315628045)) (node (lf 7181262891) (lf 7453367388276404027404) (lf 7181262891) (lf 7181262891))) (node (node (lf 11745222795) (lf 3359103) (lf 8707854102468317904964) (lf 11745222795)) (node (lf 130303739125901) (lf 954846690329395224) (lf 130303739125901) (lf 130303739125901)) (node (lf 1744981) (lf 134155384815664) (lf 1744981) (lf 1744981)) (node (lf 112434676557187077582389332) (lf 9002812830075578630164) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 3691192343) (lf 954870334929666092) (lf 3691192343) (lf 3691192343)) (node (lf 101717107957927) (lf 7895990184446622285868) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003407855819) (lf 8117233999950018412552) (lf 138003407855819) (lf 138003407855819)) (node (lf 2072701) (lf 6789203550022498926628) (lf 2072701) (lf 2072701))) (node (node (lf 10478164980977407000588) (lf 113262784806990) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1728707) (lf 1135002771931267118) (lf 1728707) (lf 1728707)) (node (lf 1892547) (lf 7674737322161552801800) (lf 1892547) (lf 1892547)) (node (lf 3522833) (lf 8560172046994641551398) (lf 3522833) (lf 3522833)))) (node (node (node (lf 684626317392527492) (lf 3424599) (lf 9002920932959310135346) (lf 684626317392527492)) (node (lf 3825606693) (lf 6346382606463792283672) (lf 3825606693) (lf 3825606693)) (node (lf 8781650092016033906830) (lf 1099000914021089292) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 138554371817700) (lf 8117513225325939146764) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 114908697059465) (lf 954870333050617872) (lf 8560235117180634153034) (lf 114908697059465)) (node (lf 131403384971431) (lf 774704902646890524) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510330785989) (lf 1004423676336767044) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121147447) (lf 9002902902068126203924) (lf 8121147447) (lf 8121147447))) (node (node (lf 31337759285257) (lf 927848737299611694) (lf 31337759285257) (lf 31337759285257)) (node (lf 8120639543) (lf 837764096207568940) (lf 8120639543) (lf 8120639543)) (node (lf 6241869853) (lf 8707601867903835865096) (lf 6241869853) (lf 6241869853)) (node (lf 17249050845) (lf 7305793448880598712356) (lf 17249050845) (lf 17249050845))) (node (node (lf 270359) (lf 1117012567442522202) (lf 270359) (lf 270359)) (node (lf 98531217785703672605851654) (lf 954865381221662778) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564549) (lf 6051198665889813790732) (lf 7852564549) (lf 7852564549)) (node (lf 3490079) (lf 7748434245155675324458) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 1106053) (lf 3244331) (lf 8560181056392919564330) (lf 1106053)) (node (lf 86441664369572614215221262) (lf 138551552344160) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 963883583311200390) (lf 954865383100809274) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15638241477) (lf 7453151215494289850380) (lf 15638241477) (lf 15638241477))) (node (node (lf 1138699) (lf 3391835) (lf 8560280139982768406578) (lf 1138699)) (node (lf 7046733833) (lf 7822122132363240767512) (lf 7046733833) (lf 7046733833)) (node (lf 5436465169) (lf 1004410478975811604) (lf 5436465169) (lf 5436465169)) (node (lf 138554371768492) (lf 9003074034455920082956) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 720655664502898824) (lf 89619862257680) (lf 8707908148962381332554) (lf 720655664502898824)) (node (lf 130853629149326) (lf 774704904257503260) (lf 130853629149326) (lf 130853629149326)) (node (lf 16443482325) (lf 1004418178912763974) (lf 16443482325) (lf 16443482325)) (node (lf 16712130791) (lf 8560226080294565445652) (lf 16712130791) (lf 16712130791))) (node (node (lf 10330428900450345598984) (lf 95668451147822) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8120639513) (lf 94564443029548) (lf 8120639513) (lf 8120639513)) (node (lf 8389402717) (lf 7231871349203642138632) (lf 8389402717) (lf 8389402717)) (node (lf 9445872513900345131228) (lf 8560172045895129923620) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 872488965) (lf 3424565) (lf 1098979471933243440) (lf 872488965)) (node (lf 6509830169) (lf 6420169578360718196752) (lf 6509830169) (lf 6509830169)) (node (lf 1663051) (lf 136347495825480) (lf 1663051) (lf 1663051)) (node (lf 15638257863) (lf 747674507178983436) (lf 15638257863) (lf 15638257863))) (node (node (lf 1155085) (lf 3211625) (lf 8560226100085774745656) (lf 1155085)) (node (lf 96218878664843) (lf 9150359763266782461976) (lf 96218878664843) (lf 96218878664843)) (node (lf 62128917192721) (lf 1004423674189283364) (lf 62128917192721) (lf 62128917192721)) (node (lf 111225898279995991999184976) (lf 6567788569145960087572) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 12013756563) (lf 963877532842246168) (lf 9003074085033454960744) (lf 12013756563)) (node (lf 7717969971) (lf 9150422815860589019164) (lf 7717969971) (lf 7717969971)) (node (lf 14430134423) (lf 1062972122370768988) (lf 14430134423) (lf 14430134423)) (node (lf 16712130805) (lf 7674593222366639472676) (lf 16712130805) (lf 16712130805))) (node (node (lf 12416458905) (lf 1116999922186387510) (lf 12416458905) (lf 12416458905)) (node (lf 16845856923) (lf 9150566939844758159404) (lf 16845856923) (lf 16845856923)) (node (lf 138553297895580) (lf 990866690986606600) (lf 138553297895580) (lf 138553297895580)) (node (lf 2023647) (lf 8117513238520078680100) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13221666949) (lf 3178821) (lf 1098989367538040880) (lf 13221666949)) (node (lf 368677) (lf 6862972500923845558288) (lf 368677) (lf 368677)) (node (lf 6241738765) (lf 1135043453861691488) (lf 6241738765) (lf 6241738765)) (node (lf 7584161865) (lf 1044912086343614476) (lf 7584161865) (lf 7584161865))) (node (node (lf 774704907479523466) (lf 3506553) (lf 8707773037675025088580) (lf 774704907479523466)) (node (lf 59926672416805) (lf 954846689523990552) (lf 59926672416805) (lf 59926672416805)) (node (lf 120410953392339) (lf 1099000915765919782) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846315731) (lf 1044916484390125588) (lf 16846315731) (lf 16846315731))) (node (node (lf 117108525670547) (lf 107212853477404) (lf 117108525670547) (lf 117108525670547)) (node (lf 7852204069) (lf 85769423945756) (lf 7852204069) (lf 7852204069)) (node (lf 51133398278171) (lf 9002641686692668473352) (lf 51133398278171) (lf 51133398278171)) (node (lf 8389615731) (lf 801730896981262372) (lf 8389615731) (lf 8389615731))) (node (node (lf 12550627467) (lf 13087014984) (lf 12550627467) (lf 12550627467)) (node (lf 516143) (lf 954858784151896110) (lf 516143) (lf 516143)) (node (lf 843843) (lf 7674674271766769500168) (lf 843843) (lf 843843)) (node (lf 3227907) (lf 7231925408891845099558) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1122313) (lf 3440975) (lf 8707691962986127622194) (lf 1122313)) (node (lf 8486322024707295297670) (lf 1116971880478736400) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100949364644900102929465358) (lf 1004384090159480844) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943819) (lf 9002893890470824935436) (lf 16040943819) (lf 16040943819))) (node (node (lf 1187857) (lf 3539327) (lf 8560199086184591867974) (lf 1187857)) (node (lf 1062944631225090188) (lf 9150566928849641881624) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 46734814781461) (lf 1098976173398679602) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104933028053) (lf 8560117993903508357140) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12282175639) (lf 94568939651116) (lf 12282175639) (lf 12282175639)) (node (lf 100617327796375) (lf 6863008545114027376684) (lf 100617327796375) (lf 100617327796375)) (node (lf 8191345281055680184474) (lf 6272631650169745866760) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14020102025499227553884) (lf 7748434241857140441124) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 121506572230797) (lf 116561319559252) (lf 121506572230797) (lf 121506572230797)) (node (lf 97926681115941660810297348) (lf 9150422830154240180278) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 9002920909869565952008) (lf 1990851) (lf 1990851)) (node (lf 3473689) (lf 9003001991155533185062) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1597573) (lf 3391789) (lf 8707800044979138199594) (lf 1597573)) (node (lf 1826977) (lf 1135043458626453624) (lf 1826977) (lf 1826977)) (node (lf 44535120453701) (lf 1135009369001164858) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676901) (lf 6125057699778824273932) (lf 15906676901) (lf 15906676901))) (node (node (lf 2885804043) (lf 3375457) (lf 9003074055346641010738) (lf 2885804043)) (node (lf 7046897673) (lf 702645112269930520) (lf 7046897673) (lf 7046897673)) (node (lf 62128917192783) (lf 1004423673115541524) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449731119) (lf 6567779561946705330196) (lf 7449731119) (lf 7449731119))) (node (node (lf 936836693155217544) (lf 878287699444989976) (lf 8560235120479169036368) (lf 936836693155217544)) (node (lf 26941189365777) (lf 783712101901647900) (lf 26941189365777) (lf 26941189365777)) (node (lf 16443416725) (lf 1004417079669555274) (lf 16443416725) (lf 16443416725)) (node (lf 16577880247) (lf 8560280123490093989908) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268893333) (lf 1116988376039227438) (lf 10268893333) (lf 10268893333)) (node (lf 16711622809) (lf 7822347323339725979692) (lf 16711622809) (lf 16711622809)) (node (lf 6241820701) (lf 9002758780282980319240) (lf 6241820701) (lf 6241820701)) (node (lf 1007735) (lf 7674737337554715590692) (lf 1007735) (lf 1007735)))) (node (node (node (lf 2483134469) (lf 3424567) (lf 945863679390810160) (lf 2483134469)) (node (lf 1319069) (lf 6420241635954756255760) (lf 1319069) (lf 1319069)) (node (lf 981897982089117834) (lf 1117005965339525198) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577781959) (lf 8707610877302113878028) (lf 16577781959) (lf 16577781959))) (node (node (lf 1946296333) (lf 3441009) (lf 8707908139066776682552) (lf 1946296333)) (node (lf 8633913991695816810658) (lf 783709904489005080) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 14027440272) (lf 1004396186532397094) (lf 14027440272) (lf 14027440272)) (node (lf 111225898279995991730552880) (lf 8560036929110215540756) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1220629) (lf 1116999920173121560) (lf 1220629) (lf 1220629)) (node (lf 837769598262853778) (lf 85768350007324) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16711868629) (lf 1099008066416705644) (lf 16711868629) (lf 16711868629)) (node (lf 16712130745) (lf 765702099828031524) (lf 16712130745) (lf 16712130745))) (node (node (lf 3959660571) (lf 954870335869190202) (lf 3959660571) (lf 3959660571)) (node (lf 1532061) (lf 1135001672419639340) (lf 1532061) (lf 1532061)) (node (lf 778327) (lf 6789203534629336137736) (lf 778327) (lf 778327)) (node (lf 8658067577) (lf 9003001990056021557284) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4764803079) (lf 3342661) (lf 1062963868517138480) (lf 4764803079)) (node (lf 1026915284114751620) (lf 9150368766067990708240) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436383245) (lf 122608834625599) (lf 5436383245) (lf 5436383245)) (node (lf 136355080093924) (lf 9002812825677532119052) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 3154255887) (lf 3375485) (lf 8560226106682844512324) (lf 3154255887)) (node (lf 11068532859376786292772) (lf 7822347312344609701912) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 120410819158163) (lf 1044957720505810986) (lf 120410819158163) (lf 120410819158163)) (node (lf 8121131123) (lf 7231925398996240449556) (lf 8121131123) (lf 8121131123))) (node (node (lf 702645114753925252) (lf 783720904101576748) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1387172460663029780) (lf 1134992876326748188) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 104576584825608357357895706) (lf 666607514862911496) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255135803) (lf 909817289648767012) (lf 8255135803) (lf 8255135803))) (node (node (lf 1286173) (lf 138551552344136) (lf 1286173) (lf 1286173)) (node (lf 1597507) (lf 1135002771931070510) (lf 1597507) (lf 1597507)) (node (lf 1892581) (lf 8707691939896383438856) (lf 1892581) (lf 1892581)) (node (lf 3482023) (lf 7231952430489609371686) (lf 3482023) (lf 3482023)))) (node (node (node (lf 40133852274697) (lf 3195219) (lf 7674728338052042227762) (lf 40133852274697)) (node (lf 7046750245) (lf 954842292282884112) (lf 7046750245) (lf 7046750245)) (node (lf 114912858300559) (lf 1004411577950584844) (lf 114912858300559) (lf 114912858300559)) (node (lf 15772246187) (lf 8117477196528920117260) (lf 15772246187) (lf 15772246187))) (node (node (lf 82209907356971112272592904) (lf 878287698908119056) (lf 8707908146763358076998) (lf 82209907356971112272592904)) (node (lf 26941189316623) (lf 1134990677303361560) (lf 26941189316623) (lf 26941189316623)) (node (lf 64327672045589) (lf 1004418177973239864) (lf 64327672045589) (lf 64327672045589)) (node (lf 1135043461982863588) (lf 7453367392674450538516) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12282159239) (lf 1116999921515298860) (lf 12282159239) (lf 12282159239)) (node (lf 1107986675685179542) (lf 8043600165833586163756) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1810525) (lf 7231862342004387381256) (lf 1810525) (lf 1810525)) (node (lf 139105067180253) (lf 9002812838871671652388) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121506840682637) (lf 981902379597906006) (lf 121506840682637) (lf 121506840682637)) (node (lf 125357547602052) (lf 1116992771199664182) (lf 125357547602052) (lf 125357547602052)) (node (lf 1876069) (lf 9002947931467330224136) (lf 1876069) (lf 1876069)) (node (lf 3375389) (lf 891806189405732906) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1597575) (lf 3522861) (lf 828760191729549360) (lf 1597575)) (node (lf 1237135) (lf 6862873421732043227152) (lf 1237135) (lf 1237135)) (node (lf 44535120453641) (lf 116554675683400) (lf 44535120453641) (lf 44535120453641)) (node (lf 9003074085041038983332) (lf 6789140486433576091660) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10403029131) (lf 3490145) (lf 7748515317645549535288) (lf 10403029131)) (node (lf 10920940896786848186376) (lf 6715389545532692463640) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 7583965257) (lf 1099000914557960212) (lf 7583965257) (lf 7583965257)) (node (lf 16040911023) (lf 7453223277486374420500) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570207763) (lf 878297595049787416) (lf 9003002014245277368400) (lf 5570207763)) (node (lf 62125695688721) (lf 9297942725255005323292) (lf 62125695688721) (lf 62125695688721)) (node (lf 134704470204565) (lf 1004423677142073424) (lf 134704470204565) (lf 134704470204565)) (node (lf 2039929) (lf 9003056024455457079316) (lf 2039929) (lf 2039929))) (node (node (lf 88520954912905) (lf 878304194132918326) (lf 88520954912905) (lf 88520954912905)) (node (lf 11585104751532957909034) (lf 954857686519414828) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 121510733455517) (lf 8560054936911655288840) (lf 121510733455517) (lf 121510733455517)) (node (lf 2105595) (lf 7674755351953225105444) (lf 2105595) (lf 2105595)))) (node (node (node (lf 9463472261) (lf 3359035) (lf 1098986069003108400) (lf 9463472261)) (node (lf 303139) (lf 7600833256674315042832) (lf 303139) (lf 303139)) (node (lf 5436432453) (lf 9298140914424935563348) (lf 5436432453) (lf 5436432453)) (node (lf 1908841) (lf 7674611223571009454092) (lf 1908841) (lf 1908841))) (node (node (lf 86321394720907) (lf 3539313) (lf 7674737355146901635140) (lf 86321394720907)) (node (lf 1417261) (lf 819738702581776408) (lf 1417261) (lf 1417261)) (node (lf 50033618231379) (lf 1004410480183771174) (lf 50033618231379) (lf 50033618231379)) (node (lf 7852679219) (lf 9002776801278559600660) (lf 7852679219) (lf 7852679219))) (node (node (lf 46731190542357) (lf 878297595318222876) (lf 46731190542357) (lf 46731190542357)) (node (lf 8929061901273685835922) (lf 927827291588378652) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16644751572) (lf 6272523563778688778248) (lf 16644751572) (lf 16644751572)) (node (lf 136905641238713) (lf 7305676355290286866468) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6107389979) (lf 107214866874426) (lf 6107389979) (lf 6107389979)) (node (lf 16980074653) (lf 7822239238048180518958) (lf 16980074653) (lf 16980074653)) (node (lf 1827023) (lf 7748434226463977652232) (lf 1827023) (lf 1827023)) (node (lf 8658034785) (lf 765703199339659302) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 11208302727) (lf 3293511) (lf 1062970465587003440) (lf 11208302727)) (node (lf 3691307015) (lf 837748700360425488) (lf 3691307015) (lf 3691307015)) (node (lf 7315628101) (lf 1004410478170505224) (lf 7315628101) (lf 7315628101)) (node (lf 16644907236) (lf 8707691942095406694412) (lf 16644907236) (lf 16644907236))) (node (node (lf 9731956871) (lf 3473789) (lf 8707809066472044118084) (lf 9731956871)) (node (lf 95119232770189) (lf 9298086838244058185752) (lf 95119232770189) (lf 95119232770189)) (node (lf 8929188018558074372242) (lf 122609505796144) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121131093) (lf 8117369114535909539860) (lf 8121131093) (lf 8121131093))) (node (node (lf 954848892909928580) (lf 107213927022636) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 93696104730989123407855654) (lf 783720897994670124) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138003542139083) (lf 7305577260705321746440) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846250203) (lf 1044925280483147812) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127537679366701088780) (lf 113260637192270) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1614019) (lf 963865985285799982) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 8560172030501967134728) (lf 1876131) (lf 1876131)) (node (lf 3178765) (lf 7453367402570055188518) (lf 3178765) (lf 3178765)))) (node (node (node (lf 84122371432583) (lf 3424597) (lf 9002893911361545863218) (lf 84122371432583)) (node (lf 3825524745) (lf 1134986279256850448) (lf 3825524745) (lf 3825524745)) (node (lf 8191291231262545068174) (lf 1004423672578670604) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727060930605) (lf 8117504218126684389388) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 82209907429036952849055752) (lf 107212047974416) (lf 8707800062571324244042) (lf 82209907429036952849055752)) (node (lf 91277957943850287122169870) (lf 6420241642551826022428) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14295916741) (lf 1004413780731969604) (lf 14295916741) (lf 14295916741)) (node (lf 1135043461982748884) (lf 9002893894868871446548) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1253401) (lf 837765199141748782) (lf 1253401) (lf 1253401)) (node (lf 3825655833) (lf 9297978762848117375020) (lf 3825655833) (lf 3825655833)) (node (lf 53332555816989) (lf 7748371176069194350600) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249050869) (lf 8560118002699601379364) (lf 17249050869) (lf 17249050869))) (node (node (lf 14832345229) (lf 1135024766928781398) (lf 14832345229) (lf 14832345229)) (node (lf 47834058006599) (lf 1116992771199991862) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047258149) (lf 8707908112678497615880) (lf 7047258149) (lf 7047258149)) (node (lf 3522845) (lf 6789203553321033809962) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335443) (lf 3457327) (lf 1062947375842476080) (lf 1335443)) (node (lf 2214830105) (lf 684626315713904656) (lf 2214830105) (lf 2214830105)) (node (lf 57729259970569) (lf 119853210615880) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274535) (lf 7674584201973245181964) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624270987) (lf 3195235) (lf 7674737348549831868472) (lf 13624270987)) (node (lf 58827831877675) (lf 7895981166252251250712) (lf 58827831877675) (lf 58827831877675)) (node (lf 7583965201) (lf 1004411579561197604) (lf 7583965201) (lf 7583965201)) (node (lf 62129722695761) (lf 8560027921910960783380) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013707411) (lf 927848735823216664) (lf 9003002015344788996178) (lf 12013707411)) (node (lf 7583703057) (lf 9150404801462079504412) (lf 7583703057) (lf 7583703057)) (node (lf 12618104422856248672278) (lf 1044957723190165586) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872528070710259515448) (lf 6567788577942053109796) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10268876937) (lf 963877534855512118) (lf 10268876937) (lf 10268876937)) (node (lf 12550824091) (lf 963864885774172204) (lf 12550824091) (lf 12550824091)) (node (lf 121510666338460) (lf 882780298319101960) (lf 121510666338460) (lf 121510666338460)) (node (lf 2056439) (lf 9002920925262728740900) (lf 2056439) (lf 2056439)))) (node (node (node (lf 10000375941) (lf 3506491) (lf 936859778536783920) (lf 10000375941)) (node (lf 1368227) (lf 774698307187736592) (lf 1368227) (lf 1368227)) (node (lf 6241738821) (lf 1117012562409160794) (lf 6241738821) (lf 6241738821)) (node (lf 7047274569) (lf 882782497342357516) (lf 7047274569) (lf 7047274569))) (node (node (lf 95118293082253) (lf 3408249) (lf 7674755369545411149892) (lf 95118293082253)) (node (lf 24741897609229) (lf 837753100017549336) (lf 24741897609229) (lf 24741897609229)) (node (lf 102158438020456222141603906) (lf 1004418176765280294) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16443662547) (lf 909808493555744788) (lf 16443662547) (lf 16443662547))) (node (node (lf 5704491029) (lf 927848736091652124) (lf 5704491029) (lf 5704491029)) (node (lf 3422855189) (lf 954848890426392604) (lf 3422855189) (lf 3422855189)) (node (lf 16644751512) (lf 7305541231908302716936) (lf 16644751512) (lf 16644751512)) (node (lf 17249018041) (lf 8117333094534983532580) (lf 17249018041) (lf 17249018041))) (node (node (lf 12550643867) (lf 116553870278691) (lf 12550643867) (lf 12550643867)) (node (lf 16979959965) (lf 7822257252446690033710) (lf 16979959965) (lf 16979959965)) (node (lf 106390194929471084095471648) (lf 9002812823478508863496) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105593) (lf 936839987327270950) (lf 2105593) (lf 2105593)))) (node (node (node (lf 11208417415) (lf 3457353) (lf 1099008059235991600) (lf 11208417415)) (node (lf 819750800901554310) (lf 9297996761853464100880) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1695823) (lf 1004423672310235144) (lf 1695823) (lf 1695823)) (node (lf 16040960235) (lf 7674728317161321299980) (lf 16040960235) (lf 16040960235))) (node (node (lf 13892706443) (lf 3383707) (lf 9003002007648207601732) (lf 13892706443)) (node (lf 11611185293) (lf 954846691403137048) (lf 11611185293) (lf 11611185293)) (node (lf 51132995625029) (lf 1004410480989077554) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104933028083) (lf 7231952420594004721684) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5838675991) (lf 963877534184423468) (lf 5838675991) (lf 5838675991)) (node (lf 101717107957911) (lf 783720899605282860) (lf 101717107957911) (lf 101717107957911)) (node (lf 120410684874907) (lf 8559955857719852957704) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329366109) (lf 7231925407792333471780) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10478164982626875768844) (lf 1117005970372755534) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1613893) (lf 1116988373153480750) (lf 1613893) (lf 1613893)) (node (lf 1892515) (lf 8560181037701221892104) (lf 1892515) (lf 1892515)) (node (lf 3326229) (lf 9002893904764476096550) (lf 3326229) (lf 3326229)))) (node (node (node (lf 79174032212100) (lf 3473751) (lf 9002947954557074407474) (lf 79174032212100)) (node (lf 3288637449) (lf 6420169582758764707864) (lf 3288637449) (lf 3288637449)) (node (lf 1712209) (lf 1004392886789505044) (lf 1712209) (lf 1712209)) (node (lf 1135037413930598572) (lf 8560280119092047478796) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 88520417976457) (lf 963877532305375248) (lf 9002956974950468698186) (lf 88520417976457)) (node (lf 131403384971407) (lf 7600833263271384809500) (lf 131403384971407) (lf 131403384971407)) (node (lf 134705007206611) (lf 1044957722250641476) (lf 134705007206611) (lf 134705007206611)) (node (lf 7986896951) (lf 8560199058696801173524) (lf 7986896951) (lf 7986896951))) (node (node (lf 84626873552489231146975240) (lf 954858789453594670) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 66524279136281) (lf 9150422824656682041388) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718605853) (lf 9002749773083725561864) (lf 68725718605853) (lf 68725718605853)) (node (lf 139104664527069) (lf 7453367401470543560740) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 270351) (lf 1135026965952036954) (lf 270351) (lf 270351)) (node (lf 98531217821732469624815622) (lf 102261024423994) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564517) (lf 6124985642184786214924) (lf 7852564517) (lf 7852564517)) (node (lf 3522847) (lf 8117369126630537445418) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 1138821) (lf 3309867) (lf 8707755008982864412714) (lf 1138821)) (node (lf 1319067) (lf 136352529055856) (lf 1319067) (lf 1319067)) (node (lf 1035941177349128326) (lf 102262098362426) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15638241445) (lf 8559955859918876213260) (lf 15638241445) (lf 15638241445))) (node (node (lf 1006739467) (lf 3473755) (lf 9003001997752602951730) (lf 1006739467)) (node (lf 3825606665) (lf 7895909108658213191704) (lf 3825606665) (lf 3825606665)) (node (lf 53331750412361) (lf 1004411578487455764) (lf 53331750412361) (lf 53331750412361)) (node (lf 1957999) (lf 6125057704176870785044) (lf 1957999) (lf 1957999))) (node (node (lf 7674566190327676371080) (lf 107212048302096) (lf 9003056054142271029322) (lf 7674566190327676371080)) (node (lf 130853629116558) (lf 774704905331245084) (lf 130853629116558) (lf 130853629116558)) (node (lf 14832803989) (lf 1004423676470984774) (lf 14832803989) (lf 14832803989)) (node (lf 16712130775) (lf 8707800032884510294036) (lf 16712130775) (lf 16712130775))) (node (node (lf 10330428900450345582600) (lf 107214061436974) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12416639129) (lf 94565516771372) (lf 12416639129) (lf 12416639129)) (node (lf 6510321693) (lf 7674593206973476683784) (lf 6510321693) (lf 6510321693)) (node (lf 1056891) (lf 8707745998485074772004) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1409359877) (lf 3506485) (lf 891820483057057840) (lf 1409359877)) (node (lf 6509830161) (lf 702640711539064848) (lf 6509830161) (lf 6509830161)) (node (lf 6107553867) (lf 138546787516488) (lf 6107553867) (lf 6107553867)) (node (lf 15638257831) (lf 6567788564747913576460) (lf 15638257831) (lf 15638257831))) (node (node (lf 1946263563) (lf 3285391) (lf 8707800052675719594040) (lf 1946263563)) (node (lf 102815948431499) (lf 9297933715856727310360) (lf 102815948431499) (lf 102815948431499)) (node (lf 1712334) (lf 1044957720103157796) (lf 1712334) (lf 1712334)) (node (lf 111225898279995991999184944) (lf 6789149498030877360148) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 14161240211) (lf 981891931351760920) (lf 14161240211) (lf 14161240211)) (node (lf 102816619585683) (lf 9297996768450533867548) (lf 102816619585683) (lf 102816619585683)) (node (lf 16577650887) (lf 1099000919389798492) (lf 16577650887) (lf 16577650887)) (node (lf 136905775554745) (lf 8560036937906308562980) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12416393353) (lf 1135014320695902262) (lf 12416393353) (lf 12416393353)) (node (lf 102816351084699) (lf 9298140892434703007788) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826911) (lf 1044909887320358920) (lf 1826911) (lf 1826911)) (node (lf 1958111) (lf 9002956954059747770404) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13221798021) (lf 3195205) (lf 945870276460675120) (lf 13221798021)) (node (lf 94569074278532) (lf 783705504831881232) (lf 94569074278532) (lf 94569074278532)) (node (lf 7315480589) (lf 1135043453861691504) (lf 7315480589) (lf 7315480589)) (node (lf 8121032777) (lf 1062926485121531916) (lf 8121032777) (lf 8121032777))) (node (node (lf 774704907278172292) (lf 3539321) (lf 9002920942854914785348) (lf 774704907278172292)) (node (lf 59926672416781) (lf 83569326751768) (lf 59926672416781) (lf 59926672416781)) (node (lf 133605092925651) (lf 122606955397162) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846315699) (lf 1062930883168043028) (lf 16846315699) (lf 16846315699))) (node (node (lf 86321931657349) (lf 107212853608476) (lf 86321931657349) (lf 86321931657349)) (node (lf 7852204053) (lf 1116978477548699676) (lf 7852204053) (lf 7852204053)) (node (lf 67626072694859) (lf 6051198663690790535176) (lf 67626072694859) (lf 67626072694859)) (node (lf 8389615707) (lf 828752495148138532) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698111115) (lf 10939662408) (lf 14698111115) (lf 14698111115)) (node (lf 1515681) (lf 95663954657326) (lf 1515681) (lf 1515681)) (node (lf 843811) (lf 7748461248061741924360) (lf 843811) (lf 843811)) (node (lf 3285391) (lf 8560090982201348735014) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13745036271623) (lf 3457359) (lf 9002839868166017318962) (lf 13745036271623)) (node (lf 3288653861) (lf 1134986279256653840) (lf 3288653861) (lf 3288653861)) (node (lf 100949364644900102929432590) (lf 1004393985764278284) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943787) (lf 8560181039900245147660) (lf 16040943787) (lf 16040943787))) (node (node (lf 26939175837705) (lf 95668450910254) (lf 8560226107782356140102) (lf 26939175837705)) (node (lf 1433647) (lf 9298140881439586730008) (lf 1433647) (lf 1433647)) (node (lf 64327135158293) (lf 1099000916571226162) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905641205973) (lf 8707691946493453205524) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14429659287) (lf 94565516730412) (lf 14429659287) (lf 14429659287)) (node (lf 828762948696850582) (lf 819749695013699628) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 9224371956933029675162) (lf 738665108900970504) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14020102025498824900700) (lf 8117369123332002562084) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 14832345243) (lf 116561319690324) (lf 14832345243) (lf 14832345243)) (node (lf 125908377182341) (lf 954863182198407222) (lf 125908377182341) (lf 125908377182341)) (node (lf 1990819) (lf 7748569334452799012872) (lf 1990819) (lf 1990819)) (node (lf 3490073) (lf 8707908129171172032550) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1138823) (lf 3440941) (lf 9002956957358282653738) (lf 1138823)) (node (lf 1269911) (lf 5756068777307456864272) (lf 1269911) (lf 1269911)) (node (lf 57729259987013) (lf 954876376337989704) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547845) (lf 6272631652368769122316) (lf 16443547845) (lf 16443547845))) (node (node (lf 5033385995) (lf 3408225) (lf 7305793459875714990136) (lf 5033385995)) (node (lf 10920724719606016802824) (lf 9150287705672744402968) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 53331750412305) (lf 1044957719029415956) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040943823) (lf 6789140490831622602772) (lf 16040943823) (lf 16040943823))) (node (node (lf 1204243) (lf 774708756306296856) (lf 9002956978249003581520) (lf 1204243)) (node (lf 62125695688749) (lf 7822203199355556839452) (lf 62125695688749) (lf 62125695688749)) (node (lf 134705007206597) (lf 1004423676739420234) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577781943) (lf 8707854076080038838292) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715094462601) (lf 1116999921649516590) (lf 101715094462601) (lf 101715094462601)) (node (lf 136351858475160) (lf 927836087681400876) (lf 136351858475160) (lf 136351858475160)) (node (lf 68725718556701) (lf 765686706665242632) (lf 68725718556701) (lf 68725718556701)) (node (lf 1007727) (lf 8560181053094384680996) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4630618117) (lf 3473719) (lf 990899676335603760) (lf 4630618117)) (node (lf 10805780625) (lf 6715389541134645952528) (lf 10805780625) (lf 10805780625)) (node (lf 1053955576127045770) (lf 9150548947436481200212) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577781927) (lf 765688905688498188) (lf 16577781927) (lf 16577781927))) (node (node (lf 3020038157) (lf 3457393) (lf 9003056044246666379320) (lf 3020038157)) (node (lf 8633859947400709554314) (lf 783709905562746904) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027440272) (lf 122606686961702) (lf 14027440272) (lf 14027440272)) (node (lf 111225898279994892218925104) (lf 9002758786880050085908) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1677893651) (lf 1135014318682636312) (lf 1677893651) (lf 1677893651)) (node (lf 1089973376620322978) (lf 85769423749148) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 14430150809) (lf 5460866824533992112136) (lf 14430150809) (lf 14430150809)) (node (lf 17249018101) (lf 6567806592340562624548) (lf 17249018101) (lf 17249018101))) (node (node (lf 6107144219) (lf 963877535123947578) (lf 6107144219) (lf 6107144219)) (node (lf 2072763) (lf 1116987273641852972) (lf 2072763) (lf 2072763)) (node (lf 778319) (lf 7231925392399170682888) (lf 778319) (lf 778319)) (node (lf 8658067569) (lf 8707908128071660404772) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4765048839) (lf 3162439) (lf 1098992666072973360) (lf 4765048839)) (node (lf 1368103) (lf 9297942718657935556624) (lf 1368103) (lf 1368103)) (node (lf 7315628113) (lf 1004384089891045384) (lf 7315628113) (lf 7315628113)) (node (lf 15638249700) (lf 7231952416195958210572) (lf 15638249700) (lf 15638249700))) (node (node (lf 5301739535) (lf 3391869) (lf 8707800059272789360708) (lf 5301739535)) (node (lf 11068532857727317475340) (lf 927825092565123096) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 133605092909203) (lf 1062972119015325738) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727597867093) (lf 7305712375291212873748) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7822122132367603810436) (lf 878297596391964716) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1387172460662915092) (lf 9298275991627431346204) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 121510733439179) (lf 6567707497755597504520) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599003) (lf 936838887815643172) (lf 16980599003) (lf 16980599003))) (node (node (lf 51129237069837) (lf 954876383787122766) (lf 51129237069837) (lf 51129237069837)) (node (lf 565315) (lf 954858786031042606) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 9002839845076273135624) (lf 1925349) (lf 1925349)) (node (lf 3383707) (lf 7674674288259443916838) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4899086345) (lf 3277139) (lf 7748515314347014651954) (lf 4899086345)) (node (lf 3825606695) (lf 954842293356625936) (lf 3825606695) (lf 3825606695)) (node (lf 131405666967751) (lf 1004413776973873164) (lf 131405666967751) (lf 131405666967751)) (node (lf 1941613) (lf 8560199054298754662412) (lf 1941613) (lf 1941613))) (node (node (lf 82209907429028706310520840) (lf 878296495001272336) (lf 9003056051943247773766) (lf 82209907429028706310520840)) (node (lf 61026049810471) (lf 1116976278525575192) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327135043605) (lf 1044957721445335096) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135043461982863572) (lf 7674728321559367811092) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 14429642887) (lf 1135014320024813612) (lf 14429642887) (lf 14429642887)) (node (lf 1107986125593821334) (lf 819749696624312364) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332555817045) (lf 7305649318299359805448) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980599021) (lf 7231952429390097743908) (lf 16980599021) (lf 16980599021))) (node (node (lf 10537312397) (lf 117660831187030) (lf 10537312397) (lf 10537312397)) (node (lf 1026937276495052932) (lf 1135007169977581622) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315726437) (lf 8560235080896750436360) (lf 7315726437) (lf 7315726437)) (node (lf 3391773) (lf 936842186350526506) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204363) (lf 3359023) (lf 882803388063301680) (lf 1204363)) (node (lf 1826967) (lf 684626313029550096) (lf 1826967) (lf 1826967)) (node (lf 57729259986953) (lf 116555749425224) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 7231862344203410636812) (lf 1892455) (lf 1892455))) (node (node (lf 11476770955) (lf 3514795) (lf 8560172056890246201400) (lf 11476770955)) (node (lf 1400875) (lf 774702703623634968) (lf 1400875) (lf 1400875)) (node (lf 5436416017) (lf 1004393987374891044) (lf 5436416017) (lf 5436416017)) (node (lf 16040714415) (lf 7674584206371291693076) (lf 16040714415) (lf 16040714415))) (node (node (lf 5570453523) (lf 878301993096364056) (lf 8707908152260916215888) (lf 5570453523)) (node (lf 3288702993) (lf 6863008536317934354460) (lf 3288702993) (lf 3288702993)) (node (lf 9003002017000365523092) (lf 1044957723055947856) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 66528306077753) (lf 9003074038853966594068) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 101715631349909) (lf 107214598111286) (lf 101715631349909) (lf 101715631349909)) (node (lf 11585104751532957909018) (lf 9150539918246993887276) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 139103053766813) (lf 8707628889501600137224) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105591) (lf 8117477209723059650596) (lf 2105591) (lf 2105591)))) (node (node (node (lf 10000343173) (lf 3391803) (lf 936857579513495600) (lf 10000343173)) (node (lf 319523) (lf 7822194185559232315408) (lf 319523) (lf 319523)) (node (lf 6241787979) (lf 116555749523540) (lf 6241787979) (lf 6241787979)) (node (lf 62129454243913) (lf 8560054939110678544396) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 95117487743115) (lf 3277173) (lf 8560181070686570725444) (lf 95117487743115)) (node (lf 26941055131685) (lf 9297978751853001097240) (lf 26941055131685) (lf 26941055131685)) (node (lf 47834460741651) (lf 1004411579695415334) (lf 47834460741651) (lf 47834460741651)) (node (lf 7718199347) (lf 801722100888240148) (lf 7718199347) (lf 7718199347))) (node (node (lf 1677893637) (lf 878301993364799516) (lf 1677893637) (lf 1677893637)) (node (lf 3825623077) (lf 927827292662120476) (lf 3825623077) (lf 3825623077)) (node (lf 14363033752) (lf 630578717843881992) (lf 14363033752) (lf 14363033752)) (node (lf 16712114361) (lf 7453250307880231714852) (lf 16712114361) (lf 16712114361))) (node (node (lf 85232590957988797898440714) (lf 1116999922454822970) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1417373) (lf 819750796135940142) (lf 1417373) (lf 1417373)) (node (lf 12987084341976450695248) (lf 8117369107938839773192) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 8657969249) (lf 8707628905994274553894) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13355786375) (lf 3342663) (lf 1098999263142838320) (lf 13355786375)) (node (lf 6912663591) (lf 7822257235954015617040) (lf 6912663591) (lf 6912663591)) (node (lf 6241689613) (lf 1004411577682149384) (lf 6241689613) (lf 6241689613)) (node (lf 1925227) (lf 9002839847275296391180) (lf 1925227) (lf 1925227))) (node (node (lf 11745239183) (lf 3506557) (lf 9002956971651933814852) (lf 11745239183)) (node (lf 11611234445) (lf 7896161310237346398232) (lf 11611234445) (lf 11611234445)) (node (lf 8929206032956583854226) (lf 122610311200816) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8389566565) (lf 8560090972305744085012) (lf 8389566565) (lf 8389566565))) (node (node (lf 954848893111279748) (lf 927848737165393964) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 93696104730989123407855638) (lf 7600842279266732589100) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733373595) (lf 7453151213295266594824) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846119099) (lf 1062939679261065252) (lf 16846119099) (lf 16846119099))) (node (node (lf 10478164982626875818004) (lf 113262784675918) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1630403) (lf 95665028595758) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 8707745983091911983112) (lf 1925351) (lf 1925351)) (node (lf 3457297) (lf 7674728331454972461094) (lf 3457297) (lf 3457297)))) (node (node (node (lf 84122371432581) (lf 3359063) (lf 9002902918560800620594) (lf 84122371432581)) (node (lf 7046897703) (lf 1116971880479064080) (lf 7046897703) (lf 7046897703)) (node (lf 8781650092566125297806) (lf 1044957718492545036) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584194605) (lf 8560226075896518934540) (lf 7584194605) (lf 7584194605))) (node (node (lf 79724190736521) (lf 927831143100301328) (lf 9002947967751213940810) (lf 79724190736521)) (node (lf 91277957943850287122137102) (lf 6715389547731715719196) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16443416787) (lf 1004417079266902084) (lf 16443416787) (lf 16443416787)) (node (lf 2023543) (lf 7674737328758622568468) (lf 2023543) (lf 2023543))) (node (node (lf 13745439023113) (lf 878304193596047406) (lf 13745439023113) (lf 13745439023113)) (node (lf 8120639543) (lf 7822257251347178405932) (lf 8120639543) (lf 8120639543)) (node (lf 6241869909) (lf 8117306057544056471560) (lf 6241869909) (lf 6241869909)) (node (lf 141304224653533) (lf 8707691955289546227748) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8117288054694580748428) (lf 119859854442586) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 56630687948871) (lf 1135007169977909302) (lf 56630687948871) (lf 56630687948871)) (node (lf 7852630117) (lf 9003056017858387312648) (lf 7852630117) (lf 7852630117)) (node (lf 3359007) (lf 7231925411090868355114) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597587) (lf 3178801) (lf 1098976173398310960) (lf 1597587)) (node (lf 2214830097) (lf 9150269686876188377104) (lf 2214830097) (lf 2214830097)) (node (lf 57729796874249) (lf 7516979272) (lf 57729796874249) (lf 57729796874249)) (node (lf 6912794663) (lf 8560027917512914272268) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476885643) (lf 3228003) (lf 8560181064089500958776) (lf 11476885643)) (node (lf 90068884478223274941366282) (lf 8043555118842196099096) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62128917192777) (lf 1004413778584485924) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722695729) (lf 8707601874500905631764) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14161191059) (lf 954846689523949592) (lf 9003056058540317540434) (lf 14161191059)) (node (lf 11216124826914795126800) (lf 9297978754052024352796) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12618104422856248573974) (lf 1062972121699680338) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13872496543863466164280) (lf 6789149506826970382372) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12416393365) (lf 981891933365026870) (lf 12416393365) (lf 12416393365)) (node (lf 16845856947) (lf 9150548925446248644652) (lf 16845856947) (lf 16845856947)) (node (lf 1135028616763703452) (lf 891787497708060680) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2056431) (lf 8560226089090658467876) (lf 2056431) (lf 2056431)))) (node (node (node (lf 11074117765) (lf 3522875) (lf 990902974870536240) (lf 11074117765)) (node (lf 1400995) (lf 774698308261478416) (lf 1400995) (lf 1400995)) (node (lf 7315480645) (lf 1135026961187209306) (lf 7315480645) (lf 7315480645)) (node (lf 62129454227529) (lf 909804095509233676) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 6346382602072256233604) (lf 3424633) (lf 7748542345840383574084) (lf 6346382602072256233604)) (node (lf 59926403964965) (lf 837753101091291160) (lf 59926403964965) (lf 59926403964965)) (node (lf 102157552558725185994768402) (lf 1004423674323501094) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16443662515) (lf 936830091722620948) (lf 16443662515) (lf 16443662515))) (node (node (lf 83418980732527781374738436) (lf 954870333855924252) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7852154917) (lf 9298113862040845713436) (lf 7852154917) (lf 7852154917)) (node (lf 16644735128) (lf 7674476113383164837896) (lf 16644735128) (lf 16644735128)) (node (lf 16712016057) (lf 8560054952304818077732) (lf 16712016057) (lf 16712016057))) (node (node (lf 14698127515) (lf 116561319460936) (lf 14698127515) (lf 14698127515)) (node (lf 138550948757660) (lf 837765194645454894) (lf 138550948757660) (lf 138550948757660)) (node (lf 12987084341976450596896) (lf 7231952413996934955016) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3162371) (lf 1044926379994775590) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355901063) (lf 3490121) (lf 7231952437086679138354) (lf 13355901063)) (node (lf 1035927981531652258) (lf 954842291477479440) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535523139655) (lf 1062972116733624328) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846266603) (lf 8117450174931155845132) (lf 16846266603) (lf 16846266603))) (node (node (lf 11745222791) (lf 3408255) (lf 8707908145663846449220) (lf 11745222791)) (node (lf 15906218149) (lf 9150539907251877609496) (lf 15906218149) (lf 15906218149)) (node (lf 64327672045651) (lf 1004411580500721714) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905641320661) (lf 7453313349478921994260) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5838921751) (lf 981891932693938220) (lf 5838921751) (lf 5838921751)) (node (lf 135802102669491) (lf 783720900679024684) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003407855771) (lf 8707529810309797806088) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792889672658419804) (lf 7305712384087305895972) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 86322065875085) (lf 1135020368882270286) (lf 86322065875085) (lf 86322065875085)) (node (lf 5704851525) (lf 1135002771931398190) (lf 5704851525) (lf 5704851525)) (node (lf 1990891) (lf 8707754990291166740488) (lf 1990891) (lf 1990891)) (node (lf 3375385) (lf 8560199068592405823526) (lf 3375385) (lf 3375385)))) (node (node (node (lf 83572078723204) (lf 3490135) (lf 8117513246216660074546) (lf 83572078723204)) (node (lf 7046832165) (lf 6715317487938654404632) (lf 7046832165) (lf 7046832165)) (node (lf 5436465225) (lf 1004393986301149204) (lf 5436465225) (lf 5436465225)) (node (lf 130307833233580) (lf 8707854071681992327180) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 114908697043081) (lf 981891930814890000) (lf 8560280153176907939914) (lf 114908697043081)) (node (lf 131403384938639) (lf 7822194192156302082076) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510330785941) (lf 1062972120760156228) (lf 121510330785941) (lf 121510330785941)) (node (lf 7986798647) (lf 8707773011286746021908) (lf 7986798647) (lf 7986798647))) (node (node (lf 10330320810210796666888) (lf 963865988708352046) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 466969) (lf 927836086473392172) (lf 466969) (lf 466969)) (node (lf 6510321749) (lf 747672308155727880) (lf 6510321749) (lf 6510321749)) (node (lf 16980549869) (lf 7674728330355460833316) (lf 16980549869) (lf 16980549869))) (node (node (lf 221207) (lf 10939662432) (lf 221207) (lf 221207)) (node (lf 98531217821735768159698950) (lf 102262098165818) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6778560549) (lf 666609713886167052) (lf 6778560549) (lf 6778560549)) (node (lf 3375401) (lf 8707691958588081111082) (lf 3375401) (lf 3375401)))))) (node (node (node (node (node (lf 1204357) (lf 3326251) (lf 9002920928561263624234) (lf 1204357)) (node (lf 1319063) (lf 138549404860528) (lf 1319063) (lf 1319063)) (node (lf 1035945575395639430) (lf 1116994970223116346) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443613413) (lf 8707529812508821061644) (lf 16443613413) (lf 16443613413))) (node (node (lf 2885787659) (lf 3490139) (lf 8707908135768241799218) (lf 2885787659)) (node (lf 7046897713) (lf 8043483061248158040088) (lf 7046897713) (lf 7046897713)) (node (lf 62127843434569) (lf 1004413777510744084) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584211023) (lf 6272631656766815633428) (lf 7584211023) (lf 7584211023))) (node (node (lf 936836693155233932) (lf 1116999919636250640) (lf 9003074068540780544074) (lf 936836693155233932)) (node (lf 1071952929991475342) (lf 9150359765465805717532) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16443416773) (lf 1062972120894373958) (lf 16443416773) (lf 16443416773)) (node (lf 16712130743) (lf 9002947938064399990804) (lf 16712130743) (lf 16712130743))) (node (node (lf 84122774184073) (lf 95668451278894) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711622839) (lf 1116987273641525292) (lf 16711622839) (lf 16711622839)) (node (lf 68725987057693) (lf 8560036922513145774088) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056887) (lf 9002893903664964468772) (lf 1056887) (lf 1056887)))) (node (node (node (lf 4630585349) (lf 3359031) (lf 909834881834975280) (lf 4630585349)) (node (lf 10805813401) (lf 702640714223419408) (lf 10805813401) (lf 10805813401)) (node (lf 50033081278475) (lf 1135043453861691464) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040911047) (lf 6789149493632830849036) (lf 16040911047) (lf 16040911047))) (node (node (lf 24740152582149) (lf 3375473) (lf 9002947957855609290808) (lf 24740152582149)) (node (lf 102816082649227) (lf 7822203197156533583896) (lf 102816082649227) (lf 102816082649227)) (node (lf 14027440272) (lf 1062972118612672548) (lf 14027440272) (lf 14027440272)) (node (lf 111225344864161882050265136) (lf 7231871355800711905300) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 14161436819) (lf 107212585041944) (lf 14161436819) (lf 14161436819)) (node (lf 133603213631667) (lf 927827290380369948) (lf 133603213631667) (lf 133603213631667)) (node (lf 14430036119) (lf 1062977070374420584) (lf 14430036119) (lf 14430036119)) (node (lf 16712130793) (lf 8707610890496253411364) (lf 16712130793) (lf 16712130793))) (node (node (lf 6789122479188201341064) (lf 107214866546746) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1126002723126591642) (lf 94565516967980) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 794719) (lf 1062924286098276360) (lf 794719) (lf 794719)) (node (lf 1153058960071049438) (lf 8560280132286187012132) (lf 1153058960071049438) (lf 1153058960071049438)))) (node (node (node (lf 1006706695) (lf 3260741) (lf 990906273405468720) (lf 1006706695)) (node (lf 125355869642914) (lf 783705506442493968) (lf 125355869642914) (lf 125355869642914)) (node (lf 6241787973) (lf 122606552866852) (lf 6241787973) (lf 6241787973)) (node (lf 108807751488355205487820872) (lf 1098955282677366796) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 774704907479523460) (lf 3187075) (lf 7748569367438147846212) (lf 774704907479523460)) (node (lf 59926403915789) (lf 83570400493592) (lf 59926403915789) (lf 59926403915789)) (node (lf 118211795902611) (lf 1004410480452206634) (lf 118211795902611) (lf 118211795902611)) (node (lf 16309182643) (lf 1098959680723877908) (lf 16309182643) (lf 16309182643))) (node (node (lf 117108525703317) (lf 1116999920441557020) (lf 117108525703317) (lf 117108525703317)) (node (lf 7852040213) (lf 1134992876326617116) (lf 7852040213) (lf 7852040213)) (node (lf 67626072629275) (lf 6124985639985762959368) (lf 67626072629275) (lf 67626072629275)) (node (lf 8389615675) (lf 882795691481890852) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698373275) (lf 13087146056) (lf 14698373275) (lf 14698373275)) (node (lf 2105529) (lf 95665028399150) (lf 2105529) (lf 2105529)) (node (lf 942187) (lf 8117396129536604045320) (lf 942187) (lf 942187)) (node (lf 3293443) (lf 8707664934791293583398) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1677795335) (lf 3490127) (lf 7305793456577180106802) (lf 1677795335)) (node (lf 3825524773) (lf 927820694518611984) (lf 3825524773) (lf 3825524773)) (node (lf 114912858300615) (lf 122604942131212) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846250187) (lf 8707754992490189996044) (lf 16846250187) (lf 16846250187))) (node (node (lf 44533509398541) (lf 136352529055779) (lf 9002947965552190685254) (lf 44533509398541)) (node (lf 26941189349415) (lf 83570400690200) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327672045637) (lf 1004410481391730744) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104664461525) (lf 9002839851673342902292) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12282159251) (lf 107213927350316) (lf 12282159251) (lf 12282159251)) (node (lf 1107986675685277862) (lf 7822239236948668891180) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 9224371956933029609626) (lf 6567779555349635563528) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067245789) (lf 8560090981101837107236) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10805813397) (lf 1117009268907638868) (lf 10805813397) (lf 10805813397)) (node (lf 125358554259650) (lf 100062001168438) (lf 125358554259650) (lf 125358554259650)) (node (lf 1597603) (lf 8560226073697495678984) (lf 1597603) (lf 1597603)) (node (lf 3522841) (lf 9003056034351061729318) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1204359) (lf 3457325) (lf 9003001993354556440618) (lf 1204359)) (node (lf 1269903) (lf 6346364587667236257808) (lf 1269903) (lf 1269903)) (node (lf 40136939708425) (lf 113256140750920) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547813) (lf 738667307924226060) (lf 16443547813) (lf 16443547813))) (node (node (lf 5033517067) (lf 3440993) (lf 7453367412465659838520) (lf 5033517067)) (node (lf 10920940896786848202788) (lf 9297861658262689251352) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 62127843434513) (lf 1062972117538930708) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040943791) (lf 7231862348601457147924) (lf 16040943791) (lf 16040943791))) (node (node (lf 1812111379) (lf 878296495538143256) (lf 8560280156475442823248) (lf 1812111379)) (node (lf 3288719377) (lf 783712104586002460) (lf 3288719377) (lf 3288719377)) (node (lf 121510330671253) (lf 1044957722653294666) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577650871) (lf 9003001981259928535060) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268893321) (lf 1135002774548742190) (lf 10268893321) (lf 10268893321)) (node (lf 1531963) (lf 927836088755142700) (lf 1531963) (lf 1531963)) (node (lf 8389369885) (lf 7231889363602151653384) (lf 8389369885) (lf 8389369885)) (node (lf 974959) (lf 8707755005684329529380) (lf 974959) (lf 974959)))) (node (node (node (lf 4630683653) (lf 3506487) (lf 1044942872669356080) (lf 4630683653)) (node (lf 1319065) (lf 6862963493724590800912) (lf 1319065) (lf 1319065)) (node (lf 1053962173196812426) (lf 981901273442500692) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15503777959) (lf 7231889365801174908940) (lf 15503777959) (lf 15503777959))) (node (node (lf 3020136461) (lf 3482023) (lf 9003074058645175894072) (lf 3020136461)) (node (lf 8633913990596238000266) (lf 819738699897421848) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1712272) (lf 1004400584578973734) (lf 1712272) (lf 1712272)) (node (lf 1990771) (lf 6567806583544469602324) (lf 1990771) (lf 1990771))) (node (node (lf 1946329107) (lf 878296495806578716) (lf 1946329107) (lf 1946329107)) (node (lf 1089971177395601554) (lf 1116978477548503068) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16711868569) (lf 6051162634893771505672) (lf 16711868569) (lf 16711868569)) (node (lf 141303956283577) (lf 6789167521225479897124) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3959644179) (lf 981891933633462330) (lf 3959644179) (lf 3959644179)) (node (lf 12550774941) (lf 1135001672419770412) (lf 12550774941) (lf 12550774941)) (node (lf 1827035) (lf 7453286321284087955464) (lf 1827035) (lf 1827035)) (node (lf 8658067553) (lf 9003056033251550101540) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 9597689991) (lf 3211591) (lf 1098993765584617520) (lf 9597689991)) (node (lf 3691372583) (lf 819734304535265296) (lf 3691372583) (lf 3691372583)) (node (lf 6241787917) (lf 1004392885984198664) (lf 6241787917) (lf 6241787917)) (node (lf 136355080093924) (lf 7453313345080875483148) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 5301985295) (lf 3416479) (lf 9002947964452679057476) (lf 5301985295)) (node (lf 11068532859376786243596) (lf 927825093638864920) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8929206034056162730178) (lf 122608700391472) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8389599349) (lf 7674647256766074994708) (lf 8389599349) (lf 8389599349))) (node (node (lf 954848893111279762) (lf 878301994438541356) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1499191) (lf 6715398563727063498796) (lf 1499191) (lf 1499191)) (node (lf 138003542139091) (lf 6789068426640514777096) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980598971) (lf 945846087204601892) (lf 16980598971) (lf 16980598971))) (node (node (lf 51129237020685) (lf 963883583041880142) (lf 51129237020685) (lf 51129237020685)) (node (lf 581699) (lf 9150539919346505515054) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 7305793433487435923464) (lf 1990885) (lf 1990885)) (node (lf 3211529) (lf 8560118003799113007142) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4899151881) (lf 3293523) (lf 8117450195821876772914) (lf 4899151881)) (node (lf 3288653833) (lf 79172354179088) (lf 3288653833) (lf 3288653833)) (node (lf 131405532684431) (lf 1004417075508805644) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389501035) (lf 8707773006888699510796) (lf 8389501035) (lf 8389501035))) (node (node (lf 82209907429036952849072140) (lf 878301992559493136) (lf 8117504252211544850506) (lf 82209907429036952849072140)) (node (lf 91276186993368266130636814) (lf 1134990677303492632) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12544308438262509879364) (lf 1062972119954849848) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1117027414004498644) (lf 8560172037099036901396) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 14429905047) (lf 819750800632234030) (lf 14429905047) (lf 14429905047)) (node (lf 1515577) (lf 819749697698054188) (lf 1515577) (lf 1515577)) (node (lf 6510321755) (lf 7453223270889304653832) (lf 6510321755) (lf 6510321755)) (node (lf 16980599005) (lf 7453313358275015016484) (lf 16980599005) (lf 16980599005))) (node (node (lf 121506572181645) (lf 117660831318102) (lf 121506572181645) (lf 121506572181645)) (node (lf 1026937276495052932) (lf 100063075106870) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852597349) (lf 8560280116893024223240) (lf 7852597349) (lf 7852597349)) (node (lf 3440925) (lf 1044928579018031146) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335435) (lf 3408175) (lf 936846584397054000) (lf 1335435)) (node (lf 1826959) (lf 7822104113566684741648) (lf 1826959) (lf 1826959)) (node (lf 57729796874309) (lf 1117009263874179144) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986815079) (lf 7305649320498383061004) (lf 7986815079) (lf 7986815079))) (node (node (lf 13624254603) (lf 3539297) (lf 8707746009480191049784) (lf 13624254603)) (node (lf 32438747504683) (lf 7600833261072361553944) (lf 32438747504683) (lf 32438747504683)) (node (lf 7584096337) (lf 1004400584444756004) (lf 7584096337) (lf 7584096337)) (node (lf 1076488969238724782) (lf 7748371182666264117268) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10134659219) (lf 878304192119652376) (lf 9003056057440805912656) (lf 10134659219)) (node (lf 7583703085) (lf 819740898920677404) (lf 7583703085) (lf 7583703085)) (node (lf 1761367) (lf 1062972121565462608) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259515496) (lf 6272640672762163413028) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10805780629) (lf 927848737836482614) (lf 10805780629) (lf 10805780629)) (node (lf 11585104751532957843482) (lf 9298113870836938735660) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 139103053717661) (lf 801715503818473480) (lf 139103053717661) (lf 139103053717661)) (node (lf 2105583) (lf 8560199067492894195748) (lf 2105583) (lf 2105583)))) (node (node (node (lf 11074084997) (lf 3440955) (lf 1044943972181000240) (lf 11074084997)) (node (lf 352291) (lf 7895981161854204739600) (lf 352291) (lf 352291)) (node (lf 7315529803) (lf 1117009263874408532) (lf 7315529803) (lf 7315529803)) (node (lf 7584161895) (lf 8707628891700623392780) (lf 7584161895) (lf 7584161895))) (node (node (lf 86321394720901) (lf 3252619) (lf 8707755023276515573828) (lf 86321394720901)) (node (lf 26941055131661) (lf 837753098406936600) (lf 26941055131661) (lf 26941055131661)) (node (lf 63228026216531) (lf 1004413778718703654) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577896691) (lf 828743699055116308) (lf 16577896691) (lf 16577896691))) (node (node (lf 5704458261) (lf 878304192388087836) (lf 5704458261) (lf 5704458261)) (node (lf 3825623061) (lf 8043735265026314502172) (lf 3825623061) (lf 3825623061)) (node (lf 136353804877976) (lf 6789032397843495747592) (lf 136353804877976) (lf 136353804877976)) (node (lf 17249018089) (lf 7674611236765148987428) (lf 17249018089) (lf 17249018089))) (node (node (lf 10537361555) (lf 1135014320964337722) (lf 10537361555) (lf 10537361555)) (node (lf 2072749) (lf 819750797209681966) (lf 2072749) (lf 2072749)) (node (lf 12986944728738600452128) (lf 8560090965708674318344) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 17249050873) (lf 828753594659766310) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 11208351879) (lf 3375433) (lf 1062977062656868400) (lf 11208351879)) (node (lf 6912532487) (lf 837748703044780048) (lf 6912532487) (lf 6912532487)) (node (lf 7315431437) (lf 1004417075240370184) (lf 7315431437) (lf 7315431437)) (node (lf 7315742763) (lf 7305793435686459179020) (lf 7315742763) (lf 7315742763))) (node (node (lf 13892722831) (lf 3539325) (lf 8560280149878373056580) (lf 13892722831)) (node (lf 15906218155) (lf 8043735262827291246616) (lf 15906218155) (lf 15906218155)) (node (lf 8929206034056095482002) (lf 127558314950704) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389566549) (lf 8707664924895688933396) (lf 8389566549) (lf 8389566549))) (node (node (lf 1237015) (lf 954857689941966892) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407757334) (lf 7822203208151649861676) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139035) (lf 7674512142180183867400) (lf 138003542139035) (lf 138003542139035)) (node (lf 9298289549712696230074) (lf 1098968476816900132) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10478164982626875817996) (lf 113260637323342) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1663171) (lf 1116988373153349678) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 9002893888271801679880) (lf 1990887) (lf 1990887)) (node (lf 3490065) (lf 7748515307749944885286) (lf 3490065) (lf 3490065)))) (node (node (node (lf 684626317392527492) (lf 3408215) (lf 8560199075189475590194) (lf 684626317392527492)) (node (lf 7046750217) (lf 1134986279256981520) (lf 7046750217) (lf 7046750217)) (node (lf 8781650092566125265038) (lf 1062972117002059788) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8389500973) (lf 8707800028486463782924) (lf 8389500973) (lf 8389500973))) (node (node (lf 114908697059469) (lf 927848735286345744) (lf 8117513259410799607882) (lf 114908697059469)) (node (lf 96218744414351) (lf 6862963500321660567580) (lf 96218744414351) (lf 96218744414351)) (node (lf 14295916693) (lf 1004418178778546244) (lf 14295916693) (lf 14295916693)) (node (lf 8121147479) (lf 8560181044298291658772) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143619751945) (lf 107214061240366) (lf 18143619751945) (lf 18143619751945)) (node (lf 3825655833) (lf 837764095133827116) (lf 3825655833) (lf 3825655833)) (node (lf 8389369947) (lf 8560027915313891016712) (lf 8389369947) (lf 8389369947)) (node (lf 17249050861) (lf 9002839860469435924516) (lf 17249050861) (lf 17249050861))) (node (node (lf 270363) (lf 119859854573658) (lf 270363) (lf 270363)) (node (lf 47834057990151) (lf 9298276005921082507318) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315693637) (lf 9003074032256896827400) (lf 7315693637) (lf 7315693637)) (node (lf 3440927) (lf 7453286339975785627690) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 7158066364012550996100) (lf 3375413) (lf 936849882931986480) (lf 7158066364012550996100)) (node (lf 6509830173) (lf 9297843639466133225488) (lf 6509830173) (lf 6509830173)) (node (lf 12101532530700077023240) (lf 136347495694408) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16040927463) (lf 8707601870102859120652) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624369291) (lf 3309923) (lf 8707773031077955321912) (lf 13624369291)) (node (lf 90068884532266470469812234) (lf 774702705234247704) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 53331750363153) (lf 1004417077119418404) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129722499121) (lf 9002749779680795328532) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12013723795) (lf 954870333587488792) (lf 9003056064037875679324) (lf 12013723795)) (node (lf 1466419) (lf 837755297430192156) (lf 1466419) (lf 1466419)) (node (lf 14430134471) (lf 1099000918718709842) (lf 14430134471) (lf 14430134471)) (node (lf 13872528070710259417144) (lf 7231871364596804927524) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 101715631349897) (lf 107214598307894) (lf 101715631349897) (lf 101715631349897)) (node (lf 12550758555) (lf 981879283209945132) (lf 12550758555) (lf 12550758555)) (node (lf 138553297944732) (lf 909801896485978120) (lf 138553297944732) (lf 138553297944732)) (node (lf 2056415) (lf 8707800041680603316260) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13221601413) (lf 3350935) (lf 1044946171204288560) (lf 13221601413)) (node (lf 1466531) (lf 9150359758868735950864) (lf 1466531) (lf 1466531)) (node (lf 5033730061) (lf 136347495825504) (lf 5033730061) (lf 5033730061)) (node (lf 66528037642313) (lf 936825693676109836) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 702640716170477700) (lf 3449251) (lf 8117477227315245695044) (lf 702640716170477700)) (node (lf 59926403964941) (lf 9150422813661565763608) (lf 59926403964941) (lf 59926403964941)) (node (lf 102158438002440724053245970) (lf 1044957720237375526) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880275) (lf 945837291111579668) (lf 16577880275) (lf 16577880275))) (node (node (lf 86321931657363) (lf 963877533110681628) (lf 86321931657363) (lf 86321931657363)) (node (lf 7852154901) (lf 981870487116922908) (lf 7852154901) (lf 7852154901)) (node (lf 1794139) (lf 8559919828922833928200) (lf 1794139) (lf 1794139)) (node (lf 9445854497302812360888) (lf 8707628904894762926116) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12550627475) (lf 117660831105096) (lf 12550627475) (lf 12550627475)) (node (lf 516155) (lf 837765195719196718) (lf 516155) (lf 516155)) (node (lf 843877) (lf 7305739390291907379208) (lf 843877) (lf 843877)) (node (lf 3187075) (lf 1062940778772693030) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13356032135) (lf 3359055) (lf 7674674294856513683506) (lf 13356032135)) (node (lf 1035923583015338118) (lf 79171280240656) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 61028197556295) (lf 1098953083654234120) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906726091) (lf 8560172032700990390284) (lf 15906726091) (lf 15906726091))) (node (node (lf 13892706439) (lf 3473791) (lf 9003056050843736145988) (lf 13892706439)) (node (lf 130303739076749) (lf 9298113859841822457880) (lf 130303739076749) (lf 130303739076749)) (node (lf 51132995624981) (lf 1044957721042681906) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104664576213) (lf 7674674278363839266836) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10268893331) (lf 94568939520044) (lf 10268893331) (lf 10268893331)) (node (lf 101717107859607) (lf 9150368781461153497132) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003407790235) (lf 9002677715489687502856) (lf 138003407790235) (lf 138003407790235)) (node (lf 14020102025499227619436) (lf 7453286336677250744356) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10537361557) (lf 963886881576763476) (lf 10537361557) (lf 10537361557)) (node (lf 6778691653) (lf 9298276001523035996206) (lf 6778691653) (lf 6778691653)) (node (lf 1925315) (lf 9002902895471056437256) (lf 1925315) (lf 1925315)) (node (lf 3408153) (lf 8560226090190170095654) (lf 3408153) (lf 3408153)))) (node (node (node (lf 83572548509830) (lf 3539287) (lf 8560235103986494619698) (lf 83572548509830)) (node (lf 3825508361) (lf 6862891440528599253016) (lf 3825508361) (lf 3825508361)) (node (lf 6510223439) (lf 122605479002132) (lf 6510223439) (lf 6510223439)) (node (lf 138554371817644) (lf 8707908114877520871436) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 114909770817677) (lf 89619862126608) (lf 8707854105766852788298) (lf 114909770817677)) (node (lf 96218677297294) (lf 7895981168451274506268) (lf 96218677297294) (lf 96218677297294)) (node (lf 134704470319253) (lf 1099000917779185732) (lf 134704470319253) (lf 134704470319253)) (node (lf 7986667575) (lf 9002920916466635718676) (lf 7986667575) (lf 7986667575))) (node (node (lf 10330428900450345598996) (lf 963877534318641198) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 991289) (lf 954857684640268332) (lf 991289) (lf 991289)) (node (lf 68725987057749) (lf 6567788562548890320904) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980549853) (lf 7748515306650433257508) (lf 16980549853) (lf 16980549853))) (node (node (lf 221199) (lf 13087146080) (lf 221199) (lf 221199)) (node (lf 118211393151111) (lf 1116994970222919738) (lf 118211393151111) (lf 118211393151111)) (node (lf 15906709733) (lf 6789068428839538032652) (lf 15906709733) (lf 15906709733)) (node (lf 3424553) (lf 7305793452179133595690) (lf 3424553) (lf 3424553)))))))
set_option maxRecDepth 524288 in
private def p32260 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf5491e4fd787123f5a16fc60b05bd482e1ec920aa3f308f48fc521f8bce487a92bc60f237d477e11c91dea30f08fc8c3514d807e45328adc23b22b5144e0218512a4ab042402b825ea4a705fc928c88f0fc322fc3f0524f84b609843148302a49b0bfc06e80d500ed492e01783e2a493180432592478bae1baa3ffc8bf0ffd21f644a887c905722fc415524580ae0862921c22d02113f6e12d825d0006172c1244ea79d4e3f6a920c505029d1ff640a87fc87df18241f7523f8f4e0bf410c523d80be18bc204523b81ba036400f43e3879a0f8a91cc00b0ba2450291bc5d90026097a7ebc7071d53058c1b444d387b2134a753cea71d5213b47eb4ea789ca13847534877835607522a4c1c501a2086228dc7b30b56152425988811106236c467888b10ee16e40fc851aa46b1ecc2c092272467087c918c89703aa1fce42087f28a9306cc3a584b30a9148be11681a69d333a647bf8e8f09be3e022dec5a70b790fb601c83eca45b16c4299522b82c60d92914c88f117b22fc45e52278b4e087c2c085b8a44b189432551d180a600d403b4e71887a115c7384fe18c224742269c6c709a53f6e7568fe109c63f6a911cc931a3e138c67f5221a0663b1c271904e89a7049c26942df807a0b7c8a0521f8bb2004c130521d840a08340d3521b8cae021c2e4829d1142201e41f8806a433082c10a81a6a42f01141f75215823a1352909c00b002601da908d2092419483e2d88536a41b014c130520b8b5e16c426752098c5a18a43d35207844e069a902c3d9023a134a74cd2051d2e136c74c520589d2138c7d1520387b2134a900c035033601f28ffc3d50c4610128fec23b0c4a09728fdc0cb05e947e633580a1055d47de3d586cf0ec1092e11c860f049547d618091f18d261a3c2f4429f846e021c14f51efa3de47c472e843d1cf947c68f791f1087639828f9c41b0be20f8a8f8c44123df39bc73584531cb147b6227844b087242fa8f5c28904de38a28f4cd891b4e09c46f951e78f5a1d828f2cfb904ee40ba8f1c443087e43628f0c237011e0a7a8eec23905b64772424c8891091477e30880450491091601e8244a3bb00f412551db8e6a142c0ce814f23b30ee437651d78c0e1df437551d58efe140c37651d390961f6e41f87daa3a301148a047578baa175c3ab4ff18c5e3fc28e7c13b03a9473634483c30626032c17951cb919a233c45451c981aa041a8e3c6890ce61aa28e2c5a70f6a128c2dd51c387aa16cc2d884088e531ca439c87a6a383023c14e51bf8472010412451bd81ae04128ddc27b04de3c7a8dccf4704d23ee28dbc12709ad0d561e083548f9f1f3c42251b587aa01640708408a3670d647f84329803e059c1948368a36300f48a051af812e10aa40ac8db102946b674482691d41074e2d385bb03a646ae44691a9919e1fb28d3c231234b035408451a39e9a3eec1348da0818f198c34b40c381860014063425f8476097a8d0c09708593fc611d8ff0a33f1eec1c383c8a33b46748668e5b217546768ce843f087a39da8ced0f308ae39a28cdc6010e66192a8ccc1ff01dd042e118810a9cb7111421e8e5aa32f1a2418886aaa32b1a2412782f488eb16cc0708474a327025c21744c98ea213242b251919ba237a422b8d3ca31f463c86684551ced463e22984591cb54636739911108ae4322449c8951125462e1e0824f0d120bd41008356a3131d2c0d9839487d7010c1f551878d8e049c197518581aa460e1188102a303187402683fa919302742ed85d90baa0ac40df801e8f9f23243e7517f90ea236c3ee517d8ba2172c202517b80a2013c001917722f30e7c10c517783d203ec05e51758e1e05bc1b45173803200141f541938326061c10c51718d8a1d54198516f82b61bdc0c1871f22db1f9444a88c2a2d7142c0a751698412081c18287a106d5459e1e081590df20d5c38f9165904e236c45c51638e9a15920aac605048d053e0aa8007029d45868b082c3058235028b0cd2f058a35e2040c095017901fe040800300fd457e324915d8e4e1cdc3d3515987ae45628adc62506be016c13051598cd6028421651578232045c10c51558472091223ac69508e9454e34a8304a2a316cc34a8478a25f08fc89748538cfe0862426c88910a51efe3df884c8a270f4c2894801918e2002436c16504311f163e2886c914718641fc47c18f82228a427c7c1109d453e1e9850907d1144e3068512a29b0f4c30183ea8a27144c1f6514b833a052a8a4c509228f0f4c1f6513fa27e38543018e1ca28b181430890c0a2870f4c1f54803916e200a8a0c239049544fe30286111cbd44f607987d591221a0e45787d48cff05a40b6801e82d71a0c2e6867e82cf05ac0b3801ea27705840af801ea2731d340de85649fe3017c13047cd9066236c46547cb8d12125c3da85a9019608942dd888b11221f343e588810faa22b42a580ef088a1aa2379c11b065d0a8e15183028ddb1bcc2e786ec9c5b38dc71682c71fe138de16182c1056a38da89bce0f1eaa0afc795513584760bdc15451339f623d5c1628e20a2631a8434f90aaa25f046c35e832ea13f06e40de842ea11f44bc84f8457211d44be222843f212d0c9e11d85d7064e098a896cc0f14ce44ae60e849914c1299e248849508fa299a607c493092e1204607512980ae016c10c5127807e0fba892c03b02a5) (ReplayFast.packedGroup 6 0x422986c03907d14c2e02e85270c56101a97cc21f02664be491353098c1e091a983c0370c164502982d13b02ce0e32981cde71ae209ac6c253019106223297fc1b70372007a3ecc64300da1a9c3ec80f2a5fb0d8c19748619106218293ac64300da49d297dc5bd25f349440c252f79c8238ec21d8e3ca5eb10fc81852f3884a1a2c23152f18d821e9a977c041228140f681e84550886409a81ed02d087e40f2976c88f25d7216420f52e98b0e1ebc2dd48a3912222b4341888b102a0c6c0658689232e228c13b80f0a5cf06ac3a38396a5cb19841554e33858238ca436c5b110d94b8e42d8890a5c3051409f801ea5bf01ac07852dd844a01ac96dc5bd24a2060a96cc7b524de471296bc03f07d14b5617f83050d1e0aba969c1d7235222342db52d18426069a967c74b084a152a966c16706d54b2e0678464a5931d542b452c7817202d400f52c58dfe057428e52c38b9e0cba960c03b017d217633887ad0b1e06b43a284250ec621742a552bf8fde1f840bf48d78ec61fce3f988d6a57b035c08452bb85620b8a95cc16306d54ade029825e9f670af47d952b5a4de16ea8ccd19903ad4ace312825ea56318241f352af834a01fa956c60b048d4aae0de8566a5531a1c23152a78c5e101a42ec85d11a94a26113814703e94a1694486a88f131d1c4678689052e229c40a8833250a0bca356c1c70eaa159a353c6ad0f121a9a952c0d506054a8e01b8248a54346ac0eb529f8d0603c294ec1ab03ad4a6e816844b1c814a6604b80c4a52f112471d529583ae46ac2dd52938d0e0fcc2325291815e19d41675265806e4992947d1a90fbd4a361b783c8a51704ac0fa5289a50216f2943c3f3083d4a160ff8396a50747ec03d5281912622c293fc69506050bd634582f4a4fb1894906527b8c46193a93cc2db048949de30183e6a4eb03c43ec86aaa4e710fc7be5271916a227a937c76324db22d4446526b84ee3d4a934c8490fed1fe640387f8a4cf0104932c6050491493e44d888aa4371f24445521184560f2289ec225093202b489e85baa3f7013c0288218a3e71f1c3fb51e381de1aa43ecc7d91165471e0068076a38300dc8aa51bb8f5e46e62c3925ea32b138475c518f9a8a13946bd518d915a1aa28c5c39722f720f444b517790660e528b3c1270d8e0cc272dc003001e054a471c23724352386006917a8f9715bc3e548df8476493a28dc6f70a35237611d921083a7087c0e948db8622462a46cd1bb237116e63d985b8919f1eb48e348cd86224652463c37b22cd22fe8c7918c8a9316bc2a448b7888a478a457c02723e5228e1e191fa912b19648e04889879e228a443c4371cb52106019917685e70f0c179429d846e0a722ddc5a70b750fee1e783fa86af0f041ab42f587860bd2177c3c305dd0d4e1e0835286a30f041a84393877e0e4a178c3c305e112fe1e884be87f30f3c1fc43fd879e0ff225dc3d1097512f61e884bc8a9716a42a544638b5a118a3fac8410fe920f6420883c9063210441848139082204a3f3c8410fcd1f6642087d88407225410147f1912a1fc2433c89510cd217644a88868faf22543eb483f912a21723f2c8950fc9000641f80008fa320fc3e847c791121f1a437c88910dd22b645788ac90cb22bc432485b915e216a40dc8af1035203e457880e90e722fc4394823917e208a43cc8bf10f1216645f8858916b233c4664883919e220a41ac8cf1069208646788209017233c405489b91b6226a3e4c8db0f91220646d888090eb236c43a485f91b6217a419c8db1065209e46d8826914b229445a41b5916e06d23fdc8c70ff51ef646387bc90d3231c434479191be1e42450c8e30f21227e46e8790913b23843c8489b91b21e422e4c89d0b91226644d85c88ff722642e447f9914217223fbc89f0b91080e3fc82028feb1fec10147e98fee080a3e4c7f5040506d63f481b480031f2400047c78f8e00023e1c7c300011ef63de80008fdb087c2d385bb111a233c3f681ab03aa23343a387611116498e46d8833067e0e52930c0430a1e451a1c8c3bf07210e561df8394872f0efc1cb451d8b561472232c5ad08c913061e884c0a4bf169c2dc45b58b4e16d22dbc5a70b6d0fbe1e983ee87db0f4c1f651638b5e458a906c23b2419449e1e99126a42f0f4c90b521587b248528d9c62f2365091611c8244a38b08948e251e18cb2478292ec231239146be1eb91aea36f1b1c8db519387ae464a8bec05522f945c611f9170a3130efc8c44155847205528d0c3d7234146061e7918087d70f4c1f544c98b5e132292dc03f228545263019148a273165489c5259808245528a7c043229d092611c8248848f08e412344798b6611e2154c23d05510ab611e82ac855708f415545618b5e15821f4c3d307d10f9e1e983e688630f5c218442b87ae10aa214c3d708511bce11f86f288e716cc23944718b6611c223bc5b308ed133e1ec84ce84c308ec130425d84760972131c23b04c50abe11e82aea26b026489a432b847e0caa197c23f065d135e1ec84d689a30f64268425b8476096a203c3d5080d14a62d88528866708fc199432d847e0cb2198c23f06610ac611e82b088130f54204440587aa1012200c3d50801100e1ea8402885b0f5c216442f87ae10ba26ac3d909a915a62d785688acb16bc2b245638b5e158a2b3c5af0acd427e1eb909ea47b)) (q (ReplayFast.packedGroup 6 0x26ec42a88510fb600043e280a5097a04f428b81730a6951061ac832ea633173c003943f263250f67d78df5000e0cec1a0943d211242b41ac82691fcd4c66010800726320d1c7d653198b9e4c641a3913ea633044c1e883471aee0cfc1a28f671ee60cbc1988359071e0e647928f3d046a012432b82bf010e4c6414f543f9e263a6c6ad833d068650fc76a8ee306b209a4755543f867a0cbc76a543d86760cbc844543b8e1e4e32a1cc5cd0b96119c2029437801a10b212ac0150189094e14d8299046a094c12a91f2a86b1cd48ea543380660312a18c7350ddd50be39e8648a85b141499254078066501aa15c007002a02faa14c7810d01509e00a832aa84b19c48f154238bba0cb23e7c7cf07c5478632c87f923c150862ea8680a83f175433c541d82b64e1c8b6d16d02fd506e2eb825ca83317743755417865a0cac2eb800f04c5505607e84aea82719ac05082b0a823195c3fd540f800e451aa06c5d50859502e3e288508f9706cc3a587caa81316b40678202a80f01e4a02c00d017d500e021850f07d1464e2a69192a803015420353ff8c1a0f9a9fec50d07cd4fee32f8678a7f3180c9ee51278c06449a8a4c04322914fde0228611228d4fd635e832ca7e7180437753f183de44929f7c4150c320fee02583faa7db18341f653eb8a3e48129f4c51f0c46101a9f3c6b5022a12fa9f2c11d02a14f8e306850707d94f862e793df800e09229eec03922854f6e01b93d98c1e09229ebc05304b54d863449360a7ab0efc3a3889aa7a73cc42068f32a7a3175c20284cca79f08f411d8300899b133429452f18d8a4bc29e6c6f906420dd41a953cb8e8e1d8a9e4cedf214e0d1c7b842a3803e48ec15147cb86261f2a9e3c0ab043a075a9e2c60d24b54f0e34484a106261aaa9e0d2290e414efe37b815b0a394d2611280cd269216f29dec1c70eaa159299fc7af267d4eee06880d3003d06de0dc81b7277301d4039801ea76f06ac3a38394a76b1c341b653b38f5e15c42dd53b18ade109423f90eea75f089424f85bca75b1bfc0ae8356a7570eac96a53a98b0e075a9d3c82b106d40de81b840f205d4e9682b8df304f63eb29d1c27f1ea549b69368764a7434e849d18f7304f640829d1c28905063d129d0cd991b9209f46b4539f911e224445e88ad0e3e1e3c35153978b7a4e5c9cec831112d2cd624e848516694e6e2458b2ca733087c0d6857325434a8492f50ff86f643fa9cbc37b02b21be41ab5395a72a0b1c1628f52a72b390c1618e1c9c734e5471c82c31c254e5616382c51e894e4e72982c11ee94e467d69057058239fa580cb01174a15cc5844b018ae2161c580538f8ce61d929c6c16f0a514e2e2b88a8ea713088c0c153878dee1c6a9c2c15902b62da287fc15926e504968f788b7217e115c87f4121824a048410c53838c86107a9c0c4c30a752d062c185850ade2d029bfc03900f94df60ab8182a6f7160c2c28a8ea6f311e42525377800a003403e537596060c5c5a153738f664b6e11192daa6e3237c97ec003001a03120ddc1bb04310c9e19392fca6df1ed433987450ae21d8a9b6c69501c211da999c15d26654da60f39156a6bf02549a7c661055930ae6158c0f187d30ae24b847f1855486e35e86eea3330c540548e0ea31b163c33887ad043e125c974918d2569194632885cb0ca51f5e10e87d70fe2466252cc0ab043a126497482598faa03ba0a4c0dd04b20c120a0c1410292007a46bc5a702b6486c2de478991ae1e2452c53358c0e1baa96cc79d0ac930ee16b816a980f1a5499a478987560c6c96c856b0b0615dc1da867109361d640b5904b1752301c2558c3b015a1e240de8e4517ae49fc8fc80950ace4d3633482aea5b319c424d875925b20ed40b5905303e639140568ba894b3235c52c8583187d29663ac83b502d62eb433b80ad14b239140f9905294b30ed49a74a2983fa0e5a46bc759269a235c514867126d229641d48a3f015e0c5c9af536b83aa07f40bd53698b1e19c43d687470ec62354449936314e14d9e098821b03a94d8e10f849725d1235e9a6875911ae0ea4061816b06364d8a9b2c7450ec54d8e9b18b070ce202b472253638ce202ac722536186261aa29afc0c302d6391246bc8d726994d763f2882ea6b74afc0ed535982624d5e19093558e8e06ac1ca932703a94d4e19e8da891af235c5a2c5830b1e2d1246bd3530f5a2d14603821d0ce202ac46b5353844a128c8e2888d112246a4341831b26a62c8c0559198a6a71d1c9a8c67125694d363ac8a75169202ac9a68c090752030c0b58bad0cee0c54722534f862a2eb29a6cc3f09324d2e3d787eca2e31e6c8b88368a693118c4328890a68f0c848c4534586420e529a1c57f04464cfa99dc15d26754d0608d832aa67f497c99ed26d0ec14cee2d583bf0dfe0c841aa93399062228295ac7af2569158e1ec83d70ac54cde7a192ad20354cd60708304a6671bfc1aa533188ea47e493f532f801e052a996c6d702763c3a947d28f03a14cae0e08218a6531fcc0eb53278fe220ea46bc1ab0e8e235c0eb47e98fc21fa2992c19d029d4c8e339831909464b663d791c525b24636448878d23194c863f98760a63f00ec05e47ed8b0e1fb298ec20f0acd4c6e3ff8290a4ff038493f53198f8e201298bc03523f6007a98ac199006a4c4e8fd8076a62349b492f530f841e) (ReplayFast.packedGroup 6 0x84475d82df03e92aa666b8ae11a4e2aa466582b7056a511463a4ae185660b0c1628ca518ea2aae30791b095530acc3038661055e001404a914118ea0b0465243af9a4216bca2480451a52512c64681ed18ea51543ad8d271d7632945708d21289234a4a258c8d28aa1d6c6938ebb194a0cf466f85af008a511c54e83af05ae4d041ac8aa8953b16bc54e8571153d2aa666587a5042e32fc1838aa90ae2516c5554aa98b5e2aa4a2dc2e719ad515669085af28925136572856f15d5512e1058d210b5e51240228211025607d469484eb068e0cfc6528cdf05be4774a2c8d270c221d6c28a8adea8931e7c3cc9449194a512c81e8782a89751246528d210efa183c69391dd08b231d2a24cd2128aa323419d8cdf28b2346c26f944907765134a25945aa8bb1c4c29d545ba8aa516c6465449a8aa3234a24945b868e34a2a24d455191a348419d8cdf28b2346c26f944b0b5e5122a2cc5b10b5e4a9aa25c6e32895515e2d885af0b66100420185d5001a10c2a2ac3b922d60ee4a298ca51a52515463a803b0296046c19e8cdea8ab0edc1dc9453194a3484a2a94570ae62b8454f54578b5e2b8454e545595c229e2a29c79f0f323aec3c19451876e092aa27c0430a120542a26c2431531512e2d8853a95c30b0466b4045808a512c570858715c9512e2b9857b15d5512656b8ad90ae62a0aa23c79904160f22a22c2df1949092e020824aa88716bca1fc1f10b3550f69cd8d0ea8734e2c2dd51d3a3a604f2a05c5af0b6610a4215939b0b9a00148a18cfaa73716bc2d991af1aea31d422b8d26a7174a04355531983f216f2961c5b10b5e4b0a638c4d909da138c63c8c7125ef1aec90552c3823a1342953c3d9236d478630592a2a07b0b749564c6b98d648f46324ebb85ba182c9774d758b5e16cc32f84289ab316bc3c085989aab01542014d4d8f5e1d926a4d03d25ed2cd66fe8ebb087e3ae2593c5830e362a1e914925e90e308bc1c583c88bf7017c95342578b4e15fc36685b9014b48a438d4089966a4e6c5934045950e4e2c5444021807201140218021000e001425892c309b20294358808904ae3514627811310060d146b485011aea073c2fd832b066235246b7842d085e14fc26088710fb604f40b98d4d08ce11a4a1d92f10e7614ea6a6c44f1ae1352602280391a9917ee6ba84b1277a10bc2218d6e84af02941a380a5007201140218803014a00e402182570686353a12bc0430072001c00185fb1c22095a2fdc5d7065e0d6412bc2571a8d17263128e108113029496180390086172404481131aaa110c2808d5884af09946a54089a58602942e485dd0caa1ac401c80450086008400383d1263235146aa82330bf60224401834306620cbc6a7838f07320d646a48d4705760a7c8f0880504ae1f1a98cd2c3014a0d1c02280390b9235bc6a6c4431a99172600180070042010c022803907ca13642e44d4d8a0235d22e4c5c91007200c19e833f1a89200e6a683471acd1726335865f0bba175435883d106620cbc1c785c91a8a35e46b18113068a08dc0438d431ad220141ac886f0f8e358425f804d0a2e101c6b645c98cd6199c331865f0baa195411983470bf60d0c6268d5d1a92353c6a183591006351c2e4861b0ca6356a052c039008a35ec0218d5f07ca001c00180a48ca71ca432740a58682373419d8dbb18c202946fa864d0ca6175c30f8331073a1ca2961c3e507cd463e3a685609f37198416b86809f13198433e40a586760d041358dbb1b9a362c1ac80a51daf175c1304e938cbe10b242ac2ad100f175412f44bd8cd610ba1f2c03f00720114021800707b6173c306860907ca180c000880709ca215471084bd231d3886003880709ca215471082891ead3886003880709ca0a0c42ac5cf2879201e2e7943f07a2215440349bb834621ae0c8821890ab0a0c1448e8890a316640de85a28f8b06f42b4466f81c6129a25dc53d0e0a14d21fcc33d1dad000600380052632000442a83f9050637e21fcc3f905063a721fcc5cd0bd611441418e9f1d2a0fe47489439088a3a4a1fcc6b107a2186420a89bb088a3a4c217842d0a7e116c1fc8851109e22943e28899097619bc28b86d90e2614ca42ac3d1100f35746a28d5f1a5a1ac411985cf0bd60cf41a18d4d1a9e0cbc1988359071e0e646a38d490c36195c3fc8d428003173c2e68007000a000c08980010d6221541a38d791a5e21ac4388807067e359c198838f0732350c6b1486b898214fc21784451add21562e788551c420d1c35881131ede0cfc22885cd1ec23e24435884f088a3d7c216846708b63d741fcc619082a012c1fc4f89898214fc21784451ebd3dbe19f8f689c43172c1a3828b04ee38847ba8e111e4d388635881130b9e17342e592c3066209dc1458f6f1c42201443784bf0982145c29f8407085e3e22710ce2106b24e827b7c415009611147b7842f085a14fc22d84c1281622227b7cf6f06b23c827c4cf8f088a3e22710c38f1e4e350c1cc8f169a87195c15f829e90ab350c42a4e1186b209826a1c347068a0cbc709835904ee382a42ac33f068e3842000c0011a860a0c710400180023ec41418df68003173c00380011af612f619d8dbb014a09ac6c540a586820cbc1ac8dcc8003114408985cd004200141e882831f4211147cd842f085a50e429f845b1f22186420a804b07f2))) (q (q (ReplayFast.packedGroup 6 0xdc9404c498b6216cc625923d1891333e0168c86999b32d4665c0531c21332666e923d195d331e2d885b3197648f46814cc58c22496a62ac5b10b661002628c5b10b66315491e8c50994f16c42d98ce9247a32c2635c5b10b6631aa647c26b05063142646c03b191707b40a54c878b6216cc6904c79823607b48a54c67812a0ab2631c11b03da142c8924c5d823630f60f6912498671cd40ce850b241d2b4e1ac832c8f3f01140168c7b04fa31fa016cad30f3e00b416f8c8e805b2b4c0168c3d190500b63cf8c33005930f656985b30f3e16bc8d7843d190d2b4e016879f03de16bc2cd850500591e7e016802b1a36318a337c2370bda5042016c66f28a619bc016802b0f3e49e46398c770eb6495c63c47d3865e0e9a3cfc66f005a00ac02292590fa62b4c3cf82db18e52b4e2d78ad318791e7e3e9879f15a71a7416d8c768fa70b6c633479f8ade3102337c02d005616bc2d98c63191e322c8d78441190d00b60158ebb05be318a015c79f1aea1e7c015802d0fa62b4c280866e95a72b3c33747d3805600b422c8c8a8cdf115c64140b189f64bda016c04500561e7c62e802d1ab217b457085af0b66115c6638cf119ee08dc04382bf0a0a0f44a2d84510fa633d4694859b18a6072c011866f01610b1e664923d19550a7e3ad86d8805b3174a26402b8f3e0114647802b0be2317467e402b808a1e7c647802b194e332c68e8ae1199a341c16385af0b6610a432a85cd18ba33f4016829f10860f8c22a84e11a462b4c695429f846e0a7c15992ee98bb1424567402b8f3e0114a2a8cc5199e323c163802b19963472163c5b10b66186c30c93ec805700ac57082c70be608cc2d785b3053e1954214402b810e2b84163802b0b5e16cc3e98283050209ac62e8cef198200d40cc91d101c602c40e5842b002a052a14fc3d110021fec14f86b50d620e3c6708c8d1a55341ea2b8d07082a103462e8cfd0a1234a2667d44918fe1e7ca2485af0b6610a42e6845908ae33549308ccea8b7195c40087fb1a861ad4358838f19b6323467f4cc58f3e2b84a248cc4858f0b1c15d8ccca8ab35d43cf544d88ae116467c544984fa0112a21c11b029550f62528cf499f71294685479fa87a33eca21879ea87b1e7c2828cfaa7db341c91e8cc095a707c42d7851115a54b0e33082ae9ab313f49614d218c36186463acc95247a326a286c5af0a1a31d267dc79f190e33ec2808d59088a323a67dc43f19051e7e3cf8cfa98fb16c42d9861b0c3231f491e8c849a032cbc2b98c1e8f3f34843cf87998a121e623cfc79f08aa4fb225cc5b10b66186c30c8cb7247a34021fbc4b907ee1ef29f6c44319e533c62d885b30c361864659923d19e14e6e01a81992503014c03e52198b6216cc661923d1a111e7e686879f0a124a023cfcd0d0f3e4a041f7c04307dd1e7e2228d228f331e643d1879f289134162d885b30c36186465e923d1a09348667d85131a424864940c43f19f148662218d209a5316c40cd85349a4f4a043544d219a1a11546794d0fa7da4864a244cfb990e110c6454c8d8d7a2aa608d8330849716bc2d991ae808b2aa402285031a42092c67d843b287931d63bf85989553092c67d939b1552343c693843b1a4235641258cfb2736343c21f8c751552349c6948c8d049633ec9cd8d0f087614146904d1581fa129a125c24b28963452125d44d18ea10e4228824aa89b16bc2d991af1a1e10d46908c338a0230caa25c5b3094901160228173289316c429a540ba4521c7a125c24b1a1d3296929925e808b502c6878ca5008a10f467d544585b62aaa916c5cd055d346e2828d1aa38701548e14d1b8b5e346a022c5af2892011468dc5990772166a619c5af03e6166a3cfc19d0e7e48b2022d449288a346c0228d29194a19b4a058d0f0f3e1e642d78d210f0613742a0875b18655126a058d0f194a14042208d20a88b13cc2d785b109a2482c2e7940e808b1834022850707da144c90cd2190e6a48b266bc5b10b663552652d449194a335c2838cfa99af3294a24940b1a1e140c21d8d20994b51246528d210a0a349c66b8c751a523236a228c8ca843172ca105445868e5112652ccd718ea349c6528cfb19bf182492d4ca58ad65124693804507b6337c6528d2899bf34a42d885af191a14541ec91b7067e337aa24cd272892356469054499a4e502c687944b0c125122a25ccd718ea502c687925b289310ec67d4ae58a062b9266bcd2719ae3484a058d0f087e33ec3048ced8a020f9a66bd40b0886343a652cebb194a0d0c0ce8cec999716c42d785b3085610a400a85dd09ad2b962d7859895c316bc2d980a10cd610c2569c77f0b390ebe35e8330849735d469340458b5e011412587590b3e16642808cfb2736343c21f8ad2849701141d78d2715c22aa41254ae1875e01142d7859b1a4e2aa467d8acf1a1e1114569c1f318e92b3e2d785b3085610a400285cd228d2aa69cd843d1a1d2a7624b8ace875f16bc2d98d751a1e0ebc572842515a50ebe3c080448497140467d40458b5e3484a24944d1a4216bca24804504960ed454e424b85660ebc69085af289201145548ae11a4e092c0f68c8d1556329415e833b19960e6466f424b8566082c1088c7503ea0b1c1258ca495c334842d79449008a0ebc5548ae1194a335c16082b518ea332c0f68399191a0cec66f4ae18416) (ReplayFast.packedGroup 6 0x150e3cb879d0f051346116854909a24ee2286c1ab0f66087c2b9925f111e222c44688bd106646a43909189067e0752268c5af265512e63dd8870896f44ec0d342c7835a05da10ac21f03a905de10f81d682eb1ecc9c3413d868e0cfc64b4067881a492a018c6bd0dd500b63198031005600b43cf8c65192a00ec0338cc3067a0d0c6578c791961019e10a87a3186632c41b5833519b900c62a1850d198600c435780670e261bbc3078c95068232c425c8c8e80cf1344659817500ce1034018850d1986150c1638cbb0b6216bc09e8c2d096e30c209ec2150f461cd4658836b06e22f92018c17500ce1344659840d0c6600c42f883e3108621a40bb82c7197613042a1884b0fb616bc2e0813d039615e42df859d197917062868cc30a8605cc907873506fa32c22dfc17500ce1344659840d0c6600c42f883e3108621a40bb82c7197613042868cc30af21dfc65e450d82ea019c2688cb3081a18cc01885f107c6210c43482c7197605dc35884c1068e143464a85bf196e150465e8781087a3302286c4d11966150c28645bf82ea019c2688cb3081a18cc01885f107c6210c1e780470b5e16cc5708cab046e19bc3fd8cc10caa182c16e8431000a4502286c5af0b6616642868cbc8a87150c65e8503198616fc6608347207a32522dfc2c7197605d403384d11966103431980310be20f8c4218543197a140c66186b10b7e10f465b45bf80ce0f3c0238ae11aea32ac3378cc08a87134465985af0b66143621d8cb71aea46bc660845918c91346a2584d10a0232f465c8435196e092c6328d7508a23302268c17500ce16cca258cb908222b3c65b845d18190b1e2d885af07b246dc65784d109ea0b1a268c5b10b5e0f648db8caf25ee0b1e19f8cc282ef16c42d78113022232ec9538cae806300bc018802d192905d626c817502ee0b1c1a0850d19ce12e4268450d89b24bdc27484e31a3250d467544d18506314a25cc5b10e6a069429b42c782ee05d4163834719fd0b1e0bb8175025616c42d784ed24460f648db833b19c905de0ba8177058e12e464c84ed195112e626c812b0b6216bc26884ed0972488a268c4d90b6216bc67b84b989a24f8490542c782ee05d426c92f719ee328416393db19d60a2c62c42c789b24bdc2748d190c1e1cd437682490ef600f468e845718e105de0ba84e309be139464c8cff19f24f6ca1a81768363183ca18417798a60a2c673417582ea184426c85cf24161834163930d097105d626c83ed09b216c42d78175036205dc25cc4b918b213942868c60897304ac26c8283194213946878ca8836306c426c812b1a1e0b1e1638d2509ca3462163c4eb09be347a0d8c4d90b6216bc0bbd40f09a105d626c9216825b16c42d98c7480cf04b4033828918a104b62d885b319a248f4656408b8236054a033ccd719a2019c9ed827d193502160f6931e80cf335c0458c9b24320d1c65a80670bae18cc3cf833d0686021465383590de5022e03385cb2545019e31991c300ce02140ba8ca70116326c01693db068a4862045c067010a05d465391c3196a18cc096834300561e7c90c8c6318d5019e8e18cb500a608543d1831f00ce0da41304067a386019c6258c9a80cf0cec65a863327361e7a023c6330c2a186c30c804718a2470c033802d0f3e321c0bb808501160cf46538c33243105de31986150c3618640238c512386019c3cf8175194e33a462e850b243105d68e18ccc80cf186c30c804718a2185465a812d190e4a8c9ed85cf24320d1419f8ca700ce0212096c33b068202146658ca6811718cc19a8337199d019e3d28217196a0d64197832d001e0e641818262808f186430d863318aa022c90c8047005600b43cf8c6b190e067401d833d010a046c64540478c32186c04592190f3233c420d80270b7e17042d784ed067e0f8c421884b108e21a43ed88a5010a51646638047022604f426081cb0c721b643ac857b0b3e3412023c61b0c32022c90c833f010a5164663879919e2106c01385bf09da0f8c42188690b8204b426081770c32186c3cc8cf1011648642768347190e04b40238c4902ea169430b85c10836009c2df83e3108621a419f808528b2331c25f851d10fe1fd42e185c50362019c3de40858b6216cc66440478836009c2df83e31086186430d85c30b8a011c3de808524f231aa045cc550c32186c3cc8cf10836009c62486170b7e17042e185c50b6216942d98c3318fa18dc26c850309ea0f8c6828cc71086044c43484bf098215042a184b915c233bc0bb81750a3a21fc3fa80470f7a022c1634cef99de186c30c863709ea331c2818d050b82136462a8c3318fa044c3cc8cf10836009c2df83e3108621a4260884b0fb61cd409e85730c722ba2677c61b0c3218dc27a8cc70a0634142e084d918aa30cc63e81130f3233c420d80270b7e0f8c42188690982212c3ed873502e604f40e586391a0118de30c861b18aa30cc63e87350f3233c497b8cc709c618dc31c8c3699bb44bc6574c558c32186c1458ca68f33186430d861518aa1e646538ce92432141c3068c5d0682485c6434c5d8c32186c319802b005a1e7c6358c87066a317466e4ce98c660d0c1a28cce8f3318cc3cc861518aa186430d8cef2432141c39a860d0dde1af466e833b19d133be1a38ce9a3be321a3ccc79f18661e62670c1a500724a02625ccb5034a)) (q (ReplayFast.packedGroup 6 0x103c7c6846d272a100434b8d210a4e45e42ce540f878a173c1c3838b265a3d9ca04860d007e3ebc911833f1d35502639a8612a7db4d7c1888b5327d71a542524b898ce22e229f0c3c50f4a0e1c1c58261152a000c02d922304323a6c0f0813115f14ea69d1869d1aee172c9ad806f26860e149d4869504ba4f461378f24a75312a49af53a39f5a0a246bc535fa7461a7c9af53a39f5a1a847cf4fa988863ea290bc5cd0f4a3eb43508f9f19ea04047c7840d1f0a00e467081a5242d4e6e28092d6a72b11b402f8404a723024c0f080c4a71f0e7c96a538d9f5a343c6bc535f8d3a3e728e3c005238d4d6e18d8a30a5d74bac431528787e64a1c28e887510ad4b8e97185bca693216c4605241873e027496a521780fa493400691fb1d030e7c1574d0f882a3e3a074c7970f42183c3028d0f242e03a439f83c9175a08bc1158aa1160a0e0409890ad1dc61b3c9208543175d373e3d990e681d3183c30283c51d022eb492c9155048a000c0038037201203a451e830f16ba1a549a48dcf00d20e1455053498956379a740c6050c1e173c1c3925922aa000c00380371d0103a651e80e701d237d489c8d3ea42f343c302860f0f2e1e8490b873f07924744117822b22aa3924020831b141e28841bf81311dc54d0e18d8a0ea42f343c90b532d8f4a0cbc196839b023e0862995c3ab055d4bee0f8814ea5ef087c87352f3812a0bfa977d2530b794b761f9851ca42f181430785cf24b245541228003000e00dc1e2921720124bbc6e7838525b94bbe6fa8d5b0d9e0cfc6958db725d30eb419852dd848a455401b90090636283c1229155006e0c6c804806f1461485e2e783c5201239241c38e81865e373c6db8df5067e356a724c31b147d373e2e785cb04c20cbc1378dcf1d56381619f8fc49abb3a04702833f1c91343e6ae869d242e343a967c6f90e354a4e09885bd111e22343f091a902fe49860fe81d09a1f181430787a10f2e1cfc6875217a42e3572927cb0507562de2922c7ab175e0ee406152178d3a183c92c915504e20a240018007006e485c1c38d0f9a1e2eb290bc5cf0b9609841978d471b160cfc6bf4d5d9aba485c302860f224642ac8aa8041068a3c4289cc79d0f2e1b3c89c8baea4471e940f69219a2ae052a68dcd1b1181485e302860f2246172c92c91551e22000c01b8df304de0cfc7f28e11210d35766ae91c1050e0a246e54d5d8c1e172c6ae520f84624026804920b8426040a8f4d1a7021242de06b86969bef105420d90b69b732ebc1dc8b049abb49648aa82710512000c01b8df71b1236e46ae51d184620f228e2c3c9238707a406151b78e96493a3c4cbb10f1228fa8bec1ed0296005405e514b8262086c9ad51398f0607cc061512f81ae040a892c28923d136e619f8e111b71439ea0585bca16b04dc57e50b388d2456283ac31b144140262e685cb1a0a040c31b80d50d2d3f6e37c871e9f2b3e547c084411ef53e5621e84531f29376e02a91fe9bb312345c74dcf9fce09bc6fa4d2b86362902694c7b10df21a8c38f88bd1155348606a82fe9a3b224468dc8ad0d45346639e86509a1f19145c24d079a0e3dec2228e149a0f115c21e8e189a0b081410781029a074384883843f1d05340623491a099ff056c96d4cf780aa101267ac46d22f933ae2e685cb19d533c6114810299df22e438d4ceb85f2097c00682ac99d30be41554ce786222e1266ec5cf0b960d64708800f06650a8e9e782a291c7088c97d48d78446235a3ecc31b0fb10afe15f88e28653178c194429f8bea0a7a12bc7ab04ad33462469348864f016c1934ccfa72a4e42666c7ad271d332e10f93a899931ebc9a14cc78b1a4cb262cc49f25b921c630f8c588fb721c43ed4617843e185a12cc22504b10b1e2b982c680cf17c40334cc387865022660c0cf25e532fe0d992ce997b121c9494cbb84723f6a2dcc5a70b71233e18688ce919b0f0c46648c78f66231a14ec2bf0539186e387861a899b1c242664cb989ee4faa65bc21f25d122be1e688ae912b08dc44a4cb585b24d7a659c5af227100b60168cbe996340241738fde995f08141078106995b00fc94c4caba74209e41438d76853b021c32b829c994f153421748e1812a0b54027805311c2325696a82a8991f455c0a94c8b806a066c0a84c878c3e18843d34c798b2631e263ec6f906a931e626181bd0ac931d61a083451af50dde0378377271131c62ec85d10c9131ae02e840298cb083410381f498c7003c0b493d098bb198c2184c598cb617fc2f44c558c4e1012628c0590431312e2488495092629ba624d3a118670a1414593a2986308a406982188ff730c46198871082a1fea619cc310fb637442088dd2986330cc4388c310ff530ce3ed8dce986321c420e90b2985b3e742098f8c8ff71fec8654871883221c25f2cbe5081a102c88b4be5a1da105c8734ae195c20cec1a3907a95c33c1c19e8ece9247248c19e833b1df1248e766834720e924864909089068e3b52490c33d06763c4a438c41b081e43923fdc41d082642d23edc7db1bce10346ec47db882e102c6ed4799a41209840b092448c734bc419846378b66035c10c461b89ea4e3230bc57324bd171649089230bd10d2e190834a8b871a342f442598626032c25182592389170633987ad0d5116fe066848f0d0e11922aac09f0aaa10ba2cec095055d) (q (ReplayFast.packedGroup 6 0x1e843cb91d1079208bc39f9463214a455400185eaa8c70c5c18a8a75281f0e0c50d51c39c723dd2898c1b50f2e0f248e891c2956744c41c08375156544c65f9837315d9429689890a50d3a428a855c05b04c1425e142826d1ac1387e8558dcb0836425a706ce0d1c3d06d668c81b4a16f17342e5925d216e041a7c8c50107d13d7619f8e869d233e44748833f1eb93e16049940e9e7f16741d5808099c33cfc7c241b5836a03a4a39946319c233d48e087a1034a14f429d94750c264dfc279947980a214a2a24c53d0c3614ea7d4cfa9199e1034a248f3f858a3852670c79d0f2e1e941c388dd0716470407e8ccf01f204042e687350c2633849bf800d055a4c3479f85010a860c241388bdd0cee3c9a7d4ce171f1f0b147c74ce1a382184c01c8ce11f512386019945511c1292618b8a48a8e717340da946328e20f142e5869701ae51cc08354778f4a1e8403e838d001e47eca2f9456a8e700cc1e287a5034a51caa3ac61b071951ce03e939123f551c692e946980664e3e06a83c5271e3ea2a33c0d50f3a1e943cb80fb00663ea446e8053071201f2a31d2af036951563ce87a50f2e2374029838500ed4e367cf82c51c3506d668c81b4a41f1be46e74f95862e22ce1848bc69027204c459475b882a385a166c677184906d60da920f01d217341e29009059a319ca3342cd81d2483c0da9455078a47a480480f701460dbc2e685cb0f4a1a54a33829519d6167404a810f260a0eb41d5821902ae0644166938d28c61734309943523423e52166cc25165a2b1c10d813102fe1f7c8d4880b1042076c166875b0699519ea33828928d23eb2a37c05f04bd51b66b082711aed504602d9410a8c700fc06241b5a41e06d4074515b8f3a1e943cb87a122b648fa0dac31728c606d2a35d467271a0ae479e84151e653cfe667869d1c3f3cfc15b8e1ea8d30ae479e52f381b24bca0dacd190369519e6bc935f8572358a706c2c5057238323e1c8031af506d61e281b528b6292434a935f062a1f0a9afc5cb1ae23e74920841519d64c147c552419f3e0ae479b47c388fa29a20dacd1926bd04d678a82c51c11043e107924105fd02366ef8df5081a375a032c6cf0f5603342d682210e36230c45c87e510ce080c9ea889b02fe060c231810f011a1d14098813500ca06d43e15465838e06f41de546389521a54524c31506122922a30c05d0a4e101aa2fc39b0661516e18a8a60a41f515490780e8a747088c37c81590f66516a982d3052745483e30286110b9645541228003241e17ae18a8a61061217ac524545b8b7a223c788c7e1105622f478853a38d2a1e9420491b5001a4e8a788cc7d02fe0cfc38d4f059e223c12a2ac31701d14c1634a87a50a4e315400680dd26093c46350869f1e213c16782869d1e05207609b86d3069917ae34a8405063b12a43fd40e981d217ac18e881d242f1e5ca2a481d8f2e0f248e88ba7045e28f45508069061e2d7434a8b8f091a516a400d33b17350c8e3d586cf0e350c7619185eb01d2517c32885eb01d20c8ca2f8bad0f3a1e943cb92af10020e145b788dd170a191418e8f25049e2d72400c0e90bd60c8c957945f175a17342e58b850c8a0c745ae92b71e4a0b9c79e937705590c767d680e3078a0b9406a831d103a2004a308fa9007200cc90b8e1ca8c333ac9c78f3d00660a7470e48e18f4a00cc03b88e12499517e39e838b0f3a1e5c3d2838711ba0f1403f945f15422dbc2e785cd0b961e9434b8b5d01ae093c9968f1b06422de41d58b0502623a1401a9218a8bf1e743cb87a5070e23741e280d51f5200e4a04545780a601441b643238bd603a468c832292cb1ecc337c2230b7918ee1908f6a86470f141918bad0c762a841c2866f2012172c5c286451aee09bc7cc8f248cdf2eb451e8b850c8a01b46bb463ba8ae2eb2191c3c50b960e1c1c58b6f15420c8c5ae825d049e3c941448d6086472dbc4b285cf05ca517c07180d5063a4cb440e8b8500de35e46bb8d6704e218ec1918d610cde33ac6b1545f8d2a2e3c5c28a3d00d61224a2dc4ad1ae1515e5c2944d80de19146bb45eb8f2e17aca26945587924744117807ea8a73e8419c8f60a89b03a42f58797079208bc8e8934314561a549ad912d095a01bc6b854499f5a3e3c2068f849e533ca4742833f1e353e663ce87a50f2e1e647cc8260a86307b4061540f83c202f2515c311063628aa8bec03b22f94fb61888a90a7a30c445a78b5b02b24b6a9d4c671161117ae68c85eaa3d317342e591e8a7470174982d2d522f20bfa7ccc003272117ae074935f078a17342e593051f321a7495780f901fa38742f5921700724e3c7d4869708d211147cb4fa98f4a34849d1807d031a086404e8fa8a7471e940068fa923f54e3e3ce87a50f2e2374029838500f9485e30991d508b23e9a2f5c0fd1c3a03e467a8f8d079e0f142e785cd0bd61e743d28797070e0e2c46e932d1e4a3d9c30e94090c1a4dfc7d7800d23f61acc7d482ad1e7a0b9c15f4fa9a71e34827ccd35f19ea17342e58fad1f1e4e8c07e8e1f2752485c20686971f0a11a498685011f523e629d4c79d0f4a1e5c3208271170e3c9c1c388dca74701fc9ad84b90c7e3922982c0e926be0f142e885cb0f4a4e8c34e8d772752402407b93ed281e4e547c1803f27220864982800d27a250461af8260a72b03dc2e685cb0f4a) (ReplayFast.packedGroup 6 0x16ec13087b3070e2eb20b3c1d701d209943cb81cd23a22e9c11882790146173c2e685cb0f3a1e945d787af02ce2c14400869718ce035c1de880308f647a40199391074e08641ad932c9007087c65b91c3111e2234098833b105646a45508ccb070a07f46954801900607320b3c2310ba217342e58685075602cc05b81e116f237c43a386970c6e059c33f880116dd075e0e680a30622075c1dc83ad10062bcc5ad8b510f6a087c24b858503564a52401c2310d2a2174379c4a523d113ee12088031abe0cec6dd42c789162a5c97c8b8a83b751546ad41d7862203a413d826504fa07342e586850de6075c5798b6116b61eb43389363092e34720ebc7970462474405185cd0f3a1a1434a91a1222621748f4847b03b62eac3da821f0b0a16ec44691a9058e075c0ec8ba5035204ec1a385691e1a2e5c27d915a90bb1e5ca3491d083b7173434a91a10b961e740ed85a30b3e51942b4913909fa13ec6a383471b15076e2e691a11e1a076c5c6885d173d076e0518587043e37bc8e18601068e076a889d37516124ea457d87b50916160c35188b11152224c45a85bb0eca088c3678a7909722c1a786d4650acd1bce1d580b303c207cc0f68df116a22d843798b5a9be308c43cb91d101aa44e49d54d2b86a22dba3c4c79d0f2e15ac2c087830dce2e4a0edcdf101fa444a0ecc1d903ee076a379c6710f5a1d1c24b8583256a4f2c78681f711960cec8bb41cd81d21e2413281cd058638dc1608ceb1c550736379827b04ca09e451586950b9e1e5c3d08a3d171e16b40668d2b07922e9c103822f045612345508b05026247140e68baf16de0eb41b48aa9095a3b7a695c6f3147a28ac34a8b8f04f6099413e82791a562c145d3821d019a16b424691b5154212e41c28bad241e2dba8dac131039a2dbc1c38bad0f66238a0e6c21d078205640bd87dd0fc61f8441387c90d06223c1ab80eb0f0e07342dd4d2b94561a545c785ad04f6099413e82790d0a0eac1dc8b79175e0efc3a38d2b154212e41c28bad16de1eac98a4d2b96f21d1c34a8b8f147a08845d38d2b091a1ebc3648cc917261b949228bac9a5728f41108695171e2e9c24687af1a5649845d64d2b947a1a545c78ba7091a2de411585cf0b961e941c391b516de0cb491a46f384f609e451586950f2e0c5c18d8a330de641d469583c9147608bc3da848b268644c609888e29a5741d418b831b146609ec132827d04f2173c89886c90c02479c25c83851c9228b49e087b10df20eb438c8d2b1186224c51d848b196d479e364831b062e41d413d826504fa09e49a1813123ce28b41c38e490f620612898c31b062e09f41328a3320ea09e489884b9070a39245168a3b0df21ec43ce8797043e122c98f8d2b075a1e0c517856b279a4e742dd531f8d9e32dc9148718a2630c6c18b826520ea09ec13c934323ce28b41c39130a3cf086c098815902f61f743ef8827116a0d449d68357067a0c8451b878b145e0eb469591e70ad615ec2c68a39146a130c9de46f3862e28ac34a831b146616b4132827d04f21e5c34283ab077208ac5178d2b07921d1c3d6931f26861bcc9b58a3aa8ab0cec6db53c1945e1e743d28797145a0cb41908fc511ba36da9b5c6c90f5a088c2458cc9146a1b949228e48a63f0efc25c83851c9228b498ac6f926724f32379c317063609ec132827d04f21bcc9a141858e42230c3f28181830a07e40c046f3877234ac3d6879704560f241d58a2b0d2a28cc51d822309161bcc72492618d9e49169e085bc8de728bc11586950b9e172c3d28387236a28b4379923583be4c5419091391afd485e09d9234a38b08742c38cb72386223c44680e50fc246a49b548e183fa07523c4c797238a03a40518a2b06de0f1490b827d04ca09ec3c486c90c0249141219455160a238425c8385175a2dbc37c92610e392386470931f154151561e285cf0b960eac0f091391d56361c19d88e11f8a0e1419652458c021b2413d826504fa0f1490b836f01460c5c18d924520ea515425c83851c9228b43d8947aa8ab23849a1931f8262356a922c601078a172c0f0913928c6361a89cc79d0f4a1e5c3d09411247d1e2613d826504fa28ac1e2921706de028c120931f04861e245829455175a491489c9473070a2dbca3dc6f924c21c62a39c8e1154204c46af5455947a08741b7838707162dbc4708aa102b204c40bd8d5f0fba0cf441383508f130f1490b85cf07720784a2a87892272456ca31c1a511c151560f083ab078a0e1c1c5832d11c2200c8ad531f84f6099413e85cf062e0c6c98f80c2a4c3230c45c87f1104e0d4c1ab833b03f2498298fca2b078a09041dc83ab03c234ac98f8e490d9e456c01994550ca23f9a8adcdf522b6362a98fca2f078a485c1c3838b145a0cb44708321100636ea90bc7a522fa07b498f818901b2024c10c51c38b0e32dc8d581daa36b173c1c3832d09522b82898d075062e0c6c9a18e49147628cc09887b10916238a83ac31720e928ae5248a2b147a0c3c5ae50a5a47a46d417f4ab3880a037417f4a51a8de017c34a8c548633294418c8ab29e5f14f429d84f10a5106d615c8f2e81d303a40da92168bd70a1c1368f2481d306d407491310bd52946528838106ea2842528ca5106e628722f5c5eb0c0a42922f5c5eb214b458414291c28bd71e5c8e88a490d2a172c308860f0956))))) (q (q (q (ReplayFast.packedGroup 6 0x3f9c792833d1f89293e31d87e70f2e08bc1e4838503ae03a231dc6f30f2e1f9c9be80e9045e0f245158dd90d2a0e1430586070cda173c31d93c1075a12ac196819d14d22b8231dc797045e0f2425c93730d9e0e146a6938107560cb418a824314ae18ec5274d4d8d9e1eac1b785871a9a0c544688a4f117a4b3a6ecc69502d62e9c6ec8a3d07721e0458280c3095616140558e72997b0c2455647e7a6c61f9c3798aa101d20c2455681d71542090c3cb823123a2182430585ff0c0e173c9cb8aed216e2b1c3228cbd1f5e4e3c3678007006a2bbc9748920a7a30c5450d5343862e4fb2936c31726853d864908923082a1f0a694c58724da32da379c3170f2e3d848e8836f0fce03a42ff866d0d0a4f441dc878127a612e41c286f3262a124c1888b5f1a522d3a9e9ca95153e4fb453c8643093a161434a84a5221d1bce3cb91d10d2a1bcc03a938ea7a305ac0744f61862e28ac34a87e701d21e5c9a1822f079205ac1c2860b0bfe181c2e783ad09560cb40ce8f60a7830c5453b50b5826242d29d4c1590fc222f40c182891fb54ce699c8c7c94d30c54534539d844616f444691a902624bbc47181fd01ca0742919d2330b754e5e3cb87a1272b0e1c39f4a6988fe29a26eccdd914794e065828315144d4df65378315174d4dd618b8e48a35746ac92f4e91851209ec7485177835645da7b3cb6727462e427b0cae10d4224864908e919d223d9c7d74ae195c23e8474a833f1ec11f0e27d87c2a6e70c5453a530594a24c129adc24328991f9e3f3935aa6c703a430585ff145601fc34a9112a41f06ac90751e98486248c9b993d3081a34ae15b8e148fcf1f9c8f48d2b170947a6074816b01d247a43f3860b0b9e0ee41d68781065a4d8c5dbc30917aa2edc5df8b0f04860c842c28f64a6c71a5442e86f29a5747a43f38ba709221f9c5b7815900de03a42ff879723a205cc1c6823106de18243058d2b25b6099412782710f5e2d747ce8cbd175e0eb442e51e982e61e5c8e887e7070e42dc8f48b8506124fac5e351e982e603a43cb91d1070e42dc23d87e706de4d8c0b583b926fa4dd285bc797046247442e791e9216e00cca3b537d861201bc5ed8bd5161e44c63d99130a6eb2e9c5d68b0500de1ecc2489130a6e7090c6ae82b71e7934a631f8d288fcf1f9c9adca2b0d2a05cc03f80e90c1617fc889c4ad225a4912804c31726b5075e3cb823123a217342e580d502d60ee41d6885d2012075c2ce800311be348242ec0d50f2e47443ce87a5271e237400292d48fcf1e5c3f391d10462444c42e9314a2270c5c889536b826205fa889c7970fce47449b1806f09260e1c1b793d106221ed45ad485d8d2a1bcca33885c8fcf444c3f38317170d1f9e07491130cda1a1418b8ba90c861f9a889c1730f2e4744389911307193d9e19f83471ecd444e88993638d2a1e5c8e882310de64e3c019885ca63f1b3c5d55113a2264c5618b831116a5444e2e685cb0d2e1e5c8e887b10e2608c41b7817301d219b42e786850f4218fc3f3911300c651dc95b8007006642dc23d86a302d622ac1dc92e90fc24dd41b6821b26f9444e06b82310f4a40248f4846d02d60ee41d6853b0a7a05bca1d84c30432048404981c89b6f05643d890ff27121a843f288c31fb51f9e24e87e69a3b35dc19e8db6997b444c804487f8f5e15fc92f487ba2fe060a38ac71526e51f9e1118d1c8a3b05641f986ff0a3a21ec43f88650fce32f40fd8182a53b2f94867529583fa074a922d245051209f46b8528f82b231f2930c21f253949167ce827b1bcd48d63d991c4a4470564907c13122ed479e45a88baa38b088c9cb51c38f6a16f28dac7b50b693a464908e9a9247248c748517784364a3c0bf515b8b0a4a527bcc41b082a3de289ccd711efa106c7ce51139aee4e547c140e98ba603a2875c10f0431423e97993ab01893ed601d92229e1b0e9410c4d1d8f6a34742de47e98fd205fa729c1230431393e3da849d25b538ae8478e531c9a10f47274df1a70214f26f7c79723a112de2e985d1096d36260b7836a9a6734cc71884151c6933ae28292fa974b39fc730840d1ccd200e73f8d41082a399a3eac321145d07366f990dd081e43aa075c2250b7a1f540754167a122370c207909a81d303a40e6816710060b041618e3719d60994715480384ca09f4118900900c642dc23d879723a217342e58ba5170a200c34b92b708d22e9c6c48d2b86de0e1c1c58b6f154205641bb92db0fba1e1c67ac82706ad200e11890b7201233d43cb91d1271e01d401c8241100619441c694490c25200e1208802974b099413e82312012018c85b847b0f2e47442e58311174a1a542348b5b256e1ed46958d898ca23f9471484451fb934ae1b7838707164f449f64ba58462217625290b69003048ca2f4167839a03a40b382c3056a099413d880110ba17342e58c67256e3ed25c5c0b303c237c2379c2310de5200e39e9408900336546758d888f131eac0c241d7818a4e4404a91391a41059e3cb81cd04624744074827b04f2028c2e685cb0f4a075c5d3816707720eb45828b79043e1e240d581770fde46a43f0888d10021a5c06b880323d200cc9c8821902ae0634550813102f5200e23d85b690031e5c11883b9160a028c3c483ad16f206ac0bb91a9111a087c2e6859d23a2172c34a8d21171e44e49c8847f0006) (ReplayFast.packedGroup 6 0x2e2c552836d17320ee43758a9b0d9e207433893150c7e448a1b6c2c70f2e2a7c5c587b123a203a41b7882102e61e8410d81311f321b24375941d075a3e340b7947507aa189ca37836d047e0cc42f4800f0d1a31527ccc2c70f2e2a7c8e88b8b06de2d94098821b0f620b1c0748e91153623842b58543903a150a7c6c31116b1238610d925f111e22343f091a911c205fa748c58718631b3c5934b9986222bca54dc31116c1220e441889e9043208454d4aa58c3e1922410c16f02e62a7c16380e90f3a1e943cb87a1154a2e2c3778821029e077c1d58c3115520db4904825e90431b4c09b882096cb0c445ad4821a62a194431f8f12903b196c33e47218f6a47441b78aa517161b4c39086a10e3a2d9445d882104f620725c5c31116bd1c860b987208fbf088c09887df0b02489c0fe9230954b0c445ab4a9f858e28aa348c37b2745170e34885c2953705cc29c45478a8e118a0bec581026616dc928817c952f002c00c80c49527056437c821b12d1299e369813b015638224b4c1370da6498a486c90d121e17a24b0c96912d617a24afc95f12c217a243ace910f8521ae019807c90bb088c7e293a9111d1f7e111813324a6489a163c69510d603a4349864d058e1e5c11783c9048e21743cb822f0fbe0f2242eca67095a069492247df8d2a069425291a68a3b3e342078f82858f1a4c3cb8aa5046221ac98291d106de03a4123864d0d2a3e641c382c70a3a2a845c78ba7290e2dbc242822302b2060c96d87dd0a561e1c43a92dd1735147607486930c9a1a54321851d152e2a4c243852b15360fcc37f815d1f1a09ec943451d8d2a01bc29593851c9e2e345cc851d16d90b1e7cc8aa501d21a4c32682c715422e9c5c994870fbd0b1e4358aa50f2e47447cc83870c8603a412394850d26193434a879d0f4a1e8439a8535058e243c54c91f118c62a7c42e8d771bea0d1c7da4a9f954a03a412386930c9a018c54f918502762e2c53c42c78a6a190c3cb8247290a1a4c32686950f3a1e943d0806f058e25845c891f1026e318c7da885d90ba23746458d21073224827dac0d5046246147da8d5a858f1a4c3cb8231260a47441b787a1058e1ed472788e302ae04ac294918712413e663498797154a08c4982948523a203a41c68e9b8a7a14eca1d83d9098a47c25c0c4c50a792d9609b8e9a954b21ac03f80e90d26193434a8a67095a091c922486ba9022a943cb91d1070a08c406a86930f4a06948c28f99021e21aa552cb8301d25204a42895323e21a4c3cb8231260a1a545be8b85152a193455291d106de091c06a87b509162e041c38b6502b24b6c031827b05124cb49f0918497032a5411187b506de0e345c386411f8a223c45e871f0dee2e04262943aa90f2a8407482470d26018c54f918502622e2c5825485847a08ec69050b7826e19043d88e9b8da606126dcd0b5153204ec53c4aa58f2e52048e8836f01d2091c349864d152a2e145c18b7f0f6a0b1c09b8a9f11c51f7e09b879723a20dbc3498db9030211ec3ef925d2352028c5c590b716090b1e3da879723a20dbc06a82310d261a541634a9f8462035454f42c788f6122c92e81091716018c1638afa953f018c13d8289230a3ed474d47218f621904369871d118622ec44987e510421c8454f8137103a09ec0c04721a38646d491382230afe29e41dc8aa48e3b1c843c3871ca8931dfc3764db984460dbc1c38b6f026e05646ec94490b0236e2a40d0091709490634780e90cf939267248bac995732ac14293a09f3f3e7c920547f8f5e51fa052c7b30da615f4052478586421be41a48785103e07f4a4047858692207c410883311760e543c28718a9071be47ed832121ce22e40fc9481904e31f2677c6f919dd51fe2c185b483af19dc0eb547d8b0651ee3d986cf28f616d2519ca33090a28c2a3dc88f111a22f445a871b0f1647da9ccc0af273151de04c82aca8e7309c3698c1890c332fc4308cc0a4c302bc9304f9f85863e7aa34c15906ed45fe8bf9388a8cf223405791a924c1518e8d48214a0171d843f9c7f303a93e7e80582b51f3d49c69389364953b11fc54e5311a6224f2a261c53b098614f2a2fc6cf27a5515663382ad0132040aa26c27d04ca361aa24c7af25b54e5e9cb849108fa2e32a04d0a32136103484853ed89e614a25f2cbe521be104485c5397970611fc5be40a5814a16d28b7c21b22dd4d8e9b19396a7a71eac2c18223164f4cfc3c58b268987130ca1d53979f3a09947ef5255a56e49529b1c27d04e23c8a996c28904de09ec7924e37856a3652706ce371c19095e11182570d9a1e2c66445958b2a4aaa967c7b30d9e160c38d878b0eb94a56519847f1475498e8b6871aa16f16040ec4fc58f6616f2677d3d519dd39ce413883306a20b9c1c94dd9a4a616da6a6c13107021ecc94a92ee9a5305bc1b647898d9e1e225dbc74704461ebc2c188e30b7a4b6c99f888b03fa498a548c27b1d3529a651d830f16b5293e507830f15211f9e51f830f16bd1bce510830f15e518ee520830f16c1075e3d986cf1a5103a62e785cd0b961e5c074860b0de61f9c11783c9070a18ec52781d70d2e035c996816b07720eb43c08bb683af1e5c11783c9070a075a527c63b0fce1e5c11783c9070a12e437980e90c1617fc30385cf0b9a172c5d68b6f149e1a5c5ae825d01ae093c9968b850c8a)) (q (ReplayFast.packedGroup 6 0x11b468dc67d199133be34b840119c7199432d8cc9a8d60ad41619011200a10546ca4cbd813a08625c5c0d527d6490a379c17517161bcc9a18cbc9987081498746f382ea0c243794cc1802a0532593c22307022c9a379cb7b17161bcc5ed4ca58d921c723f3c2070fcd31e63e693ca92b704c410d87ab0d9e256a5f2ca4902e92ea62d391b70c2d1bce5d486f2964f1b3c3d98b2697530c240ba46f397161bcc5bd8bd48de72ea41dc8b7b17161bcc5874bb19d0e0ae474e46f387021bca5d4cb8b16f62ea43cb91d106de2f54a2f8bdc97532e2c5154ba58b0e46ac6654ba38cca0aaa5cec6f702b645b438f4b9980a205c25cbcfa905822e925cac2c30582381a5c5c797171608c48e8948501d21a4c1c693051d352e2e5c5817527a249b45c5c79717162dec5cb823123a2035461180e9154a1a3c3498175048e0e349828243172a4e3c0028039006a00cc7d4867b0efa0eb496a82af06b247a25cacb8b16f62e545cbd37302e92e065c08528972b4fac8d34b9180fa00cc0834b8b8f2e2e2c8e893eb28e2469a5c5c0e9154a2dec0ba807f28b605d4074824726b52dee18b817496ef0be48b44b759c724e4a5b9c2c3056a3ac25b6c58503a52dae051918496d3056437c8f1096cb3f1437b940a953f15ac28a463ba0ea4e021bbd37526e50b1e18b93c082fb093c9d641758c7612e454f8175170a05f455082c716ba18ec3cb91d106de0e1c5b78159049e14ac5d38b9b06ee4d749d64b63875a2de2527cd8504f63c8a0bec17515422e4c54f82c702ea2d7431d879723a20dbc1c38b6f049e05f45d347878c3e19320bec159026e088c0bf87dd0fc2209c447835706a21e1c1909227249d04ce5c2858102660884035849f0b6e05f444681fd28c518ee31d8a4e9467127c5194a698022101231dc175174e1ecc163817516ba1e5c31d822f07920e145b7824f06de29a42968b85173619149d691651fb52d465f2929c953722f438e4a698c7605d4163879716ba2eb45d38b930f6608bc1e4836f070a2dbc12786f90da61c6c46188b91126209c91393cd249d293e0ba8bac92d3175c2ee8696910716b465f874b1105256e0ac86f924c523861ec83d52876256a438c47f198118ee0ba8aa102ea18ec5d6417b8f5e05ea429c7af0262238231dc1750c762e9a412c2130211207e0ad87e88fbf3a7c1328eac8c7718ec0ba87de8fcf084c08347df8f2e47441b787df160a0ee4a2f8bae8fbf1e5c3ef91d08de71ecc4ab463b858e1f9c1638a690c7605d45508797079208ac0ba83810f6628f45828499273918ee37982c7149e0ee41b7945f0c751bce37982c7149d1bce16386f30fbf1ecc4b4463b858e18ea390c58d20150db63d5836c8a87059429942eb8f621b3c3388d1b0e3105d61638a9f02ea1e5c8e8854317164d0c1c287df0df21c841dc8a9b0d9e2d942d387b107560dbc342871b11724f541754721858e2a7c0ba879723a2150c1b7934317162d945cc83850fbe207c10f87b10e4216f240fc49d26291c863d8888f117a19047ed454387164d0a1b6c21f1d210d2e0d591ce82eb0b1c5b2822302ea0ee41d58a9b092e19c42c192b50e8e0bae1888b5084af1e9408180b703c202cc429417b844604dc2bf8ca482eb0b1c5b28175058e2a7c3da879723a20dbc1c387df02b22e640988223092e4bba0bac2c717162a7c16381750f2e0ee48e8836f16ca517c54d41758f2e2a7c12b82c702ea05ec36f82c71f322e6212bc2c7153e1e5c3d891d106de2d945cc8a9b04463a420bdc72116c905d63cb8a9f23a20dbc1b682c701d21e74342825702f60ee41d586eb065a05d45af8ba916e22ec45bd87b5044605643a38321267639cc5ce888b119631e45d1857126ca1a7c9d941758f2e2a7c1d583b923a20dbc16386850f6221c43d88797153e0eac1dc91d106de1e7424b82230b7a4e8c4478b7305d622f43678c7902ea2da2175cb7316c62dac36787470ae24cfa0bdc2570f2e2a7c8e8836f06da0b1c074817b16be2ea45838b710786169c111815902622db41d68b7b03560c845ba85430d920d2c412881f0406209c175835096eb06ac2b58591042a2e8c3f58833268d2db6583813117521ed45d888e18b0e23823efc311169d05ee3cb8a9f046247441b7836d058e1f7c5ad8b0316da086c0ac813116ea0eb45bb81ab064231f441787f10fca330c0e8817b171a028c031912e96eb0db43cb8a9f23a21f7c581813116da1be40ac821b0f620dbc98f926296cf00ec0a54a938cb619ea3efc797153e08c48e8836f0fbe1e5c54f87b123a225a61b789578262161447047df95ea36dc9d1806308f6122c08480d715f5095e3cb8a9f23a20dbc1b682c701d21a143ef83b907561ba4196825717522e545d88b7b0dae1d1c66442578f62095c438cb5b16ee2db45d5931f07860c843a381590df2338c99c42578446095c5cb896916e5095e2d386cf04ae2d9c6778b748fbf1e5c54f91d106de21c45d48b95160e1ed43ef48718f621e5c54f91d106de0db40b980e90dde42d40a78a9304463ed44388afd12d22bd2438c797153e0eb419687b123a20dbc3ce88e10fbe15ac4ac895716ce2dd43c18f67064221c43508ed495272e445818a9316d925a60ac86f912d13ed67da8b970fbe2c227dac22304ae3a4457e4f8d847608fc1b34821a4521c721b6c2c701d2) (ReplayFast.packedGroup 6 0x411c2748ebca23b447486f4a698bb629a2760c5d700b113ae275902d20aa13b4760513786b204a2810d021226e3d12a26c05500f550e602183e8a813199c21452f78f62127497b53b38c461932329c5ff0baa197432953158f6a087ca1c4111822604448364ef59dda103477a4c2f85f230ba353c6430d4d4b2ea049315212a102c84e4fdf84da0a1c7ef4327823e0c9a28dc56d0a350aee70682baa51f0dec9474ce98d164b2a631c66519d11c263848c628b2b1d342ca4d898e1e3622680c62f28dd13363318d0082d305a426643f7879e0fda93ac4a124e94c7e02a9478a33b4c7c8e14fbd9f7a099c7a94a518c52294289bc26b1f6d39be8ce8e6f0892114421b8e589c5b001c007807c857744dc9d98e2d05763912a05c0391f21430e4f789f709662792737ce6f0872112c8614e6f9cc210cc73753d1a6c64f42a02c009002201f29f6c5ff0cf911f6249849108fa30a29c7c60927b930be029938e8af315e42c28c2ea2df19048b74e199c3610cc70c511da23a138c789538da3924e3a74bce9720574e3474f4e9789c213b474b4ebfa0563afc91053eb889e115481444eb89d63b1c2738eb889d713ac2749032a7c330541888bc2a7a33d34824826b1f754f0606a8102a76f18a412e50a98cb21fe444a4d278f6a349a812d0a920493a6e0858d051c723a6a30fc61f0c0a19329d9d137057a38b29d4cda705063d529cec2231bb1393669b841b1c9934ee69d840d1a7d43b620d840f21d94e4e3228643186d47ce02691f2a45f44ec91750a9a65a5134a364f2584fe35f26c3cf251b0e35dc6b082751ad1361e854828104ce361a854d0a91b913c969c9828b04e609fc7925393a7263c7413b8f72a7270a0c1348fcea71f18a412f50a984d63602849d09309da138c8545093a1321394849408f809a08d404791f2a71b138c7d25025a4d636948128d64a4d74e349358f18a71b0a0c1348fbca67736941408d64a057488427284ed205509560038254a04b0a0c1358d7c9b1b369c6b282bd1b1936766ce9029204a366a6ced33b204a102c6ce533ba6763682812c413083240929c2d04b057a3fb2969c21f25a54e0630f85ff0c994dd6a1d853aa6e74dcc6d09049083640a29b9d373082e10746cd53739b4a1064817535d904a330c084863700b140de81b8da51b3a10346cd5037a06e105420d9024a60714f429981650a513c8e7919302982311fc608535b9dde10646ad4f23a6b609dc1418f22a6b73e741348fdea6ab38542078e16a2db1b1c8b6533b881e40d273bd38d058639dc160938c9fdf3d4c7f782bd20ad4ce670681749fd33fa415e8f469fd73d2415e8feaa63f1ed49c545438a86069a98cc53d27da14ea98ad409082e104484653058f6a4c12988c009002e0312987c49718454c1624b867525094bde8e1863f27154b8e31f86aa981f303c60e4215835a15cc10a51958b0a390275fd1951d7d39962078e64a5bb1ed49424d279a4e16da95ac20704260412263c53d098e14ea94ec74703561fca943c83f10751fce3f98762a2f732dc8bd92e6a4db181c01852639b9a039472a52538cc611a42144eb18f4a19941588eb1013208628f7c3bf0df20dd419088a1106220f463ecc7d03fa0e528adc5910f0522de112915a824b47bc09288b708b21154861515b8156456a101c321040620ec9db4e69884a39a2032c3810dee056c0325251a2ce50ea8dcc7ab2371493e33893ca98f331e49735231876a095a416c81b1059482e01980be910715d444151e991720c8a8e7c21b26b146de37c83229f8b08947e2475d916a1d728d5c3b5151a1fb63d787ed07522afa5b2c7b316c9461ea158b66a2db049c26a5169806601e28b2c2250f66127c873512f8f66121497b406187fe018262cc36d184903ae3d9806b093e316410080eaa2471fc40ec50eb8792081c1b548c78d42231a85ac003280935e6a158330959b35e423f849113712a7654e8ac508fa2b3283ac40d124540461b791d0a017049ca1d50098b0e4c426cac3210b0e3652802c6070cf1394e3d2811f1ca53ac604e8eb09f6b4b8c20f4fa9892251f27ccc67122413bc621f8ef09edf3dbc74e4ca5994a24826f4cf990d421a746f44f999bce1a7c6f94f6781ae11ca788c38106d93ac633282b09d3718dc2524aa58c022a92748c2290176040a739c627080138e6103920a8d2f172c34b4e37876e095a5c0c7a10a522e041ec85c2904b081c4124d9582624d526c2c23d04720b8a34bc5cd0d2d35e64ea847d138521e6331842c90c7167c28a446587e61194431885f10f2222c98c92dc8de7024c048821884af1bcc117879704ae346e0d283c897174eac06142578de6095c5c580e9154a08bc3cb83c9048e064467781750d1e1a4c07493051a36338a677c7a505f20bec8754ce3a012516a5d1c7a5174651dc8bc4be582460e6c195405980b210125c5c25717c92dee71b8d7884af2dec12b48b38cca0ab2346c3212665095e12b86f30f2e06948e842578de62e2c0ba88b30f2e1bcc11691d1070a03a41238aa504ae17542eb86270c525154664867b23ae0eb4196932d033a1f0a12bc17511661bcc11680e9048e2a943468ce307aa33bc34b84050bc2196c001800d01a6095c3328175018a3832677c0d708da490a671c17501d2338ca2a8d1a8d1b08b40ba80e919de1a3406b94552486))) (q (q (ReplayFast.packedGroup 6 0x2b7454c824315b60c5c32086511ea50b2e8e082c9848a461214dc1af0462467c56e8adb076e2a6455383090d121ec432082430cea0b2c40986a4835f06bc56d428f8eda1e9a0d7c29b15be0edc54c8ab1014e2a0c1b8831704860d240d7878f069a0a3c55383ad157206ac1c8883710721ffc40782930592018c5b5428f849e0bc43fe828e869b190c561434986420d220d7c29b15be029c54181af03560d261d68ab8835f0a6c56f83b715320c5c558823106e20d2455380d5075a2ae41c8883710560d541a981af049a043a1a4c689049e20b4178429b95b60a6c54c834905de1eb41d4924f15710d260538a83119620cc97383a915710a6e56d831705350bbe053858f15050a6e5588adb0ce6029c54187ad06e2090c165880d1012203c40588231056205441988d311524b9c55c829b0b1e1d8c3c5878d11b61aa4553847b234e029c54187ad0ce61eec2c7936515ae16bc11883c9029e090c159875905de519456a839923825242177c735102d0a6e56e86730eb20dd4367834d0dda333482d8f57039e0b7c723429986122a9a0d7c15702ba0d5c10c40a7876a2a64053831715b5029e1dc8adf14522b7411587bb076a2a641e4836f233e2ac41d58ab906420bbc553874704860e4c14a8299053649fc565881b072a4d1c0ff81fd03ee06a40d78ad70b5e2b5450b8adb0b5a0c8448e87ad0ce61a1c24d946d23c622ac45888a7014e208c415886727aa0d241a885bf0df61bf436a8cd495ab0354690830304321a4c855481b87722b7c5148add04561eec1da8a9907920dbc8cf8ab107562ae419082ef154e0e4c14a927f1596090c41c880f115a2b6c3d686730d0e51b416785c1142e028c23d91c887270ee456f8a2915ba08ac1da8a99233e2ac41d58ab906421d1c12183931072203c33b82ca85df1d1c184824f052e0bbc1c9878f1072206c1784a29876a2a641dc8adf0d9e1c4c376824310332b6c40bc3170ce63d5c81e905a86af16c456a42ef8e8e0a5c17781ff04020e5c9d3835685530aa404c8cbc85df0a5c3a382ef1032205c415883514520d5a416c82d06a5099e13382691b313c967928fb6a2db1e743d28797190e466a88ac3130d121ed43db84a32715133e2a784cea1cf45b4a1d4f93889e11347304f7b9ef649cc7c94f7b8872112c7bd50dda1ba112c22b9114a1bb437422890ca9cfb197c2174d258bc2174c3404c5b8892316a691ccf91b0934561208e8f20e60cec7794d138cea19dc61c4d0d8bb6174c3254cf98bc2174c33c4cf58bbe174433c4ca3a27606dc10c4307847a0c1a639c015000a052a62dc3db117e112c2238e7c83f31ecc3228379049e3f6c87388b903f233d23dec4b90ca1092e11b80870f7900ae62d8cf90056328c1258d0d1a26348c16f843f18e5344e1258d0d18b610f467c424b98b633e41258d751a4a31ca66ac23523e5316e01591df194500ae0158c5b19f2092c68685b319be348c21b84a51a2507162d885b30389316e68a8cd518b5345601585b31a2a16cc01585af298646bc68654c38866344a692c4571a4500ae6398cd518b6530c67c802b27c60d1c692402ba7f200aaa61cc73087e343422b8d751a45335613d8cd4942328441908a12a103044c27286b109813b468408ed909c23b42840c4ed09c642028f4c03f017d31f61ba83210df21d1c8f48827106631f2a60cd0101c24002a5fc3b70a5a1bb299fc587043e4cfa372c20707911b7637286dd0bd14a8610f92a0838b188c20041c1838a0702a52c03329494ca69948760a78f304c61a84a114d54c8699093c6a97b180437454bb8b9e0f9a0e0c1c1003d52e623884730f4252de1098528a63b1d342b452c988e211cc3ce931c8ea7071c96447518ea21d4c2f454b581ae11daa59c09f085d33060028cc0a853197ca1454b18baa19f2a57c1a5295b00dc03e54ab80aa01f2a54c11b02a1529e3c082e102d5485615980c289fb13f490a54a5812e007a1f7c50907dd528e06b94a18462041aa4fd2a30b964ada854c237215152761db92e904ae4bc2a4cc03700a601eaa4bc6db0dc2170a894c7070f4d12f605084bca003017ca4c4fffa252098a7bcc5df0ba21a02747ce8f068e0cf47654d8f9ffe400420a8d8e8a3b525c7bc851ca93706940ce8f60a93318bc20254979aee35ac2068d6ca69b0e849a64e8f9d1e0cfc7ad54958baa17343275493a5e20cb2a48ce89291f0cfc7a1532783564b9c99393c6a8e751cc36b86cf182d52360348a80a917522c4f486d31415522e36b86cf13cd5226180830301ba0982a43c0690f853dfe16a80c28d7f1b0c35f87a689bb13747bf4fa389c23e8aa40c609228551f63128260a8f31eac3a392e728eb1f343b0527b8e8e4b9c3e691f68d731cf493d46b78d721adc3d35471887e391aa24c73328914cf63d7857f0dae1d1c99e85b485eb033c17a47018e061c042f4546f87e24db2a36c687091e1aa2a35c38925713d763dd91d09c9f01bc72747b78f6a3d723c1c7b70f051aae3c786aa9ebb089425185bc9e5b3d7479650218c06451a7ded0211f7a0a0413a8f18a47718ac3d34e738bf60c1434a8e728373051409f923b043206e497053cfa79e007c91d805306093f3e13282791f9d0c1e11d8306a8c70024008807aa8b70cec77352e38f624b8a8f3d1e70ebd51560b181a69deb3bd478144e9a052) (ReplayFast.packedGroup 6 0x2164287c49d270512d60b190aa87a30f44036806f141d0f46518806915290d463878d288143407419d8ec6813734547c34087845e5152014c63f06a1008e025861907a2008c2f68237010e195c44c87f7109e1f1c25a93ee8003115c000844520d2114483580a10136027c66d80291b5a0ff410c818f26ed0ff608081a1238d00a622b800100520a2480a40a18002115c80a80a11f8609c401440a18052111422b800120d20f5c228906b047640541448dad00a601341fe8f5b006e526494080a101f213421fec27d2029028611d913b250101362178111100d00a60008457088a41a4228906b00523f0c838804d0c4a19b40519015058a0ff400680a104be0c0c30f850e87fb115c0009071088a41a4228906b08b241bc66d86fb0ca245741f3c6670aa610ba14ec4672001044625e927f085504362e6864c809b11ac25380570c4a035412f40298002115c1f38ecb00521144835845920de11148348235021a026c23587cd085a45642a685d51fea04448368059010e0f44833804d0f8e20143b2410d88ae000412687d9021a3fd422290690cd602848a9941307520ab2086c08708ae1144000906b088a41a43ec846908b61d8c833804d0c3a0f3c11a83e71d9600a48388cdb08b241bc80a829d100a21343e383fd021a044428b854d04da135c328905d0e721afa3ecc45708a20004835876320ce111483491591fea021c02683cf046a0f9c765802920e2336c22c906f202a0a7440286510f8e04442a6826d24a65024394905c8ec7000422b845120d6111483484670ec50f9e22b800107ce41c23e6c09b08d610aa3b2c29d20290f9e000845708a241ac66d845920de111483483e70aa61bec8ae86508ec7115c2288001094a41aa37dc46909490f9e22c8457000241bc1f3943e8a1f05d485982e287cf115c00084590a0a41ba000c45907ce000428794388003116400083e71daa1fb4769450f87d6143c301908287cf0004222845907ce1bec8a785011da50f9e00091df229e0a0c74543e588ce1012000c00107ce141c8ef83e487cf140400043e588b23d941a390848003000400383e8800352ec3b1844508b200043f687cd07c900063b294bb0ec604ac222845708b2028c03193f70cda1f643e6863307ce4ffc1f4800120f91d96a5d876300c64fdc095844508b219b405187cd0eca41f43ec86330ff91d963b187ed07cb0f9c9fb83e907ca1d9483f47fd87ce4ffc71083e88f9b4fdc3e687d90dfa41dc3f6c60319d91f6693b90828f9b1f3437e82831ec91f361418f5e8ecb0a0c7b14763888a116437d46fd8a9a135237dc3e7261a0fa42e68db51b5e00141f28ca71b651b56383946a8d4b49448ba45c18b9a177437842e7800a00cc01b92ba853b0b9c14e45bf8bfe19e22a5c22f1a3503ce57680f3062e0edc55144238bae173c3274353a5ce06ac8bd883b08f61fc408380a3199503ce0798423143903ce576835301aa0c0c14a8af10a960ea41da8abf151a03cc97387cd0535152e576831715450d4e1a98ae888c71eb4a12442386362bb21c9c58b06950d5e2e7867886a70d4c578835715da1a54568848b0f6a1e7434291ab1546170433988b11152224c43388b5196e4dbc5468ae307562afc9e5856b2556108c23181fb25090d26212874b036632fc1a4888503f62194231435386a616141db8aa3043e0d5c576869515a2122c34286751a4d0d5e1ab8e3715e10d5e9188a8d04ae2bb434a8ad109161fb21a9c3b9151903ce578858f151903b607681fb01e50d463da849d29050d369e3834d093e1274536434d94ba128c60a43498b764c042a5430b84863592053cadb014e2b620d7c78b0729029e1858a99035e285c25180a715060edc1d48adf26962ae2185c1af142e029c54180a9043a126c33a87d915850bd618580cb01dd0bc613982770e3d0bbe2468cb68597029c54183b707522b7c55c86cf03561d1c3d580a7150606bc50b821d05de0a660559328838f126445b41af95b606bc55381c715ba19041888ad9035e2a9c344829915320edc56f82ef014e2a0c24b9314835f071c56e829915320edc56f82ef035e0a5411880d506060ea43678adb0f2e2ae41e4874706de47dc468864115350a660e38add035e0a5411880a705660a6406a8d210606053c56d879704ae0f241c682cb048619041ac8e891ea63d0c8b682cf867e3d5a14cc1af154e0a5c55c83ad15be0a6433b83ad15be0bbc0e38add0d9e1eac0538a830eca234c40782430519071e0d782950462071c56f83b71532090c56d8317059e0354690919f11be2ac41d682cb001e0d241958f42859f071c56f83b7153206bc1d68aa7052e2ae20e3c231014e2a0c17781c715320ea48cf8ab9156206ac3a38321072a20cc4658adb05371eb492741c7838e2b6a146c0af0cee0b3a0e3c243035e0a541188673062e3d741b783871562071c469880f059e028c1468aa701aa34848c2805311bd0a36127828c838f2ac41b783170ce61eb412180a715060bbc0d7829504624f2c3b1936515721e2c3a08ad70b5e071c1d3831f15aa2a9c12783531052202c948428d8d120c5c33988d11196234c3ff8815101e22b414682f5059e17040318acb014611ec8de41af85362b7c17781af0462029c541919f15ba1bb4367947915720ea454c824310322b7a14dc1af076e0a6c11882cb233e)) (q (ReplayFast.packedGroup 6 0x149452894c119ae08c410c83c7073e0794147450f80fe107c7f84391863e01fc37d8ff10722107e118919e87231bec2fd9001063e01fc7f8816f016a49fca60839119ae08c48bc43918df617ec800831f00fe0154435807d007200d49bb8ff102de149405a927f14a2335c031839106d20dbc20f8aed181230fc92e847b176e31141db8822883f0fc492e847b053a143c3d9841f04fa1914563896511c6341c447888d026222f445a8b2d259e0ee4612441f994a230c449883f12ca107c563450f983a19146529349083d0e4637d9001063e01fc02a886b0a7a17ec28f807d007200d471680b524fe0a547f8816f2982335c03183f106b208c41e4884f24ba08643d4847b075e14542b581e50722143c6028b4324f63102287ca9b0b6a19149764391981230fc622917b16910d367718f73068e0ebc856431f816a1bec800927f052a17ec7f8816f0a4a530411d8cd700aa0fc41ea9201034a068428f8ea904320d8c0d48123013a007c9dc8039063e14b429780630a96213c3d4834d0a1e15fc1c88c3f26fa307462086cd297e191488e4391844a1d941c8883b112621fc9d78c248ecb08946048bfd093e22aa2bfca6f14ea295c53b83910e8e1b342bf94748a1f0c7c18b831b0a1e28ec52f8a7114e652fc32186cd2239143e2878a3114c6294c53283b50d9a15fca3c8a248a1f1274287885710b620cc4488391236a15fc52d434d869a0c6c5358a5514ba143c9438390869b0d3461a8a6d186e305411288aa8df702d402a8c0718aa0c1406a88d300fd155e1888a44816b015405a807b006e01fc68088d3016a1ef403f43a38d7e1352173d46507461d5a147c1c90aae1e9a05acd0100aa1d9405a807d10d600e401b8231051e035c083846710f50a3e14783b700aa02d403e84050b96175433c83a905cd0fb61c691d0851f0fb44368055016a01f401b937710d61d94680806307e21f6444c828f102608c437d934306221a7c3da822316be22ac5a946fb87e22e145d68aa10df61ecc1118b9b1156149c23d8485195e18dc5c7428f87da095c14745258c561c3ca00428f851e18ac2929400851f335c0b587b9051d226616082b7058a2264409486d90da236c18488c891b72d6c1888ba690db34041f680b510da015403e8037007221ac3b2806307e2201c18889c5187e3074614864508fa236a4e2c7d904622712436c055016a01f401b803910d61d941f68d0104621f64403886d138b035c0838467087e1ff2436cbc517ae19141db84050bae172c5ec8bd70dd61b3c7d782651fcd02d66808a83016a21b450383b717b20ea45de8c7d138a2ed2503cb5b11930c5c5ea486d9a0221b43b288c890db02d454183b710da2f1c5ee837f1f5121b61db80b510da2f2c1d4849717724d2c1da8b0a90db0edc50b8a830f66035c03a822d0eca340402a806307e20f5424e850f11a6216c11c92a31122172c2da940102ca21b426892ff168102d618483111506340405a8ba7076e0ea46208c0518fa2fbc4e2c163070a0dac3ca91d0816b1d9468080b51193470446940b586222a0c50b80d70eca0fb41db89c5075202d446449c58ba617946918a07138a1bac07e84910d9e191488b40b5876e1ecc116806307e202d41da810708f62a6c32288ab083e087c42d8b4b112251fa54dcc2517fa2a669a58b2c91930edc1888a83142e035c03a822d1a02335c02a83d51946007c89d8219024623246128bfd18fa2fa454ac3852455232650b80d715060c443b28d010c8a232407e849119620b4c9e848c98f6608b46808cd700aa018c1f88107119211eca0088ab06a2087c58c81f98df207e2541c3ed1506308c5ed8c3f06122eb41db83a9188a3024248934b076a2d22541c3ed062e0c445af8bc9076e2f7c24983a917822f5c9a583b5162128a60d58585015e4a82464c5d50b9601d411692a3076e086433c88c905c528761d482b0942f015420287651a02172c95188d2923b087c2b9923291b74bac67448d3834a17aa45bc7cd1cdd22ae3228fb4910b14b4a0047c78ade16142be8b368ecb19441f6cf5d0e7a01541f68037097201f21f6cd010bd622141f687fc8bd71d942f587c691334d3c78b82711e790fb61f6805508ce10142ea81a526ee10b2442cd0107da03f43ec8885087e201a442c055034a4dfa43dc8070ffa10fc3ecc87b04ca1f6243dce2904fa382a1f6c05507da035c25c8231172115662ac851487db01549008d011bb63554202852f0a3e14ac2e585d700fa0fb401b87bb0a5e38b4295823123a2467c39a832f26c6201c4908271082e3a9c9f0409b9d1e026a32ec65b0cba1e9a433c15906f64e22432c5cb283d213e3dc949c86ef0ddc724484d8f2a0f2241cd1f10bd21984181436386c63c32416c7af0b0e31e2414c5cd2831208e9a683c70f4d206e387838c90330b448e04817a1ba39fc86e88171ce9203e224880e902f43742248e5e9027204c138827d1e4d204e7d682651fc9203e21b90c0901b03a4549480b8a224bea155c6610555202616b934e900f201c78f82711f05201e13e82651fb11ff63fe827d04ca3f723fecf9704e23c823ecc2711c391f3606b80d108591f1e3b28f1d04e23dca3b2c27d1f9d1d8e1388fcc85574b0c155809906091ce60ad887b277d1bee1c1815b22fe4efa30fc0d506090b6633082d90b3917b624e91c3111e) (q (ReplayFast.packedGroup 6 0x15ac4979323128502d603287b90772242c49a822f016903962f1801d0772242c49a92e91fad01960bb817300ca0574909820304660e1c07242338ba2002c1248173003a0ee40a5806906fa353c6b483470efe3732101c3b9128d05760328177044215ac1ea83d901ca50ec1dc893f0702056c03481830fc2223c2dc894281cb0ee449a406582ee1d942f185d1001603948a0815d0e261bac10183810e261744005914102e6484c032894f071a01a41218d6880cb01a436785d1001645041ea83d718be378c6ef8d7b0466090c1e5895511c2117c22e806484070e0411081730eca0f541eb83d913ba25b44d280cd287627cc909815b00d2090c18a81830e7235bc3f1845d253d0576072817302ee484c03485d1001645041be815d062a0c2a0aec5d1001645042f1801d125e253c4b583871ad207c41d58d4f06620cec6d540e5875203941da893681cb178c00e83a9066203942a5815d03b30ed44a3415d81ca0f541ec943b02ba0ed44a4415d870215ac3a387ab0d9e47dc46888bd076a4e1c49f40e5876a24d205ec83f02ee15ac3b285e3003a002c1ea83d90396087447880bd075203940b9815d0662052c0ec8203132e264c2d680cd02620efc0d5874703aa1fac3f887c911aa055c0ad91f71336268c38285288407178c00e833102e617442a592130dd601a42e8800b0492072c0b9801d0296178c19887c283b305cc2f185d1001626942a5921304921baca43415d81ca05dc0ac821d0ad604c41b992bf01560762072c0bd075205dc3b280e5019a27744d4891b0972080c63e89da81cb02f41d481770ad6057410189152426245c0d5892d0e8e08740e585e3003a17440058331029609242a5892b0dd61eac36787c3265203940508f56840708742b585e3003a12e4198820305de268c4d289930f561b3c3a3829885df08bc1c28163109a0da2101c01d07ae0f640d481ad035626bc4c98569070a058c8b8415d8eca080c1d483d707b20f040ae81a9035a06ac4d789b71352245c2b484b90e8226d43d586f923ee232c44d86871365080e2d385ad13a905761a783a90eca004c2ec864f112e23140ae84b904060bbc13088fa85df12e463e8a0105de276a101c9b7136a0dd48db415d8782087449689170406178c2e885df0bb20f541ec815702ba1714294870518fa24aa327c3c1069e0ea410e85e3002617442ef85d907aa0f6441e87f502ae057413088fb0c9e245c2e292e70a520a543d083008c9f004c1a785d904c212e42e8800b0492004c2ec864e91f7004c2e885d9001624b425c82490c9f01ec231c64f204902f60bb80bd0156118c18d896688c71d944aa80cd12da08744b3848f0d0e118a47bc9250ea6245a3bac3d707b2269c3a989c0817b05dc0e58019001602f491c877491e320fc1db87650396006400580bd07a60f5c3c084ab1cdd23b64cf943b13d905de480890514aa23ac10f876511ee15ac3da848b0b7622348d488fb120e296c4768a6311e20f641eb875311fa06b40bb4a638ad6498252dc3a9097223c447481ab26cd23ee3da856b14aa23ac10f876511ee122c2dd88930d0e16b41ea83d914b623c41df8a6311da29ac44e86f90dee23be477943b11f529ae3a383b71211298e52d88f10f6a15ac52a88eb043e1d9447b848b28ce16ea52dca5511d61d9447b848b075223b41ec83d70ea623f40d687b50ad6087c2dd888d235205de2b580af02ed29562b585d1001609243b288f707ae241434387b5091629541d9859511e20d2447e4a558ba200642ef83b5075623b433d82af03e60aea522c4b911d1226648288f30c7e23dc243801307a6002c1ea84ad21ca1fec1f980790a5a23ea41fc899107d285e50b8a010f6a281250bc7b10f6627fa503d2390bc617442ef83d30bb20f544b089c9138b090c28e495b98fa245246dc9c1276226e23b5c5d10bbe0f4c1eb83b503da1daa44cc3b507722262464c3d307ae0f64275904320aa413c2a089e09133174400c85df00160304340869e90db10f4877483f8032002c05f883e90b7264c48b89b512b626da42bc935287624fa427c0190bbe1e743a782af060520fe34f85d10bbe33d441cc3b70cf920661eb83d9231d1dd612191988ed719ec092472183da145236bc13b0dae1c823b2c69507aa0f5c07084788df71e6c9814563837a158a36fc5890aea27ea34fc3d307ae0492330c0e122a117eea4591208aff0ebc8b3812322c5152e1c3870706d2081c8cf45258356087c3d98617111e222c44688bd106646a48c481d5066e143e19f938687233fc460341bb844e06ea1b1d4c1060502d61c283c880ab015432880b5097201fa05ac0550ca202d46ed8c07083e49f2147c69f22f5015605a8055051d0d367c3909906823bca02ac055006e513406a834d2002206493f434d980e3154182431f8eea1dac3d3428f8df6400418f80b524fe18bca60823b07aa143c29e828f06c619841a686df20090d8e03f805510d601f401c80b506c6119c92e43638a7a140c092434d8c0e20e2147c6fb063e01fc02a886b0722143c29e85fb0a3e01f401c80351c5a3fc452894c1016a1454147925d0bf645d4800927f19ae0a740808363066218e42e787791f360d34079837d1c550d36320837f06990a3e02a831f00fa00e401a86fb200201fc287853d0bf6147c28a8e2d26ee02d493f8ff102de) (ReplayFast.packedGroup 6 0x19415688f10bc61bac2ec836f075620f41a78f79057625844a6895d12a21eac36785a918fa06cc4a788e1246e1bdc9c388b910664f541cb82e905da3f021a7c3d307b207cc3904233869e069463885d100ca004c2ec823304c6002c8a081e4846708cc2f185d10dd60f641eb801d069e0bbc198875307a6066c431434f846601942f185d10dd631c41a785d10016450491b8d86869f31c42e8800b2282178c00e83d506de0e140ce832f140e3d844e1836d127108ce23180650bc61744375800b2282007400985d9028e31c4119834f070a098c19785d10016450493587c2869f019400985d9010e098c6c342338bc61744375814718e2177c1e983d90a2a1a040d287d302e60d3c11947d38ba2002c8a080650026176413181e488c7177c03285d102e6002c8a080130bb224d43e981470d02118c119834f18e2098c469446380ca1744005914100261764231808704c631c40f2446380ca004c2e885d9070a118a3e9c0650ba2002c8a080130bb214143e98385034a118e13184628fa708bc00c85df00ca0ab42e8800b22820f243c98c71127e021c90e87d2927f48dc46949358bc61744375800b22820f4c1ec8515126a066c6388caa926b0f4c1ec819d0a29248e0a38514922f087c37b83d507ae44bc8b28b6513ba242423d8f6691f7190c24e919691ef0c6c93a48f18b26158a476c3d507b21bdc37c88ec8617241c4ed80cb06150fd61e183f491df0f5c1ec88f691a30f541ec89972876273a465c3d507b223ba165c6f9059523264d0863f132923161ea83d912e250ec4bf485787aa0f6437b86f910ad225e4f5943b13391d763ae888c82fb0dc40be486188e2246a42dc3d507ae11ec2458f6713711f4e2f1801d0fa60ef2427c3d507ae1294257883f81ae11e241ec7470e8a26ba40fc3c300ca26123fac9f50ea626c23f9c5e30ba200642ef85d90fe6257c15682ba8fe700642ef87e9943a0b8a3f1c6870d1227543b289848f4b01944bf476b8932074a39cc06512e116b64da875313f1084610887a68b1b1c1c1b34461861e0fd6032897687e71a2434389db06171d944c642cb934a50ec4f941e58bd63ef20bbc56f10c10576a5b8478816b0f5c1ec931c80cb019405a815d001607940bb823100261764165919f04c2348416a87388597002c00e81e50296178c0bb83a906621d942e883d307aa0f6437582cb13b6251c50589b512560efc0d5821b02620fcc4d1832126b20dcc0ac8ecd0ad6145418543f38eca276c2f185d10dd6002c1ea83d9287627c4124892307e62722185c5ad0bc6174437583d729163bfc23087e88597178c2e886eb001600740f2814b02ee0f4c1ec830b29160b2c49e890b244204dc1c082491d3e09ec85b89448597522c2f185d10dd60ea41ea83d9059626dc4d589170f5604ec1c0821b283a216ca1d89ac8597178c00e83a906620b2c1fa895b12590fd60d5821b02623b641908999134a1d1c3d586d6859706ac1df85e3003a0ea4198876505ca174400583d507ae0f64a1d824912460b2c1c0821b02623bfc64883f513ba27cc230881e87eb04c410d838103561d1c3d586d7283a277a165c3d301360f5449182b30bc617442ef83cb0bb20f5c1ec892d12360b2c2e2858d02763b4481583f528f23c2477f86b50bfa42a2185c1e502ee0ea4185890b125a245c3a386cf267e249a185c5e30ba21bac00581e500260c2c39cc07d2309193e49b894918fa24d2185c381001600740f2814b07a60f6428a856b02ee0ea43b280a305aa4a943d0830b127625144a4848128f6250a185c38107aa0f6410d81312296055c0fe815b0a5226b44f989ef0e8e1eac33887f283cb178c00e817707520cc406a80130bb20bbc1308d21060a1e5c8e882d5034a46120bbc1e5254a035418283bd00261764130817705330e64177417781aa0794182800b250205da0f2c2310026002c3cb91d103ca33bc54b9185031a01f20f2ca9701aa0bfc3cb91d106de1744549800b228217648c282bb00c6483449788e112ce25b41a7841f0f5a0c2c8b7896a82bb02d403280d5003a174400c85df07a6002c1eb83d9076e450442783ad055e4a940ae81e5103216442b4877f02a64e4415d93391d7e25620f2c3ad0032177c1db82af254a1e9406a92d50f724744118801d0bb20724a08821882ef2a5c8c2415d8bbe0edc2e8867c816b02d403240bd84863d5205ac0d500320ed49d5921f076a02d42b183b90bc6174400c85df07a60f6420f86eb07560abc952876b04ae1454a4588c8816b0ed405a80d50032177c9d580bd26564a9205ec2290f421e5c3d2879d23a20d7c0f2923e816b035400c85d9076a4eac90681f32309019641f80bd00ca05741da85d100161d9400c85df095619f406080b482bb05dc4a287651276123c2f1834f003a0cbc00985d904c20c6c1b8815d095a407a0aec945063617440058249053212e44a38c7102ba1904812877f0332248214cc5d10016092400e85d91216484c0a58069204a466c3e1415d929225142f185d1128e31c437586410d9e4162032c0bd00ca20fa05ac3d307ae39ba032c17700ca02d414c815c88bf0d84130430b929e0e1448742998ba2177c1da867b0467174400591410bc6007400c85df03e60eac15783310576253c177890e82bb178c00e890b126a0574101c3a906620bba0aec9451292)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xeb44a389b5043e06b42b9874b052e462c2db407981de01e406785e3003a4ba417740ef81de06cc03c852d137e080c4cd81f90f49080e24e89ee82af19141bc916480f30f541ec853b287606cc067846507ae31c40ab94b900f2080c3d9846505d225942da82f18ade2492174c7b30b4e11941e983d507ae0f64447888b0fc20bc43fd806305ea249448a82e91252246c1e0863f0d0e442c878854511350bd623283d710ce26744d082f5132d0bc644788bd0f6624644ca86f9238a0bc487f40798f66169c00983d300160f5403c912d0bce22643fd888b044a24644e389c107ea26544dc885f02b21be434380cd0f92151c44d415787aa0f6429d943b03661ecc067801d07a6002c23d815707da12b42a085c50bce223c45e85250d9214541dc814a82bb0f541eb83d90f361e740ae45e792ca3f1447445c58f724a322a0c5e70ba20f541eb820704122e0423c43ed87aa0f6429d943b019e1ee41f645258e361c7437c88c8872f088c977415787aa14ec0d987b3019e179c2e88597094a12bc4278b8102ae0e5c71c8485876e2a5a1cbc4a50eca11ec2e885df00c6505441c87970bc6174400c85df0bb2002c1db91d1116645041b782bb25b6243217ac49712ca222c42f93b1084a4aa428190f104021c5487a41d98be2019c30c9268836703bc06783d507b223b44f6943b0a5a267c493837b142e27fc3f181b3128607643f288c30e3e18fc4e141d98a5a249c10d83d507b250ec4cf815926d506ce4cf846513ea16a440f88ed076626c43a58321114220c494740ef819e03bc2f185d10bbe17640d983b712bd06ce15980ef138606cc00985d107a6002c1ea914118e201ec4e240ef85ea124417a81b303b203bc281850507a60f5463884af0ff62d4477a81a5068a4b2a077c1b3019e17442ef839701de19f21cbc3d307ae049400c800b076e030217ac1b3019e0b2c4798fc511221a0c11284651382006400583d7076e254c06080ad05ea25dc3b284a71cd226e2165c49911e5080e101885b138d080e242849d13b106ce0d989c3059606cc06784650bc600742e880190bbe176400580650f720edc638914112be0ab41d6894313ea261419889b1035a1d2c14b8397106e22f480885250a16141410145258c8a32920d9c0cf08ca01941db83ad077215043d986f70b5614944a0892f126e24cc0d9874b052e0e5c41a889f0d0a1a2c2d6893a8a4b1ecc2e2852514522572292c5730a4917164d7939912a116b61ea83d7107d16463d986168a830efc1e1897488cb164440c44638f724742176c6890d0e244c3b2891a85970ee406741d98a2e14ea077c3b7019f033c50581d9125a14ec1c083d507b250ec4d289cb140603bc9d1423387aa0f6437b82ca842b3a1c757833d1d65080e1eb83d9040608cc176854104290bb6806833d1ff108ce803833d1fed08567fd833d201d080e1eb83d91e723cd428285411e75076606785e30ba21bac505837f0a5a27cc37b83d307b2280c4e587b301de191448b871f1292118c46140ef893a2822067c23303b214b406780ef13e21bfc10189a281df14b437b86f90406266a067c23305da076429682150f5e178c2e886eb019e1b3c2d688c3112603bc23d830b08ca1edc24f89c688cb0f4c1ea88f318e22d42185c47b07aa0f5c7b38acc81df1ebc1e983d90b6a32dc2b58515028e080c1d4864e819f0bb40ec852d042a1ebc4f889c90e4203bc34580cf08c903be17681d90a5a08544e487210bc6174437585c5112222b434188e70f521ebc2d383cb13b61aa4483830b044a281440a83c30d120c4c8e693c326c2226c9ea80ef1a86195c31e86350e861fe2354c3d507ae3d9c4278a050ce21a1418886a88e430f541eb847b093e1c822e2c7af07aa0f5c2e24721890a1c8448347a984660bb40ec852d042a1ebc2f185d10dd60f541eb888b117216b44e485c5a75e241c2e2847b090a1c867b389da8b8b1ebc1e983d90b6a32dc2b58923128d16b636783230e2e0dd446482038bc600741014215878628044f688ed0f5616ac2d6821511720dfc19145ad8fc627fa10ac3d707b2226c9ea87450fe907661768233042a0764495892705d20c8c461889311721eac1e183d507ae169c1b6890b11e224943a28571113616d4342868b08f621820ecc233042a178c2e886eb0b5a07642e28223076a1eac00e83d300160f640a588570a2a0c8c2b58a868b8b16b44a183b5046516b62f185d10dd608cc10a885305da0b9491b8a01001600740e5814b0262174412486cf0fbe3b1a10ac3d707b2171449583b51402251c3d782230b0e04c492f888d2352085443b85ac8b8b1b3c1c08927076a242c99f87470e8a23ba176c34f05da08cc032898500ca244c78883b512650bb611985e30ba21bac1e983d507b214b4176834f0f561b3c032897f130a25dc638938706da2d44461893308f6118e4498147153e16d2176c2ed069f01944c642ed8bc600741ba8065040625c2174c5e30ba2177c2ec83d507b21bdc37c85c528762452119c2330bc617442ef85d905d20bb44878961125e3c444af42ed8ba2002c17491410032177c03282ad0ba2002c34080c505750ba617485d1045623c411985e30dd60d3c00c85df00ca0ab42e8800b2282178c2ec83c90f5219ec15d87f3121e25844ae82230ae20e0461842e98ba2002c8a080190bbe) (ReplayFast.packedGroup 6 0x3bc23d85b5111600642a2889b0d0a213a00cc08f014a0f641eb802313661d4c03c89f70aea033c00c83d3217e0ecc2cc40ef87a60f541eb83d92972276423f8425019e42ea05ac0a513fe285c04783d907ae008c4d9875313ee15d405786d3016a11ec2da888f10e613bc067c3dd138d02d6057808f014a008c4d983d907ae1d4c4fb85750da601e41e980b521a242f486390d50b321dec21b90d2816b02bc04786d300f2178c2e886ef07ae0f6487d84332219006605289ff014a0f641eb802313661d4c4fb8945035a023c2ba80af00f200641e9800b0f66489c2cd888b10be01944c4887113b2033c05f8905016a02ac72e84e30ed502d61e983d707b243dc868843f1cf1029605285d10bbe03bc05a867907a6023c1ec8ebf00f2007400583b902a503be03c85e30ba21bba05ac08f015e1b4c1e983d72086416c21e9032814b02941ec86f500f20f5498140a580460f5c1ec80b501de04543a980a4822b02d403c85d10bbe0f4c1eb83b9090a166c41c812481df0c3403283ad12e902d605787b1011e01e42f185d107ae0f643748cf5016a1d4c36f8599022a280c24b85b5111e22f4077869d29161c5a077c3d307b203ba08ac6cd1f3102d62f185d100f21ba405787b1011e008c1e983d7136226dc2c186cd0ce2441c870912102ba16643a082f4814b0edc4a8408f80f2023c4f48023075a26aa047c079004626ac04783ab1279023e03c80231356178c2e887590dd2023c1ec83d70ea627842bb81cb0b4233d42fd408f8ce22792011c08f00f2029405780b50f56178c2e880230dd2522c4f18583127a0f4c09d81a90366045487041b387a60f5c33681f302ed06a63a383d702ba06a40f98e7083530f5c08a910682bb160c219843d0eba51fa09dc5d10bbe0f4c1eb813a811f02d42f185d100f2008c374838f015e007400980190bbe0f2c1e985d907aa0f5c1ec86cd0b12057419980650562098c04780790046168c05a80af0d9a178c2e886e907a60f5c0f9811502ef340c73890c5088a398a08ac5d10bbe05da047d1012236436c8749085201e3f8c35a811507be0f8430e8659011d05de1da868082bb0f541ec943b00f214ca09dd10121b610f433c9120816b008c1ea83d9027650ec4f980af00f227a405a89fb0a36280a05ac02300f227a4052894903520f541ec813b287627cc2d580b5015e08cc1df815d140627743d98176835315ac2b186de8277008c0528949016a02bc11983bf0276158c501856b0b4e1ecc0ae89dd02ef11fc2da888b11361a2c032899082bb008c052894907ae0f643e2807902ba14ca09dc023134a02944a480af13f604ec3d88a08827701944c8813b0d12282209dc5a923de02d61eb83d90e821d2c3e289fa814b02d43a38023039601e409d85a102ee178c2e886e9015e06a405a80af0f5606ac03c89e3043e40245d2866d014602920d4c7ab07a60f5c1ec86cd2202446c86d8761087e138c89188d4816b008c03c813b02ee0efc057823313f61d2c50187b30b222ea44458685110232fc4ee85ad016905de2c7858b13d104ee011807907aa0f641a740b58032002c0e580bf014a19b40d58023015e01e405a89e3140624042c587ab0d9a4c8205ac1ab0f66087c0e390091211029603c80230396168c34f402380460f646598485014a008c05a820f040a01e41ea83d9020614f498181a51099029601183d9196602bc03c813b128624f4475849910ae0dfc052413b82760064011800b07b232cc05f80b5035202bc03c85e3003a1744377815314ce485c480413b804602d40d480af00f2278c47c87b3038d032e343868911a21d944624023840602bc03c83d507ae0f640bb813b004627944ff89f70a3627bc25794b8804705dc09d8765142e0efc05780230b521d2c06588ed130a1f8c48087910626126c45692e31385032e3a585a90eca285c1df80af07aa0f5c2b784970b6a224c065889d0d0a12bc23840cb8dee1be446287cb1195008e1df80af00f20f4c1ea83d707b227844fa898103a623f42be85a7092e16d40658313222a1a24112825911162244693881511361a0c222845705e61d2407890b1004642f20bbca1700f20f4c22d84ab00ca05dc3438481036627844fa898111fa15f4189822519a2096469380a3110d080e067813b0772019450b81770d0e06cc4fa894114520edc4ae417793fe27dc4c4847f02ed074e1ea83d90dee1be444b41b3836615bc23f834883670efc057807911da220c4f1413b942e0efc0578079139a27544ec89d10b4e146c24b856d0e9623442da86f911262274344806512f1033e03c83d507b216b43d09302815f01e41ea83d707b2279c50085a705d215f40578a05142e0fcc24b91b51116223445a813b136a0a6c067413b80f20f5c1ec8753027616640d9413b876602ba067ca0b0b2a27e43a58203113502be4a380cf13f206b40578a0100f2279c2be8a05142e125c09d81d2819f0de44a38a010bc617442ef85d907ae0f643a989b5142e28a406740af86f2251c2f185d10bbe176405780ce86f301e42d181b2869f1bec17ac3d707b215a4428856085d30f0c1a742038dea4c0a0fccf0709c23bb20d9c0790bc617443748a0500f2279c1e983d9141633d42c4867101df446486c84e12241033e1db896080f301e4067846513f228044e4872100ca26341db83b912d6)) (q (ReplayFast.packedGroup 6 0x262c09c832118fa0dd48328ff31eb2263c8eb83b720c60af44a541d58642075209cc98b025e07e44b9823f047208ec1b7832118fa263c1db894b04861e1478d82711e8504be09789310272263c367898b03f606bc1da894a83f704e44c786cf131604bc49881f912e608fc11c85d30bc208ec2c6896f076a0c844a589870cf619cc83183431ed1075611f823906e2090c7ac41af848607e44b9823f002208e411d8009070e0e2c4b783211e363d0c137807d1acd04e609783b9126104be097891103f6263c0e586c9047e006c11c823d001204c40a5821502720edc4a58e89056e4c446fc4139847a08fc3648239042a0cf41db894b056a3ad2097c1fb131e1ee411783c9025e07ec4c781f912e60e144b783210272090c0a9c3b7129504e611f823904763a2c78d8f43033209bc6b3412f82a6262c0fd898f0da21b2c0fc897311ca08fc11c823b047a04ac097834702720cfc1a28f2d1e363d641db83851296094c4b74153847e08e40a98347067e04c41a28f59071624420a9c1cb03f225cc11f801b047208ec00481d502a606bc1c586d512de0c8474583431d9106be0ea897b03f225cc48881af04360e4a0eac9830b0a260c10f81f912e606ac0ea8531035f1fac41987ef105607e44b981ab0396006c0048911029609641b7838712de056419081af06a907ee0e5801b001207ec10189110296098a165c5871305098e0fc8973047e08e411d8259070e25bc19081311d163a8c1328eb484b308fc11d858d12de0dcc19081311d91080e25c81fb8d9e262a0fcc3ab075a0ea44a58239047a4c4469282ba83670e2c37641a9864a0e9a09dc7b31fb504de391872d0f4d03960f780972581032e6108b2b0af6306a05ac5fd0be23d4a057c3471e990296017811323a60f8a032c03900f5008e333842e803b05bc3878f2e803338f481384572081004e2fc83e28017029405a80230016249c3da8013043e242c00c85b50ad6158c17840198016249c009821f03f6007405a801900460194489888b1122205445688cd119e039449640138016008c493801d00ca244c18682ed2609002e00e802300ca004c11187b5001605640ad80cb118a0c34982400b815e02d496d81b3246e018c00c87bb0ba2002c00e82b322824744067c73d2049004e2e8800b003a0acc8a0801307a617641ea89c300fa19344e240b584c6008c185849b11e500760118137092604dc10180af003200741e983d507b204ec0678259191606a40fc80b5034a4b2c398909284b3080c09b813b019e096400c41a9840604dc09d80cf035202bc00c801d07a60f5448f8c8b034a4b2c3989265279106a609b82030026002c0b981a9026e098e2498022835304ec03e80ce827702bc00c83d307aa018c3fd873d0276103c8484137826e06a4165826283f302bc00c83d307b23c0476f873503f10b2e2f1801d07b20f5c3a983310a7e15ac01180af003226fc3ba89c3059646d4447882b0d1a26547eb8535123223c40ad82e92739098e4e181a90ad604dc01180af0032098c2988953137e0b2c48c815b0446376409883b51271098e09b8203004626fc4e089bd0a6a12cc13182cb90b60b2a131c0af0032004c2e885d900160f64850873d034a0e2412482611e4506a609b8263035104de1018023015e00641ea83d707b250ec295852f297226544de89b9138624640ac87b5091604da131c203015e00642b1881904c614c449c89cb1386214c48c426387b20f5c40c856307aa4b243a980230bc600742e8800b02a61bc413182f30916273449d8cc713b90bce2f185d10de2002c00e815313c6280c663894284c7178c2e886f1001600740a9833104922b820d4c20304c606a401183d9137e27044de88f30966126c2ba91088353008c05780190a62270c4df89190f6a0b2c0ad81a925b50ba6098893884c70f5410183d71ece0f5c46d89c284b314c405a4137826e0e5a101c203095a1d9491b800b002601ec2e882490bb2093e326902484671054846420380ca48dc10141d3813641d449040238046074c00985d904c22414101c0190f76006400985d1001612e48e8807d0405074e07181d30026008c00c83d300160f5403d8233132a093c12c873d206d09660578d98849f0c3c39c42338016004c071807b03a6008c057823308c23664005801301c601ec2ec82610032178c00e85d10e6a01944bb824f065e09246c58d61067a35fa119c00b0026038c03d80230bb2098412c8233003109660e9800b0026038c03d85d9015e17441e983d51b7a36fc206864d1b91033e057801907a60f543fd873d1b7a033c6df41d3814a074a119c5d10016080e39e82492049074e4e3806f1251008e00c8387004506a60d981a9123106ce037806911e506a603688e882bb0b549a6413b815e0f4c1ea908d0832426a08acdbf081a3722077c40f08364272067c40b1b85008e00c87bb00ca48dc3728022816b004c005807c815f00643dd837d06de474452280190972019491b800b06de00643dd91d1002602bc03d837d122601b400c87bb016a0df41b783c91afa081c1278023122902d61be836f003201943dd91d1097223a41878912815f0df448c80a589720062047c2671e4901e620d900280471c1c1b54019811e008c057807907aa0f5c1ec80a513661d4c4fb85a90aea285c4ff80b5218650ec4d083c10df2) (ReplayFast.packedGroup 6 0xac35f45b180561ada2d3c02b1ffd169601592828b2b00ac3294591805644a22c6c02b191d064e01581928b1300ac3cc456f8056321a2b6c02b25e114660159368824300ac09044bf805647ea258c02b247d129e0159208890b00ac46e445d80561ca2214c02b22bd08660159156842f00ac3d3420b805608620eec36f186632ac99d41c58056077490c41ad80560174202413d8a124fda096c053256502c62eb85cf0c99019e0d6891c808f175c377404595421a445b7402ba88e00ac68c80448057512c01582170416011c8e0810900cd011ea258217041600ac16d8107008e085c105810700cf1624144858c808f4abca23402d85a20e6466e82468057511c214802b0b5a16d4a23813d005a04b46548c7b01621c4c39e80450ade011ca258c9e808f011c08984e5188e1644208845d1932019c4218847108a21a445287c1090a12fc36c86470a32071222ec429005616cc2808acf181a117464e41c58f5a1d1421485a50d321a6c93840b18b6a04f40968c7b1952139401683f10162511c214802b0b621e8c981853b0a0205cc0d285a71932313c2fc804b081e0f8c42587d100e2038c253412da88e04b41a3879f0ada16542e2412da88e04b42b685c50b6a12c2096c5b5008a09f466c402d8b6216cc09685d1247a071466b802d04d21712096cc9b025a071466b804504ee313a2e8c5b5190a0d1c68445c58b6a31841a38c4c896309ec66c40b1885200ac25880b11ab204f22e1c2d3048916d6214802b0efe2b922d7c003265d16b60f8942c8b57000c12f45a98a0a322a2d3c5a7005e009c62645a79906009462945898b6612b42c445a1806a052a2ccc00304c1165613d8c7e8adb06942ca413d8b5e16c409e92a70ada32222cac5b10e7a14ea2c8c6b10d663284a2c8c968b1b085c10585b3021244b462b4589a25a334a253c5b3225a129c64f4579806615de060800d00f515b668f8347194104f609e8c9318f60cf4640413d827a339419d8ca88ab317742e7867c885310a42d98577086a10eca1e8559085215dc2d984a5088610d466f8c6e8ab310a4a25856c885316bc2d98d750ab210a22bbc5b30aee33cc2238cfa8aef16cc252856d1a16337c2278c6c8ae7182433e456f8bde17cc654456d8ada11342208d0a8adb344421a8d168ab317342d785b3235e10ac8b9855919fa1164634455988a6115463b45538aa615621fccf6f068e0fe22b4c0332625158e16a81e90101158608d8c8c8a8f044c27184be8a8b13cc93b454188b240c2292c4070ff507e61a38ec88013002411c823b1a1a07e2127d017209a004619e8f4c8013004400484b900ee08e42e9823b0bb6093a28dc21b1b2900a61ba802889ff35949a98d9689df3b1c75a833d1d11017602e8c5089c302ac3eb43c3878607d21fac3f503e9134606f801e899f4bf408141d58e8e0752259c0b3016e0e5a23acd0108ea4002247c60109fe1aec39986ee890b044c260432386460722240c7a10f2e1cfa23fc6250c9911c630793df075d1196313923a8017002c36e446180165292212c00b0ea1070600581c08817002c9e743f580164bfa1f9c00b0e0106e600581b887db002c96643e18016525a1efc00b245d0f7600585c287b3002c26843d780164ee20dbc00b036d0a8e00582a287ab002c9dd43d380164b820a0c00b02810f2e00591f08787002c98b43c180164b1a1d9c00b23e90e5e005913a8727002c33f401f8016007a1c7c00b0bd10e261c482b51c650e2679b82b71c350d561aa913286f30be4171933886cf0b041618e6086ab0b041618e82859f0b3c7a1434f847208ec81281e5034a08e411d940520490d2622284571fa50cce6168d7686530dec6db42f18f660bc20abc6f902ad0c9623d8c5a84cf099413343238e9a456a189c06318910ba667782e884c7179413141a9837e06a2186c6c3099d021e1c280868617141c9ff415d812a0572183c37516d10bd61b9922285e7088c6a642f186f62172176c47d181d0ba63328ba285970acc67142bd85aa3cfa131c70b065109662c5857884a74cb4935423d843646e210ad27f2149080e0478f191e8a09cc6b241fba70a3d320fcd463204907560d586d682a708fc11d8a94825f04bc11d823d1a42054a0d7c239047640920a9c1af025e054c25541af825e054ca4281d503f206bc481848d13ad07e62e985db047208ec32693d083ab04bca428239047608f400489fd11fe0c6c0d791a327a2493425c8d0c835f04bc0a981d5035e23fa0eac12f02a6128c24789d2835f122c47a415381c21a5418341398ba6176c326412f82a6252c09783b7131d04be0a9894b025e0ed4498412f8272244410d812f12de07e44b982cb26b1054e097896f03f225cc0ea81af025e25bc09c81f912e60e340ea412f825e07e44b985e5047e08e42e9823b047a0d444be81fb06de0e1c4c586f702a6263c37587470f560c8c45d88b50ebe080c4a582431e820ae47ab420383f60e1c4c58153131e1eac09781f912e61d1c1b7823f04760d444be86f70272244419188bb116a1d7c336815b076a361449880a3241d054e0a98139122208fc11d835112fa07ec1b7815b03f225cc00d8239047a002412183b91262052c0988e871d120adc8bb41fb847e08ec1b383650f2a1b9209cc23f047604e454a896e827312e409781f912e6179411f8239047a))) (q (q (ReplayFast.packedGroup 6 0xd401b870106320eac1dc82af058e20a4367835486330c5415981310c750c5618a8317143503ce04082b301e60eac03f937701aa0abc9d585d5241904d600686d081e70acc04091c1055604d403f823101e61214162c7d9058a204a079c0810566470403f8e2d0b4208c406a9377026a0aac02a8257071a1ddc182840b16ea0ef4906803901e60e6415ec5cb0bae1bac0e9413581020acc04a9432821f3ddc7ac833f1d190206172812f0566043c25c822f04ae020414c8385010e058c0a483c903721d42040c081230a0aac15982cb0f4a3f840e69155048e3fc400185cb180e1012040c2b3021e12e411782e5025e025409a9279010a0b2c18c8081057a0e5c7c283ab077217542ee8829034e082c196949b01c2016218cc13505560acc08784b904ae0b2c04a808524f20574001803f0e263fc460383050e7e0f1c32e413582ba0254159810f0972095c06a869f060a04d43dc8790826b0acc08784b904ae035418282c9012a1a7c0ae822f077a0e7c2c483c71955043e159810f0c720c648c282ab06ee0b2c09a879e8c731eec2a58627233e18e41cc822b0ed20ef209ac7990eca0b1c159863b062a0c5c50d9259048e1b3c098860f0269043e18c918505560acc36e82cb0f4e3f840e68ff10f52301c087822b048e172c0d641cd839a1dec69d841b1cc91ea63cc87bb1fe2301c1de83a122aa000c39f47a7a30a0aac3d2c2cb0ace3fc460387228f4700ac20146dd85660ddc165879f1fc20e3436e8315062e503a3cfc645199d1d961d587648f330eb43b2d155048e00149164319a4f2409418c82b302ba18e412b927905ee158c65546398f76467c1c38b770b21158e1e28638863305743b2856304120bec18c87bb0dca0f2218cc777242a0b1c159837724f20eac2ce86cf0bba20a419683188eef1ee41c683c88ac7158c1598765012a2e2a3b2c2b30ac60b24812456385560acc17b8ff10eee49e42b1803f0e260b2a2b1c0810ac61d923bbc2f702ba0acc11887650eee1eec3c8d2fd0f091dde15982c9071a32aa3b2c3ab03c2167410585d521551d4e5cb82c505861d9237fc5a30b3e13c43a94567999e159c8b0469f85ca04bc0f080b70d3d159e0e6841510060b0c70b41cd85660b0416281cd1fc2333c687916089af455412380030db10aae15986f70d521ddc3b687810efa0eb41dc91f92586159c002800d002a15647c492e901d2182410b82ab0f0a152c177870f0296135c37f46fb84aa2d9a179c58505e50c661598319071a1bec7bb906522fa516a3c2c4a704c11d963b28e148ef7395c72f84151a711de66958f308eeb385c15b8f328eb734cc15a86f90eb634ba368c0030da11dae6108c2715921a445f647659c2e103470e476198fa307a15cc079057207323aecdef25491d463dc83bc8b1b053c117858c8dbb1b741628e1e8e9713d40d847498242480a3a2c779042d1d0e7788efc8e833804703843d1c051cfe23284048e731ce47778d5b081e3bda39cc739083610346a947399aa21054774472d8e1a1c2c1c742a785ca04bc153839f0e530e5c1054723895a44b473b47218ed2085a38fcb2d02622b1a38dcb7317611c5e333821686cf0d9c6704715a4fe400466447138a3a0b0c0e64701972a37e41628e9c8dff145429b437381361f0c20d892081e71bfc5f5837301e51bfe1ba8381155d0e2693f912d095a0e2237dce5505823dda37ccf3d056e387228cc1210a29079e28c81e703be05c237bc39f013a4b0a37ac39f04151bce46392348dd31db43bb82168dcb1cac39d821687fb02741fe46dfa2ea14ea34fc3970c9d0ff61fe869e839b07346fb8dd5081a377203ccd8f0dbe01e46c846df881a103c6c946dd9c9a394236cc5cb04c1117e316845e8daf06fc10546d1801e102a0f5d13903d635ac20e8f8283d7105c20c8d7683c707ac0f1820a8d9b123474a417182e2082a16cc3ad05b11b2e0cf818d0b691afe11681068d6f471c0d0c18f0342082a35ad4b10c911aa6159816a8d3f063c10542cf8236007a050c0a1059d1a6e1a083451ead1a661a08f4c8913122494a468b872614a232acf5d0ca1171e0e4820a891b0d041a28fa0891312242468b7c891328cc2448b8c81430d1c050453f9fd640e2246c48d170513062e38655098214fc2184687823e082a264c4c908611a161a38ebc83f73e7c0fd456d8ada0cba243c48716651a0633384308abb1574108467f8e9a072233ec1c3037e007a33dc5ff27f510e671d90290872409a1e9c22700e606dc10580d101ea0f4c0fa410587aa041232ec20925a119660b1820a8ca71ecc112806d1155193e11680d50415016e02d80570415191e09386c7288117e62fc924a86c729441b18d008a2314449f8463d84863d4a242c4b9233e1eec9bb934d090918e61b0835f0bbe18d604e820a8c4f1c1c9ca46178c820e0c38e45fd8e8e4cfa066c0cd0d0e23da166c2cd17122e12166c675059917ee7ab9059050636a22f4c42d0856199c2b241c581f603d40e2820a80bb058c177823101aa4a94105809d02460f5a015c02b00b915a6015856888cb00ac23243c380560f0a09bc02b026d179e01594928bc700ac90c45e1805619721d1c02b074506ee01581ba863f00ac18f45df8056208a2ecc02b22b9174601589ba855300ac15445c5805618e20dcc02b037116d601586f28b67) (ReplayFast.packedGroup 6 0x30820e0c1c1003e167c28c45a78b06169a38dcb1f166231f458b4715984e2cbc9a58bfe874704841d145a78f5e49bca3f42c18b4e47b41604713820203e4105470180a6330c02d40a18256028237dce5306551be62c285b6896b12d4116805b0c9e097a37bc08f1e8a35a41378f1c84cf40f4812408f811e099c13d82791b011bd61ce832c8dbb016c12f46d79d1209ac75046d19d7a0d1c82644c989920e3a366c7b30da6208491346bf8e9a085a35ac12109a906fe0df83d68d531964400922a8d27196404f83d68cfb14ec38793188967069c25992b48c7306dc0d04627894e09722d5c3511a0250ea015c4650055169e86491ed1cb90e26019886b0712007a2c4c4151ae115de28b945c8ad301f433e81a089630704a59444f9ef612c470a4435889e10d42238e5882e312fc0b8456783ba4e82293c039295512c67bd8e18891b3af419f9016890b06940f2441391b2366a208c0591f663c62203c4371cd9007600e853a848f091c8aa85cb0b55101620e8d6c87fb10442098d7686ab07cc94c408180b2020218ac6bf26ed0c0630691428103020481842cb80b2363212bcd6508323d1a06ccd651e92103c7a340cb9682032a040c0591fd1017e21c844b086638f202cc2b300b2121402f85ff1492095c06c82cb070e207404042cb81b21214159805900be095c52487bb079208249c0830285571b3424683431e0d06d60da8339068a3b3a0dacf07066e41ea074c3ad25c90366155805e810b1cb4754405f80b21ef402f4079813a3a0202fc05909621cf402c80850566149c2588155090a0c545ba807f22c205e438091490f760f241158e0d01d20b2c06c85d900f218949a6805f0602101a042c05909621cf425882b300b20ff424287bb062a10140428355036a1c9c0ae80e9042d101624284b10a4e1eec1e483150412003404a92f3080a237c2b0854a86ab21041aa4527856612145154305895e4db2180c52b1981036618283010bb203649a642c3a43a515416142af813a0aba242c48500b21cf4258c65100b1121632a805881d303a43c3442981ea0682205c1ed0df51016159805907fa21ac0da43fd8c0a46c21d3c59f02490d9e3d987ab18810c261188e9a858b173421442c38c4a169a12bc5ff0d6908a630291dc836b095c0da81790e3501e61b3840f04520d9c20793550586399a02cc2b300f2016401982c50aed0b2611785a4858b01e416281a500f2016418482c505ea03ec01991d108c61e4c1644389872e1b5a17ac0f501f600cc0db80b30e510b16159805900f2075e019886b01f64e4425f405980b20acc0eb8a2a85531bd415441d7858a075c17a8ccf00f206941438b74858b075c03c805905664ddc17a8e0d055a175495b82c485eb01e415991c083af0bd411682b300f24c1c02a8059031e075c9a786f701a2082a17ac05900f20154159930726ee20240ebc1d71f290b062198e6a83af383403c938f03ad0ad657381311685075e0eb82f5081a1dd415a82c11c6106d60da8ffd056a3dd20dac2c303690d560198f850ad10b2603c82b3238201640628095059217aa193c5b501890c26184812e862f14ac20342f58ef20ad41608e2e83af1be415a82c11c6907365fd876117cd01e602c8a490566075c1dc816b075608ac03c80591c72341431b82a9039a38320ebc05903ae292215bc1ab05e9075e03c8059021611ec15b8f5d23a21ee418b830917aa2f7458781d717b50ade03c82310206034c6828e390c6e016415983c7064e0eb41548f95039a0ada193c3c700f208c408180d31a0a38e431b8059056605ac1de8f95039a159c70683a10e7d073602c8f9500f20acc7f082470b96182c0d681cc856f383415b876d0e7d0c663dd862685934e4406283bd0b6a0c9c1d3407980b2292403c8cdf046200fc02c82b3198a496c9c885cb0b9a319c7ca8cc926ba00ac293805c80f301e41598244805700ac20342c78e6a3d7203cc0591f2a01e468090248573016c12d422985823e3a0fac22903e901e602c851d0e260ad465a8078854f13cc9fb425796f60b0c9af40f38ede1d1202ec0ff01ee082a02cc05900ba0acc079807f0972095c09a830100f65264019838881e74a94690823104ae1a4c8cf920c80b303cc02e927f05660ae416580590566017407987b90eda0b1c92082a685730ee406a92a51a4208c48c28257233e4dc215bc75b05820adc37c8775082a358a079c05d24fe0acc16482cb0d52016615c830105fe095c349820900b2467c0798cc88573017493f82b320020ae2164c05d056603549528d2104621d7416491850f421e5c3ce82570d2620341c594110e2a107c25888df03c216bc38d83170e3d0ae638a8fe105710b1e3dc805d05661db43be862704ae0c04181821704120d841e44081856602043dc876d054f0c0418180570f0903ce12391550b9603a4001826106010206a10880d2911019602b826080bb0b9409782b30556020402a80f3097208bc12b806505320e14177805d23f20f243ca92b905ee19648a8809d0246102c01980370e45019604082b301e612e412b813505560154153807b0596019401980370ea50a9e15980f30972095c117808101aa01d41538305241a17542ce82af07fa041a079c08100aa0aac15980f30c72095c09a82c701aa0c142b1853b22ea0e6435242c785660ddc03b80050066)) (q (ReplayFast.packedGroup 6 0x177a0b8cc13165245ec5fc416f924209f41388f28804705bc03f80231eb904460de81f48047006403f816f0e6a1cac39d801726ee38b4295810101f2107c0b88be506462e6439e8055094a04440118329076a0fa48f092a3057a05dc241833f0fea09c46ae8349210d0c8e37483b9075a0c8a194c4a50e7a008c1da83e910f60af639a84690aa61b92011c17528ca1b94011847882234f5c93f86611012154c088416f898a005c328807f0202006402a853b08c605bc1a984c3006e0af49eb85ea857b38b403f846306a60ea419583b523a21e5c00b8651020203e400c805508f6018c3ae861f052a483415e832886a738b4328801900aa01648e081e5241a172c2eb86eb065e16820b7d17502de50ec363854083eb164c0fa43298ed60734384835317c22ffc5fe8329156d131600b807f02020e3426292a3295e173c25f88010f4d131629d80171c5a4ddc1c6865100fe03e400c80550c3605bca1d87cd0e2613142d483b507d116a602c88010b4324840e985268a8320043894527970e19045c244838e821d0c22284571dd500669bb8018878716840f884828033006471685a1280a16a41e14019803238b48ef93dd0b9e18342938540803b0e8c3894019803a01fc00c8f5c8aab329c2ee86fc8033155400e801700320c541f384a508d21b922aac01d00fe0b1c2aa455d8c5e34822aac01d00fe3d742938e2d23c20074395873b0bc2200c2e78541865e02821d1c55d0745149e03f841f003910e65f280a0803b14f400e93e3003a140c18a86071a92197c401412382461a1a00ec017003a4dfc8ef807f020212fc9ee85cf1002028200ec01700fe040400e838d087200dc8e084c3a3a20ed41d487950e3d10e600e838d00fb1a6c21c401d802e01fc080801d006e4784951807d0b9a12fc00c85550629007600b84c300320c543f2801c8987005c2618b350f320d1c3f144c38fca130c73e44878d0210ba23bceb720460cfc80943e9878a0ea42e34315862a38ec2a0902c862b0c5422984551c890c5682984571c810b061cc82ba80331f4c00c4017862a00e403f82c1002a005c24342c1862a01fc65780390a4e0b0498694051c5a4f747c884f307aa173423b85e8862b0c54160871707d201fc92e87df0baa173495b92a326c61afc331866708bb1174a4a47cd883e130a38bc74d07d301fca5080d129460fa235fcf5d292a1f7a241c5a1078708ac1e143e99d260b0218ac2c10906149c01c93dd07d23e44279807d00fe4ddc2e6804f062a11de23b842e8907208c24194a300fd1a863dc86be89070b04241925d294203443e68e930baa17343a692b725461f5a241c2c122b2471c2168e930b9a1d3440b92a300b21a841718a3d09062e3a374c3b702ea1ba2340c6630e2d0f0e0ef83c2889f1a0462e8590830304c40c0443384863a22160c2c1280a01fc7168487006e00e441188190fb209f422742c1a80a01fc71684870072206402a87e708663d748e887951e5e0b02219d40500fe38b42438037007232bc11884bf10462064737883508651c6e7ef871a8fd317543f448358462497422f938d256e1ba4432483190524012411c07f103f194440ec73d0ca91a6e34d8e8906863b1a40cc07f280a38b4243803900bd205614382791f391f6686587d921e11a6634c8ebc901b0d0c826472f8e5e3d4a2e0c5c1200920260298c2f0b221e12401c8390cf11cb63968f708ef71eec383877a8ffb1cfc19847f98e7e0eba3c8c37d014d1cbe761834720b113be3978790814302842774477995e4b6423b47f59c4a00047e347f38b0a2cc23f5c10d0b7d1f96233940d19ed1f8e7078f47087e3d2a3efc8b729411f6621f8e748faf204c40384570fb11f4e3e992f51c891f4e21e87d287230e449b647d3888a38ea3e5c7cb23a109d613a9059068a3b0a26ac55109a91f4693f91f90cc109d613a8ea1068a3f02086c5d502191f2e3ca9318890f0f54a50408981122cac2438b428f9316549f6426b84d640ba3e2c05919ce2d4a3e1c6430c8a2d223e0c7c106220c6c52647c194ee0c3c5ee47bd8f7a0c4418d8a4a8f7b2f6c1878a748f530f7423b47a7a95a14ec387945684d73ee41358f468f4b172ca58462f80a64f5c06a88de86af17741ab42159a0218bc10a479f9d863d4c19d90188f3340cca3890428f231c942f0800a8ef70e1c875453f80b214fa052c4e3014906e611381b88ef301647f7476f80b244f2160c47b05811a7e059869e8ca7127c32946f58b1e4c9a1d9c76f07651b1636286f486cf1ec41b34777843e46ea3bac7b3244d1dbea4280088a9b153427c85cd085e00542e784d48ecb18b410b476389222eda3b0c7b1273d0a3602c828c8b2b196c2ca44399d6e3d141a3902282eb01640ba405f80be10e481d843f1c7d064e04c809d0325169600385a48eb740cc7a383471d710aae15593c88ea7114c8234435894e1b72160c43505810ac6171873f05610d2622b8349088a09c48a2474d8e9a391494b8e3e8e9b1d34814875188ae412a3a6c451089640c23a2cdc304f63dc239fc39905c51cb613e90a2898f14ec263943a87db3e341f647298962082a18ac7cd062a10b2391cdbd08ae372a38fd3771c5a01f429d84bf263e37c40e4471ba1461d8c80f4433a7a21ff421988068e131c6c597459f86561c2419645198f561b3c38c41cd839a) (q (ReplayFast.packedGroup 6 0x1c64085803f198608b48d2810909e606442988651204a08ec15c913707a91c660d285310a0e08b432891df070a40942bd925b01ee173c197867c8af734148c282b885631cfca1182b08a93445c7ce83471e05132e322864118390abe9eb920d0c5e193c2ea82ae87af08fc953822d099615241eb41c3960215ea0dfc1c3037d1aae4478891117a22b435587188c93111c81845f388923502209c41311b235ac1328d82816b02d47a385f3205d153e6a586491b5110062a784008e83077c0a541998332005a396cd3504ee388a394cb1b17e22f8c9a58bf687370e6c3a247238e4620543964723a0923d34140901e8e3f3ddc13e90ac8e2f1e84181463184ba4edc3ab8764884b2d145a685851885064e10b8631084905060c9814088fb09f41448d4485874dec544412d825a0b0a176c47d05d90d5e85a8356862f1cc418b46658f6a23ea167c6650e2d081611f82ce838308140e04693845a1a4a0ecc3cf03b115ee5d58b9f0af62c0a310c6211f811c5e17d94768df71bec24b849914791bee51d849b174d1bde255912d05551ba6091832a8cc334f40108de48c930d1c6b242f985f24aca239c20f096211ca02bcff10cc2015a310cea1068e3c622f0cc4b0bc11696958802a8aeb2f942d2832a8a43001c268d4410bae3842015c1710055131627b937488df3ac423c42038a461484101435d86ba0e7410b4461982a190460b4357801250ac2304171834a005a0b6c6370f4500ae01582e1061100ae015873d005617fc3248621076e0f1c0b8402b85ba131425787fb06ae1cec1db83a9078a0ed425c838702da1b145f2846f00550d5e26282d7095e1fec17f937300121ef41db87c10d9e0d5c201416d801221941ab816d06e5100e2ba84d1082e10646fa42ffa4fe0bfa06ece7301ba038420146c79dda3c0c20d8d5685ff0bfc80085cb156519fe7ab8fc104d236a2262c67f076e131235fc38b0ca11a6e098929c8d2309bc1328d708d1303dc9bc4687a04a0d6433e42fda82e179c17e86fa8d030ae4812467f8cfe0b848c180d3230a0edc16e886504be409233fc2dd0bc212bc2ca467d90ea0282333ca8f0d222c7231ac4ed205118ae56981690655170618d85c08c0f087c2de45e1a256126c24b8a5e8b8f0bfc68045c1861e2c3a2dfc31b061e2f52277d27f097a1982176c2ed092e30421abc35710ca13bc2e0455396ce461c08b811900b905be3e3855302dd16a606b84a485ff49fc80083b31d820bfa2d3c19d295116862d0929b208d16869f58e3b088e38fa15ec2bd04b516569228f4d20920a0c6d042bd857a396a277c4ef266913466eb841d21bd015e680825b276e015c23c436786ce1ebc3da8c4481b7036c2684575a22e433c20d8dea88df179c2cf846f0df5154683c843f1c9513762ba855109b9164e0078e108b1716cc90244dd89ba3e1a2bacfab1f463e020b7c7c702dd15be561806914b9157632091968aa715d42c58b3e8aa3139c26d8fa48a8302ac07644d5865a25a42f344c58b2a16fa261c65f08d61ca225fcd2f05163872241c43f08ae440a234c6672341003612e84a70e9e097412d82b9094e0034007867e88730d14046c08d21da42e420a90de8823001c00a922d228110062908216862f142c9f942a9800e0cc204cc0990c6908cea3b82a88237046c2e241158802100c2ea943681df08cc0778114826f1da409b416d829e16bc18b40df88ae34da030c16d01be01821f4c7231a6d08ce84a82331b790f0e3a385a6874b16d405f43a39b9a0d1c6a7439b84f20a146b843938c862eb2192d00106490cbe091832e86470c8c82f435b9a6e39441418e1286a70dfc1b88b70869351f404742038746082a047c2030dee023c84b43298ade0e3a192cd89080231ac315836a80e3009c03841c9874a0722191d0a7067a3dc2163c05b25650af60ef805a84b318349fe41f58d124b720f4c0d528ed075e0918330838b140c2d141218416048426a4177917e0c947c990d908a239720b8c5e10b7d05be12c8b38825f172c90640fb86b60e6c1054017802e21ac028807f0066071409791df02ee005c03f80fb02e204bc43593f9097e00cc940877b17ca4f140b74177802e01fc07d8171025e21ac25f803325021dec5f293c5014104be4118017025e0b6c0bb812f00fe005c07e803325020b849b188130892201a0bbc017025e01fc07d886b097e05c416d807f002e00cc9408f5d0e6a1dec21c417180fe005c07d8033025e130c03f812f002e02ec07d80330a76206c1d4871e825f005c0eb807e820310447df401980b20062060c1e903c2082a011c5cb248d007605f83b501810066097831112c5005e00b940526ee38b41e14017802e007403f937f00a2006402a8f5d0f95005e00b801d00fe04049bf84bf00724a0400c93f923be008c20f93e317ca05ba011c01d26fe014400c80550cfa0e3200ec823004614f403f82c70046005c29e8e2d26ee501425d853500fe040407c8f5d003a00dc8e091e1295e0e4c1da931f097e0fa42a8855b0249007603f80230a7a1eec20f8e2d0032015400e93d702e20ea4195816e82e305d43e2856d03a5007600b807f0202008c29e87bb1eba107c7169377097614d407c801900aa11ec2ae829502ee0edc1da83a9065605c4490809b02de09f490686291d2e148c00e417183a605c460c417782ea) (ReplayFast.packedGroup 6 0x14cc0b280c1033601cc65780b50c6e0bb41db83a90dda167c0da81c08183042c04fc4b9013e03e4060816300c2007c1168533016a45d411d83d902da07241b140c1803e027c07c819b0ca211ec030804d076e068437683a917ca0dc204fc061009a007c11684a50a863a6c06b80b90b19026e23c809f01820842030c38b00c1022639d872b08f21b9404f808880c30134030801f076e06ca030c04d003e169402684ef05b613bc0308191033a007c96b805d045a18dc327804d070a0f1c1d484d5013508363e18b2f0c822cb2030c1a5009a018416d8d0480c3083c116820d0246013411c823f034a08b49e083c1234a007c29984a500c20ffc93f8359054218aa11cc20f045a0834091823f034a013400f8d0519860f04252853300c20d64a0d9440841b0694328819d0cf905be31f871c809b12e4026415f847605ba026c04d02be063c0d2801f0a6601cc106416f84720792039c075045a08ec03980d507aa53049eb900b06c901ce11d807307b20abc1308ff10bae18b40b78528855f08ec00f822d22ea05b4091869308e9083602691c1009a194424241bfa72611820afc04d2382057a0b7c01f045a0f6435a415f809a069432a84b9009a057c0a0801f0a66063c0d281e50e2603e400f823b037e0f64157859b02de05b402a905082bf007c02680fd031e069403a80590e26057c231816b0b460c520b6d0e722e9057e9c791470576173403c404d89720bd4122818d05ea08b40c8804d007a0c9a026c22d009a330c8d28651070a1a02026c2f5048a0bd40c8805d045a16d41c2801f25fa194425290251fe2015c22f804d0ab64c0a0a3c059182e3054320863c8137026c570844907f2422c7d8833b1e29044634b87868183157c21740b59b121b54299409d96fe19d460a40478b96011a044c55f090d007e00f83b50112063c04e80f50182007a04ec01f028e057c1168111013a32bc08387e7251218dc0688597085605ac737409d8a6219441a7808901f218e400f4089803e0bd405d82450a62007c17a80bb016602dc0a3822d01120f7c25b83b90419022629886510322057c17a801f017608b429684d902e6038c0f0869f00ba05b431b87fb05da1f1405a9035205236840258070803f08b4044809d02c616d41c9807300ea03d407e85310ca20bbc11c801f0712048c16981a506d21c5c1b242d385a61042177c089072603d403a8073013a058c11685b5034a079411d801f02460bba1c9c5310ca2022404e838524f2159a131cb2d092e2caa109c38524564ae436086a88353415c6f9826f1fc9054e761841b1a95027604e8089035219540a982db05aa0e4a0a9c22d011206a403a8152841b179437584b48353022493c809d0a620636328856682a7063c19340c59bd635c419e8db080e301c401387ce813b06941168089013a0b6c06291a519860ae435f9024818b0edc04482db05aa03dc1d483c70ba21afc252927f204a015c313855f0c61027604e822d011203d410780d50d7e49e4340409d811208b404e818d00ea0c9a04ec089013a024c2e8409d845a14b42e881910a62027403c82e90baa177438885de813b022493c85310ca2027400188df20490276062808985ea027427781530352083406b80f901aa034410982dd00ea01cc0af822d0a5a14c4900816d0ca20e9c131836507ae475c28a87810e4630ac044837f00fa4b2c2378311178a0db45e5436586ca0da43169254874f194416b82dd072718bc0f2420d85ea02740d041a982a60bd404e84ef045a063c32781a90cb21c4c06891d10f2a4ae4a4f87e924a906a604e82f5031e193c298865100e613bc0af822d04b61c4c31b874d05da1c6a0a9c2f500ea01cc04e84ef02be14c40c781a10ca2193c389846323a21e543c9815304b6083498381e482a703440a992b907aa21540d483bc841b19443a680590282205a04ecd05041a083c04e823907b201d4039815f254647048f085cd09620edc1d3437183820dfc1b88728838307048568ee3039b0cfc83041c189061c241fa81cc8283149c3228392813b341403a8073041e0834277822d013a32bc23191d10f2e129467c88650986221423c409d9a0a01d4039820f041a13bc0af8655195e12e423191d1094a15a43cb8d8505c60f640a0809d097a070423c852d004650022b4c3bd069e06fa277c1a505e9120e3e186430c8a3114604934b187d11ce2418445218111be6118b2d18b230721fac7150c82316217ac22d1d35069e30893dc82bf057c0d380b3016e051c38c822d24b6174c17a84b6834f08b438c815f034e4fe403a8073028e14041a783f4834f051c0d3850118c9057e0af846f01fa03d423944b5803201f2237c15f27ba172c8ef93f90e3211bc65784b503c911ce0af93dd0ba617342e591df00ea01cc38c85070a5a14240d0940108e60bb4155446f82be477c9c7875d05c603e49ee85d30b9601d4039822d0a5a063c2b486892802129425e84ef08dd1d760af80f927ba174c2e591df27f201d403987190a5a15a4a0084a50fa2097c0f24689831e0f620e4c659024607220b0c07d12420a1c13e810e82bf1a243ae822d0e32069c0b0815f0782174c92d46898eba08b438c81a7104a32b492d85cb28c237bc344475d845a1c6471c81a78a12069a3a2c0f701811c660ce8718839302740e447439a3a37d238cd1df034a))))) (q (q (q (ReplayFast.packedGroup 6 0x201c13541ff8dc61e0a0e3c1ff038d0cce2c7935685b30ccc16c83fd08090b662c48f8a81d3007c00b80e9230a0b6461d40e981d230ea1f6c0b30cf103a61db80e887cb0c2c01543df8462007c00b9025230a341436e420598e608121ecccdf00550e5e6ad84171aa10d5e5628a1509462b1a039ca61061e2f1a028c3571e0e01cc78a805108923bca1abc0511de601cc78a8457087a114c7048eff1e1e133404b941507ce357c1ab8f130bb219421abc2891d8d078e302847e80e701cc74f8ec704f609f41ef407380a201cc01592ac80e70f646af8ec7050a3b9a028d1df1d3e01440398d5f0c0609a423f8eac80a301446af81e31c12505478381e31c12337c78a939b089a3c3a0f1c0511abe4e3c78a81e308b23c3a0f1c0512816357a028cec705123c4a019c097001200cc1ab8051072e078a1efcd5f00e63c4a1ecc3df1d8e01cc78980551df210341ec4135826a01ea1efcec707be01645c283df1d8e01cc789869d260e3c521efd1e11e2a0b6c704845707b3069c77943d780a601ea039d3f91de60f5c7838449088e3c540398f0e87af08b4066807e87ab0cd400043d3888a43c21e0c3c10b1e160c59543c18fe63082028d169280e013c02881e2809b1aec02643a783da0b6c061414d8a0a05321d2c0d506190e4e06e936c871304643a043718cbe15ca1b2c7030e1a0e320c8c79b0f2a129c0c84361830e18940474197803e065c0c583a484cb13b42fc40858e661942000d01d010a3f2400082651ed502160008f6b203a021413e90888073014c01c807a810b407404283651b7502169fc9073002e49f41b08e4b0476115c84585510bfe05c432f808486c30d8480e8365800209ec7b543619b76014c1aac03300f500061aa82dd05b6000484543559fc241cc1b08e4b007a0b7c8458453087a42141aa907886c3028c7f0907308ae11542a8908b210a182ca1440018002392a1a8c6050d710d3e36591c68653016ca3e431f8356071a17ac6010e62140c17a94bc860b20844b242f58ee21d9c2d88328857b066c00b42a1822e01720c3c0170acd054639a921a80ef00d403b81870371050e2e785cb0b265102066c01f095d02d605a91a281832c0c0608a79019a050c58340cd82a2030657c8b051606030458487af093a19bc44787e1117a0334a348af5083e2c1c3678616819b2c0c582849d019903b61ce83bc81832be40378b030182088c58286432386223c44887e110b21a0c456946908422bd41508b07070e3d74510863b0d4e115c07642a19606088c3da80c123862be4447864300de222c41988bd0706373c0b78e4f11c61e2c0fe833f075a0e5457b40cd95f228840348b0304462c143da87b70bda228c06683f115e60c1457d41af80ea15ea0a8c4b914f1050e582801f144208940608641028615f41bf8afd16ca14b457f41438286007c31d414386fe1ecc060801f144208942dd8b050c821aac5b286d315fe14b457e40cf876a07b492c8151035e050c17a801f002e08c41c3857b019d06be00f8017046207b408182c507aa176c2e9942f035d054600f8017046207b408180d701a603448c283b524b20b14150815107aa176c2e981af0a56192a150c205002e006c08e81430b560af41c6902523fe0a82186c01f002e042217ac01f0a710bbe00f801702150b8627b93e485a713dc99242c5806a00ec18442af805605aa156d16b0a164762150c7050d150a7631187a884733d34406901e845b007c00b4211a19a42ec22090c88393114c43641c186de3d7203dc017003e01ea0dbc62307c906ce003800f00f506b61418e88835340646cb82831e8506461b0825c831f383c69a82831c85057e06984ce82bb44940d4415385c2102a0a3c1ed0aa504e6284814e82231ecc088412d8baa0b12094c53b09ee0a74a1d40b78cd20ab204fc09f016d04463da8bac820b1e3c6e740c181822be207cc01f158e125c56240c1893a2c1205bcb85092e2e0a059c6090055027e2488493174d01d63ce815d254901362918748808f054c75c401f809a007c03a81c900ea01340f08429009a01d404f8047016602dc09c83de813f1afc0234075809a011c09c82f5036e007c03a8651045a06940c7819b034214bc39383d30c9e18dc09680d107aa0fb408885d9061a1b1409440738ca2043409c85ff27021fac1f9831e808f0134023807301ea07840d04073808e03048e080f9013e1f9c00f84b90a6601cc0f240f9808e013407c809f02be18e2060c3b50099027e0d280478366013400f822d013e011c082804d240e03042ed9460808f027c0d9804d003e08b40238105828a04fc61e91bd14d20412023c22d009a070404f8191017606cc00f81e10d3e18dc0d684b90b9617543d2804705da46c463381fb0282152204fc1b3009a007c0e0809f028e072609f8c3c813f067400f809f0e6a1bb41dc804c813f01340e080bb048a06cc00f92d70ff607cc34f87c5097213ac04f41c1821606ce0e4804d036602ec55581c10acd07260e081b3009a02ec05980b7048a07b425a83de838306440d98745009906ce02685a919e1051e32e92428183013411684b2816b1a44527409f828e2dfa030c351276a1022024c04900e1013625c80b50182063c0268061013e194400f853300e60b6c0f240c1816a0134328806105b6159a05ac651013e0184026801f045a) (ReplayFast.packedGroup 6 0x209c1d687d5251d0b263bb80c104d30eac63e8a2e84431ecc111830681273a648ed84dc8123024404986b6832b1cc4328418985a249fa05fc0bf031206542da403381fa00cc23584a4840314142d9858b080213f20e2c609038907e62ff8802838b0edc9fd41838bfe11fa01bc03707ad05768c28cba824301ac110888f11221f843418183040209a2067c63303910236046801f02ba061c09080cf029d0486090815d0392007c0e2808d030e0e341ac8bcf179a1904490879f0dda01641db8b5682bb0714328408d838a1944090801f038a2f3c00b91df02ba340412383b70dda2f44367808d1785071600f801702421eec5e68231038a0ed45ab80590486467c1dc83ab1766038c5e88bbb064219cc99b41c58242007c0538231161a04c40fc80a31eba467c2bd873d038907e6090801f014e2c34098814f0462467c5d981f90af637f4696826f1bf507e6090801f014e2c34098814f24f207e45ab8059086507e6090801f014e04c410d83b707522f441998bba824308c400f80d503f20e9400b810302420b5493f84a48243048411880d5003e005c08187bb00ea467c150d08f272209d602d8784824308c406a801f002e040c3dd8075233e3d7400180b90f0a187c0ba873d024107e600f853c830301bc1be8180821f043c0fc805100030cec00041f9867a07e204cc099269909ce33883c284d70d0c028426984424b7a066c269019a352a134c28504da351a133c34f2415041697b863f093a04120fdd00103c61fea0fac1b3066107ce91280310e3d07be328804e82db14ac0b641e985a2159a0ebc3b702e9027604e8da1182a075c085849b14b9075e0eb809d813a30642528c130b06368c2d181ef1b4e07a406b8e9102d507a660987af0b0629743b781e883df306433b81e9876a2dfa04ec09d1a6a0c2452e80ab07722ca204ec1d7013a12ba0f2c3b70185027600f81d7094a4b5c6cd81e51b4e114c21e809d1b46367c1dd84cd06c50796609801f1586088c60a81d708f619b4074927f03ea2f0a0ebcda125ae366c22384491b46529c6d3411588ce04520e6ca911ab507260a6801702ba12120e2c14d02ba07940cc804f0dae3b0a0aec14d002e066c0ae81c9029a00dc00b81c50492173c400801f059107269ed814c838b013c13a8476834f1ef436787c0809f053400b81a5009d01ce039831b0aad013e0a685eb006e069c00b93db2546173c03d804f038a42b40cd81a11dc620040e641c5834e053400b826d1fce066c0d08eab100238120d3c14d002e06940a6801711a6069c13882871c4e005c00f82db0af1069e0a681a723c205344698016834f053400b88d304e20a1c0ae8fd1034e115c7e541a7834e05320aec171029b4094090814d038a40f422b815c838b048481281c5051209bc8ef8fd8838b048481281c504e2477c6c141c5a04a477c6e9414d829a048481281c504e249e469841c5a04a49e469f414d8242409493c91ea824340940a6812124f2390a090c14d024240948ef91e5207a115c82b414d8242409413b814d24f2388a0a6c121204a477c8f2827708ae40f47df412d8d761d2a090c2671b4e3694812812d007a0484396412da04a455409682db1a6904b681282490c16369c090d1df08ae366a080c19d05c103d60a1824881a70724879843b222103468248619206902de15980d501a2040416781e9016e04b408080d101aa03d406982b310aa4092080c0f5059604043bc8283024203dc10483f50baa07ec02c80d701a23d5421b842d1e95048607a9025020303d416580f703f6016406b80d501a2082410782c7020204841348f55086e3d2a080c05902010486234842d10f204b208cc50302a103fea468a2481f71b1c9ad86c7083a0e5a079c06f0521038e1958be509aa047c31b40cd84e63a82026c1f3009901c6007800700f500162a684f9228e001400385548093012421e843701c6432c066807101e6437c08c8eef06760d0483890950d7a048407f80f703ae03ec19741218d7a07cc120942b288209aa08cc1ef02321442079c049087a038c03880f3068e3bba079c049087a10dc07190cb029a0332071d39b019b01c40248445087a110486b8e7b25ae453c2838f0b068e447a038c049087a110403890d723be3e9a038c049087a01c47c18049087a111493c8e5e80e30124222843d273644fc6764049809239b422c90fd0cda11cca0180491cda116487e866d08e63bec8ef8f970a024ffc1fc404987a643c406683d321e20124257404d8efe0712024c3fd21820f4c878845321fa0a8477d80ff01ee01340f98048809b136427684e3220a43e435d804d024101261e990f101fa378407f83fd2182114c87e82a10092103c25290e308da038c03890fd01e61bfc16d83bc81e700f4079930b05b60c9a079c0f321f90d8e2d184bb01e5038e28181c50ee21d9c25d821680e30f4c87883fd2182114c87e82a11df60fe47cb4049a1e240fc07e8de1009209ec7cb40499df617dc878903f00b2012409882db0181012607e8de101c601240388fdd0096438c2e18362854300ec0a6c1ef07fe053408cc119054250aa1ffc1ef0076065a1fec3fd229e3bea1fec3fd23be3e5a1fed3c507f30d1c88243d388f6203c1e992d7101e113428090fc87a70f4c228840687a70f4c73a43f5874a49520e4c4490391084e117821284d7)) (q (ReplayFast.packedGroup 6 0x1e602c801f1542005c00581750c3e461495280d5234e167423d8245292a01942b1818680cb01645b782f11759015e24e91c2801b003425c8017029a1cf425c8017029a0554047400d8972005c00587bb09ae003490883c90ace0824398805700f9003626b84b900161eec1e2800d075601d403c820f00ae019203cc7bb078a01d400683ad0756135c7f8832904ea1d5439a800b0972005c0d480a10bf60cf409c942d01b2032c7a840758d8a2f9413a400d878a135c00587bb05fa0034032c7350141003639a83c50f76002c25c800d03be016c13082750f3a07c400b84d706520bf40d482b903da46140c78ff109fe17ec03a833d0d663d241e7806503ce08642958203289e024c04e40659ea617bc30a82e50772005c89a8f2b057e50849d4400d85fa135c11d8017077a003403280a109fe16bc02b8785226a03543b6943105760f42032c72505aa1b6c37083ca80af16bc6398785269a237a005c7bb0972005c00580b10392019404484d70ace3fc40ba83c500ae1f4412e82b903221754107809a80af015c1d6807924fe097415c82e70c4d01e63358079074209d2044c06502ea02c43dd870706320e1c2a5859105aa48440764065816212e400b806506320e1c2a58cab075211c2032c0b10392002c25c80170f76015c03284a7076e0ea43ab855f01120d841e2805b057206bc25781228113062465d40658972005c058800b0392097493f81e90d2a09840328ff1078a022402d40c5819a353c1378ea4816302c440e84ae81630314104881d0012002c25c80170e7a02c42f0839b0c0a0a7432640c58f761cf41e440b3816607fc1d140b39ad231d46a2407580de01b4508400b8016346403a80b2816b11f40e640758392002c1c387bb0972005c118857b00ea129438040758f0a01d412d40b3816612e400b91128167002c1c380b5076a12e406281c9016646fc2d786d8816702d4059800b018a072425c801701ee0edc1c383a92002477c1da831d095a03fc5638b2d17fa30745f4851b184903fe00b8de906363c1407f8131142903de1c3927902b9031668c800b816a12e400b87bb23a20f240d98009225a081c10483a90736477c168800b021a02c430281e324ce19341f983b306d6188c03984d502ce1cc40da400b802e44b41cd8009039240040fd807306061e8424086290d1e183c005838f0a6a1aec29440b58972005c02c87bb016a47440d983d1225a0e6c6e1828702aa379a05ac4b9002e02d468c814c816b02d425487bb078a0e1c0ba84b9002e15ec07b80c5042e01d412d82b903c2057a062c79b0322117c00182a0816b0e1c25c801700b2060c0e181550e6602d48fe847f234e050c1e880c48387072426b9244830701649cb40b38972005c02c84a501664ab49cb9245030602d2059c4a50972005c3dd80b323a244b416e839a816700ac05991df19be0bbc896924508fe02d20d9d1d10959069e0378d4a82c34124097c28b1b41048e1c8825a821f005c11783c90f7212e4091810f2492008c90681c8821f048c00b84b9036604bc1d4810f073249fc0d3412f802e048c097410fa382043a091c017045e0f243dc87930f2a12e495c8ea902c2048a0d9c017045e0f243ca801f03660ea40e192b91d524adc2eb81f48387005c0d983a9025f08bc09741b3802e007c8e08a2b00f9069e00b801f23821bda0b0c053002e007c9ed924923aa008c37686bd24da4adc27a880103660d5432c92890aca0cc43fc82c101c2070c0a086fb095a443a091c017045e0f243ca8ea925721ee425c801f02c2069c091852d05da11ec1c9912c834f005c00f83a90532470493f807d095a016424482aa8247005c25c822f07921ee43ca92b91d52058400f8325225a005c11783c90f2a3aa40708123064d058600b801f256e527c2e5807d034e1ef41bf81f2825f007c2ba812f09720582097d265254604bc0e441618ca20582192c22f09720c942a1410f80fa043c02c8352864b08bc1e487b909721bb400f83250ca215d40e4949902c10c9611783c90f2a0c92193d167045e0f243dc84b90dda1e5419885cf254601f402a9302864b021c176cea92572007c0d99499075e12bc155416d82da407a05fc17f145900c601d80bf230d005600a803084d73db41a3909884af10f47a5423f9aa20d1c6eb42118ada0d742e241ff868209aa0cbd1db209905b61a08ebc81a7034c108411f84ae3d32063c1970e99017613d826f1d09005619986bd10020054063805d023e4ba2063c7690ee60dec199801f018e164417640c78ee61dfc199801f06f61df43b486bd047e0c9c1ee83cb06c607fc39a8535064a1a946c4816d094e031c3564363803e14ec29e861b08ca33dc9ae83c506490c9e37086e70a790056185877f0efa04940bb83ad0666007c1bd86bd10021dfc11f9167066215fc00a85e9064e119c2634333895e1dfc3be8363066605da1bdc3ad27e90d8e35e83ad0662001c180434f8c1a141c37741cf839e3af2199c3b906660ec406143338d7a0ee46bc432f894e097a193c7730ed216441f0844e861348a43374307a0363d5419d8ec485db14ec38782d58ee61c82167c2cf2096192482942cf859e40a4226902c859f11243a942c981420d6403e409d8ade0272083c1070443035c176417f941e088c0ac837b0442223c1648a4107720304098817f0fba) (ReplayFast.packedGroup 6 0x8e2063c0cd018e19b493c874c818f412c0638ebb1d790336063813d1d79031e05780c727ee00ba063c0af209a4114272808320924fdc01640afa08a033405780c701d63af2063c5132052136c82380411d76202c0f880c6815f02bc80f8f4d0e461cc4300921b066a405a057c0cd208a476c75e84df015d03360668ebd0a2603de8ed80ed0e62476c80f83170d7a1bb480b833528a23d32076c083209200b439140cd819a1cc4300927727e6034435e9017066e407ca2294490b41033609580832092039c01680cd0e45039e30693f701a304ac7a686990676407c0a89016810705c404140cd8e6a50d4058d0291e9a3af4823833b202e1af48eb845320950296a1a84e881070af475e80cd0e46020c9ed904c81070af40738ebc805b18cc0168ebd0106405c0528161203d0296020863301ea0722041c02d1d7a3684041901f032e3af481488af1d76412c3598041108e22944218869033a04042d69045208e4f9c2bb829e810700b475e8339209a3aeca22874c805b04ac0169017014a0cdc80f402d9b4200b4025c28b203d00b681480b1115e210c43487bf083618cc013904d01da40d4068804b07f6222407b904521021ac40418235046e3eec0168fec8107044c22d886907ee07640418427098240ea07bc6330c8e0722058c60f023202c2052cebd20523684457884310d218cc9b9848d014903b631991b303910296814904d014a140c058d44501ad0296826812d208a17c40d886af0a8e145c096904501da05cc0529445016103b639a853681af411c71f85a11fc20b7406b40eb89c64fdc81440b1825602c4057d435208d00be822904d01ce02bc08980cd1b4240a401783cd02aa18141a891dd1b3a40d471f82650096210c12582d11fd903360b8901f032a0332073c345203d035e22c904a819b0d1482640cb9b72053c01940c597d2125c5f340b58b1e0a3427088108163073c71f409d845a372204dcd190caa12ba049caed184601ac53a40918bc2024c01fc09b045a026c01f80910039026e8a6809b23be159a04dc03f0602477c8a6914f24b607240a1867c809f3b9402790ae812708c4083408d86860f52044d19f14fa0ed400640698972005a028d19f0ca1013e1a38f74807300e40e4403380a200cc76d87ed009d00ce0198ee5009e01a46ff8051087e3b7403bc7810cf5013e0278ee280d300cc77294a700a100ce03b80331a9e01a477140778066353c75b827b1d1a078c01980c51d6d00ce22b8dff01123b7c028843d00663b72028c0771bfe3b840288ee5011a110c76e81c506e1023603b8dff011a3b82028c07700a237fa046c4551db501de03b8edb1dc2023421d8edd0cbe013c0fc8ee2809f013c0348d4e811b3b8403b8edb08a63b9203bc0891dbe45347718cdf00ed0226044804f1a9d02260448edb011a477c746408d84f63ada044c08908923b92044c44b1bfe111ca538ee080ef3b940348d4f27ba03f42e680912736482c77084411dba4684235909f0342005a034c2891d6d013e00b801f009d014622c8ee0809f12bc2f08ede8053053c0284019801601a402c804f06360ddc515801902ea0224507822f0052290404680c1012628b41c2814902c601dc0dc945481270164134408d80b2013c18d8069005229041bb837f06da28ea014c059009e0c6c0348089141e08bc1bb8a3b0f720eb41e48a2f070a28b40148a308113013c034837706fe016418d8a3b0c821ec40ba8173044605fc516808914820ee43dc80c102622e7451b870f042e1a843a78a390a1a28ba044c06900b2013c18d8a3b06ee0dfc32086cf092e0c12034c04f00b2007c034846301124d0c1888b5b16be2d842c18b268113007c00b8069230a1944122818680f311ec182406986de007c027817500b201a49a181ef049a34041888b5b16be088c32086f3169e0d64123807908f60c145b286c90da62d6404685ab09e6194426281d30f8901e602783111a02007c00b823102ea016466194b5058e2d54245924480d3187c00f92a501aa158c1c6404f801601640278bad06fe0eac06083ad175e0db45d3404f80b2013c060822b0772002c5d68b79175e1eac03c836f011228f463e8b6f070a2a84034809b174e2c9c049856b0ae2039c5d088e3037a4a2a04dc059147a002c5d6836f01464df4049c0eb1709022602c836f07722ebc0058bad0d9e2e9c02c801f15420ee49e98bae80f3016402780c107722ebc0058bad174e0dfc3678079003e4f4c550407980b22de402780c107722ebc0058bad18fa2dbc367837f12c605d45158a3d029201e403b9263261249242b3407780ee043a03cc00b03da0914032c10f0319013e027800b00b228ac1bb8b79147a01945508ba7011201e4005837f06ed022602c87d107e2194c5c24079845e016451e821d00160ddc5d384890f6616f4447882b117a01e41e487b906da2eba03cc00b06ee01641c28b6f027609c49e6406580b2013c51e800b06ee28ac1c1806900ca4cc45d38489226101961bb847b00b244c45d3404f80b22e9c02c801f1542002c5d6838304621ecc02780a300ca11ec18680d7272d019602c801f1542086c949404f80b201e45ae801f1542002c5d687b304362de40d583bf002e08c40e581030216032406b847b11ae2e3c2de80651736222c42f8ce907e250ec328804f048e1a9409882d30169))) (q (q (ReplayFast.packedGroup 6 0x12e098821b0e8e21dc3f787f10fc223548fb8181184500be016801f15ce00bc016801b076e007c02f83b507522bac00586710d4e229c4548833116a08c400f80770536012c2c7808880ef007c55d404b8e8e012c54440498ce21eb4367807705d61a8c3c5804880ef1b3c3c7878d23ce146202fc02d00360edc118801f002e19445748aeb1d3619c426583d9274901268e5875e805f00b400f8ac4805b006c1db802d005e012402f81ab00ee01e6118801f002e3a6a03bc1cb06ce007c051807726f64a8203bc1cb06ce01dc21292a080bf0dbc02f407789220bca02fc3b7003e0ea402f8abf06da2b0202fc3b706ce255a024c02f00360edc0168367003e0dbc02483a9076a2c945908a7f1646127418480578d9e05ba024c02f005a194400d83b706ce007c1b78057017602e4248805f044619bc447888d117a22d403b8b4d1696199c31f810502de1d8436486d3002e01243438b3d248a04a481240778b062c9c14d8b4880bf007c54782731515015e017802d00360edc00f836f076a015c5468a8f15161b3c31f871d1182005c45691850cca29ea02bc01f005a006c1da802f076e0d9c111805f169a2d2c24e8057112222b400b855d230a2c4a02fc223005a006c1da802f076e0d9c02f8b49093a015c44888ad1692007c00b820d230a465c588405f86de517a017c02d00360edc00f836f005e017c1da8a8116622cbc367820d00f20bba02fc01f01762a04598945f165d00be016801b076e007c01783a9156e30047888bfe805f00b400d83b70462007c00b81ab043e3a6c051802f026207448d4888d00be3094613849712c9017e11e930f269500be00f805f159100b600d83b7003e0e1c1da83a9005a00bc5648ab71502017e07c934a805f01a41da83a9076e08c40178c25166230043da813103563a6c051849716d900be11183b507520edc0178b2d163e1d1c13183c126a100be1d4802f17fa002c8c6402f8b0e473c062934a805b006c1d483b5070e01a41db823106de00b40178e9b0146017c5fa8c0b056e2d2a02fc853164201bc3b1402f803e2a2c5778abd269611ec95e8a9c805b006c1c3836f005a007c24e83b7076a1ed4017883b1126181c16191b4805f007c24e83b707520ed4321800b00be29f45478a7f005e0c843a3882f072a224c0fb805680bf0edc00f821f233a1e3402f934b00962ad202fc3a9076e007c8c68ac0809706ac9a2402f803e29f45478a7f267a1a34053852b150900b624e87b500360ea41da838706de088c337888f11161f843ff88330016190c727806f030251a4149919d03fa238c58a833b0f1a0e5200dc00d0ca208b400d814100323d4c812801f071a0d640d4833d0bf6409400f838d06b20064156879e803700b400d802f012a03a405b82b3003e0e340258c9518c6158a025c01b005e03a405b8231003e00b41c68651073e082c1af81c8805f007c00b801b056608c471c8d05230a0f1c04c82e9046610d422e81c8804b0cec6a5401b804a00b43288779045a0b2c11882bb016e042400f814700b24ea41298277050619d4795802f254a0e34266801b1e964f1421e8080805f0acc680853f082a0b345e383ad052e2ff2016c2b3001b0e1c0064025856605ac2ac87a50f92007c1ef877d07720164159815304aa4ba4050401b85921882009c47b0121004601780250a8a00bc00984d9004a00440ca904d205213b42738ebd208e006c01d802d08461bf402f402da052004c0178025032a41342768ebd003600ec71f84e7208e1cdc10093810ea1006e0099029005e00940ca904d09da3af4016801b0a5e0b8200dc65100490046017802d00261364012804b000e006c08e812702d23af40089495204240a427484ed209a2a9417a402d805e004c26c802509a600b408e86510023405c0128731209a01dc008402d80261364017802d0049012e28f93e9001e00b690185cf0d86108c3c385d8804b00948248013005e020c6d0802d00ee04b402540779d7a004c82680770c6900b675e8f4d0682407c3688ebd09b2039c0524025804a1c8c00991db209a02c4021902909ce16b48234025805e0104080901f2092020c0974013805e02bc01682a700263af4057802d00863d34012901f06860c0482640b1820200ba016d049010600b42ca40af80263af48a480af24ce407c01784f71e9a03dc40640af8106004c75e9149005e13dc247873d209a02bc6ce819d029e0ee4a3940af884632e2009c0831b42004c0bc901f004b34640419049004a020c2ca4025a3be00b2009c12b00263d343688013010600943008594804b00bc27a80d1002700bc00984f50d7604b430791df0dde1cc40764013810601dc01690490c0a4ecc0418da1004a413403b801310861efc01690490c0a00bc6ce9035067e405c05784d31586145c2979181244a3eea057c08300ee00b4824802f09e208a406b4013810640a401680132092367430293b280ef0a9c017c077005e413428380af0a06168416f82ce815f01dc017904d0a16141c2818f4d02da1cd4058402f80ee00bc7a680af0a121a12057c02f1e9a1b2403b86d10a0a3d341a1901f033a1b2412785610b4100be364807709b2020c8ef802d209200bc75e8083005a499c8244077815e031c7a686d10106031c2ca80c7015e093c05780c7019a45243a685a100ee017a066c03b0b4e) (ReplayFast.packedGroup 6 0x2440088f7d02e2023a048c2792121023e13d8dd0808b3f5413780108027023c9c7803f000e004c048809b23be4ac4a4084f3008a00846f68d7305023712048c08f271e00fc30492b1228613cc330408fa3be023c0038312811f0fbc00391df0136004c155408b868e00ca022c04506b501ae255806a805f023c59d808b14da02740068019012200bc12180b5187102760478b3b076e30e41d4802f18064d2c61a4091811e2cec04580c3012215ac61a809d03560eb4601409d811629b424c800d01524b4a048cc35001a01640458a6d01564652047c08f076a2e4a017c08b005e29b2047c08b14da02b402c82b30772344c0b58e4500b20acc12280bc8117006c7ae801f15b63054045806f003606fc328809c8117007c3c8402f892a3052015c0910115001e00d84af000e027c00883e50031001e04f800701460042003c09f00560abc047860922860fac32d8007078e00ba015d2ad23be00aa04fc01b0bc1026607d81eb068e100a035d12d01a5019e03587fb00ce01fc040c19b021d01ae00f80170ff5019e0b887fa80c7018c24f84a115cd018e50d849d1431011625f828104fe34fa016c0f500061482014cd390be64642006c02d001a28f40148aa1043600645c2806b092a150434188910df22e9a006c00d00522a840228381175901160e0800d974e00b42c2800d173600a4550815b0262027c9ce402d8182029c0148aa1015e2e9a014c029003e28f424a8b84805300a45c9802d01822e9c1d583b916f24cf45d7402d803e28f400c8ba7005a02645d7402d803e28f410e802917262e9c2c080810b6d00a65d3801f147a12e45d6811100520e145b78045105e224c0164045974e00345cd8a3d02fa2d7402288c3112621f47e292c508f651bc244404586de4eb412680cf1fb500a65d3800d173612e45d681110052007c51e822500322e1437d93af111e22443ff882b117a1a0c0228b6f010e018c07880c9042609340a0837f052101161ba80330a1e4cca016c6fb1f8900a604880c102562e9c00f8a3d0a6213dc28281110df6019c5d093bd063e2de2006cba7005a2e4c02280c1001a2a8401484b9175900a6014800d1542160400f8a3d044a1dd4040c88d23520d2c5b14045877200a65d7802901820034550801f147a006404c402d801a14b45504029801a2a8400f8a3d00520e2c1c28bad16de055c5c24029801a2a84048801f147a08940b280190a5a481c5c9806310fe1bec448868301e203240dd933d16f100360068ba7170a00b4053400d974e00340578bae801b03045d38045172600341b78463026628f2006c04502e6032c006804502e603045d38b93029e04c400c8bad02221b3436992f900524c240d64045810201141c0852b1759011651e8ba7003214ac0888045170902be0168b84814f0ee45d7404986460124a2940a5876a0062051c3b7003102663d781c714b102569c392290b7102461da813f028a062c11381df0416007c00480db0032017a020c04106d5023e1f6816a811308b413340858d0e159a041c2310af5017602e91ac8103006c23140798b5e00ec102407785b60b748ef90571c86115c817406988ae374a028c01b23a1010e1a283431d390106915870b155100ee02b804300760104034805080bf12b402f4069808600ac020405fa25a0042028c5ad0629012e2578010808300ec020805f05c600d400380030ace023c17c947d00960144211822f00ed017e02f83b70fd5017e01a80410acd015e02f8041006a32ac02b80410076000c028820700d2012c32840778ffa1b7a034c7a10f2e1e749c0836b06f20cba02bc041006a000c02b805f8032010c01582c50032010c01d83b5285a12bc0bb4057869232aa025c7bb0a9616441ce811a80930234191402f84222b82016c0190f5e0df4017802d008a01241c38a3f0d9e19142488304809305cc1e887af008a01246c4824d0df628f433786432636223a024c17307a21ebc51b849119fd00b604f841f0cde223c3ff802d02e614ec6c4824d028203ca017c37d0f5e05cc024809f0cde223c3f088bd009600bc02b946916e1012e0168f5c80930df400c87af008a05cc05f8a2d147e124400c87af06fa01140ac817b146a214c060866f111e20ac1d5852b145e1a3451b4045893e04849d740299b7200a2017cba7008a2eb200dc01b005a0b6c03c402d80360914118801b23823a6a00dc01b08f608c4110830c8037006c1da8231003e012c016802f00d20e1c3dd83a900ee002c0088e9b07b2154c3388306805f00b4025801b04621944017801f002e3a6c1ec86430ce24e92017c04b005a1eb4017801b076a0ea40248bff165e19c42c7821b0d3501261b78641009100b600d823100be194401683a9078e01dc1ac81c8805b00b400d83b7184200bc00d83b7005a0ed4025805f168e04c400f80170ca20dbc621864300de1ec468e818480bf012c017801b076a00b41db83a918421eec118838700ee01a402f8b1d164a0c84005806f1b2d017e098805e80ef038c06a86e880bf01a400f800b0c8601bc03b8da5058a510c04284fe8097006c01683b7188200bc00d83b500be012a03bc00b034d017e00d83a9070e01a41da802d003e307415a8c0517de002c03783211a96365c16294428097006c1d4802f009600b45a1404b86de04c42c7804b18122ff403786450f11)) (q (ReplayFast.packedGroup 6 0x76a008c037001e09042b38011007e004400a8009006e003c120801d0032153c141872e803b00dc12080350391005635e802d00620d3a008c0090022007439a8195002a050c0e4401d8022065400782410acd004600e801100520904028402980e600cc007824101661064155401d8052346400e4029809200f400e8007048200a420d841900e61522014c00f005100f6120875b04f6003c11f4033848207fc045834c803b00ac12081ff003a00cc1a3803d04d500a60398029232100061a38000807b115c72a4035800e0102007c243002e090425c800f04fa033c017c053028201ec01d802f021d003e00b84b9048201c432881c900a601ec01a810f09a21e7c0078018805f005c0cf819909720e141db920d004600f2007c199002e0e141db83a9001e48340118920803f0024019400b805e006a004c01b003200240ce801b0336007c01b8caa801300dc00f804f076a00ac675801b02720b8c092866b00ae052c08b83a92826510c2d78c73029e45ac1c4861300960f141e385e3009a0bdc17d80c50862002c1b28008809f0ed4064404b803e00dc0c3401fa4ce034403f801b027a003401580730176007a021c06d00de010a022c04501dd007600e804e808b10e439c4043808602d402284970135011604d8045011e0edc05183a9269602aa022c05b009622c4449804528fe026a025c75900b2011404f80b5076a02bc02586a680b301641da80ae80b70ee40514043808602ba026c03b0d2a0384603821900b60a8a025c0a30ce602d2024c00d0035002e017800b180e01841c6404380b2006a020c73f007100f616480a1078e01d201cc359001d00de025801a80434fe401c401d83fe010c7d84013802e001600e8dbd000a004c6e54005803a36f4002803f1a6d001600e8dbd000a116401e4005806e00746de8041004200146e24041803a09646de403d9f22371a01bc4591b8d001600284451b81007600e802b1b95007602480df003a030c21e8dc0803b0f6c01b83db008200f421e8dc1012e0072020c0371b7a00cc020804988a6371a020cd69009a0d1c6e640378cda0fa2018c1370dc21b6c05e81d700bd00b630685070de1009e1718031004d007e40b802d0836007a015c02b0032006a015c02b00c60edc418402b80e6006c06683b50752018c00682dd05ae001c02482ab00560af401b8079268214b432887db03160854020402b80920aac01d802a80c7002c00d405d805e49fc005800d0ca20bfc04080668097002c328402f80320ed41db83a9019600bc02580a906220242025c00b018e1b3c0258311015a17f404e404b8d9e02c42fe80a6805f002c06387ab0d9e0dfc18d830f0b8208745df81d5005e012c5568f110b7d012e10e830f0636002c06387ab0a5a2f4c2df85870129003e195832d001e3b5a018c6e905f6179a014c01f005211446ea401f8052112c8c840118036029468c804b011200c405b82db002200fca1a807301310046006804b016e0b6c0358011286a3d5a008c031016e0b6c0358e89017202fc00881c9067e13447a14011816e0b6c003806b1eaa02240188e8901823cac02580bf00fa007c04b8f4b00ba4534008405d80c610f47a3401f816e0b6c044806b017e012c0608f2b00623a2403e80071eaa034c7a3801104ae464c1f3866308b900467a383cd0d92359402e8f19000e3d542fa8657046e3a241598f4f0d62007c40287f704a2187444a8f491e9606dc2248010803f3d1c6b2886f1092151c00f843d0a2e036408f81151e9501f62e4948e80d702dc16d8031009650d4035405d80ba104c276867e80d702fc044854f050601f439785c90141012e04480b705b602e4018806b0096035439e8387065619f206ac65100d600c404480b705b602e405f867d09a20722025c3a9016d006e00d804a808b006c02240d3803647a202fc01b00bd024e00d80928063006c01840d180360e9a004c0090325033600d85e08197006c3e040c98036461a00ec01b0039031e00d87bc818b002426440c380360392060c01b1efd02fe00d90b4817b00241ee40bb8036312a05cc01b285502de00d80c2816b006c50d40b18036290a057c01b141d02b600d8a568157006c50940a98036288a053c01b148d028e00d8a1e813f006c50a409d803629ba04dc01b1431024600d8a26811f006c5064083803629d2040c01b095501ae39a803f000e020404188292342006c035408380360792040c01b01863dfc85a83b724fe1cd40ca802304be0722004c01b001101fe116807f034a020203ec67f0a9e0d1c02e404b8bc2012a039c01b095d018e27c912680a3003403e404580c60d5a013c2b105c60a94a13400d8036003418d801900e60ea452983b7076a297c5328a25004e0a54147882c804f0ed451283b714ca297c1d48a5324fe44b49a5400d80b2003403983a917fa009c93f83b7184a0ed460e912d1531009e02c800d004e0edc612402794c2016400683a917fa0a541da86f51659007e01383e28037207c0e48231045a007c00d8051030e1e5493c8e391a0a461404183690dba091c2e585d707520aa412440138616004a01bd14f005900ae01594a8805b00dc01681711ba100b6008802d0512432a016c08f006e065486792671dda0cfc835802d008900de0089091006e0a146e84037811e4244008826d006e3f52047cf7d0022) (q (ReplayFast.packedGroup 4 0x183c004800d05120a1c00991db002e018c32881c90c8a190c16883b50b8e003c39c401180c600240068289050e004c00391db002e191432183b50021002600480630ca201dc003800927b2000c92b807f00c619440e4801f076e021c0118260803f012400491df000e495c03f80630ca2190c3228047076a003a004c0490012018c32880290c861914041806d02e20092004c01f00c6194401482b3039200bc0ee40078092001c16891df00ba006a003c009008a00f4018802d006e001c01f81a30e7e0f1c1c28026807b018c328867c806300dc0318651007900b601b80630ca200c40168373236600ca022c171006f0024025807f00c619448ef80370089012e004806300c900ce01984a4808301fc077403785a200da000c073000100f6042838c801704d4005400180020b6201bc2ff001500d606e800a8067301c005403180021472016c00103d500a60008f52804b00046b2401f80023d1200ec0011aed00560008d66802300040498d45001f2bb40988b488003004400082410022003c2b3401180360044007824104f609f400a91db006e1d0a00ac01f032a007413d827d0029007600f81950022003c120801d03520a0c012401f8022003c12080a104f613ea000c19500220234000801e803b004412080a1032a1e7a00ac011001e) (ReplayFast.packedGroup 3 0x3600640318651000e00240068005076e008c376800100fe495c8ef93d90a5a021c001826100661492000c00700c600141db86ed00120034328800102e2001c0318005076e1bb4004800d0ca2002c000c52d006a0002005c005045e0f243cb810f0076002a002c0050012003401580630ca2005c021801d1be60b6c8ef80691a7d0016004800700c6194414482870392003c1db80230022004c00293d9070a1662009c011001e0024006864500c6190c1d48c090ca207241448cab00720e1400a832117e5004600380630012003400783b7004619440e4828700aa008490683850081003e00891df000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32260 : (runProg 6 (evenMask 217) (s32260,get4 s32260 0) p32260).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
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
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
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
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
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
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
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
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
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
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h26 h38 h84 h88 h90 h94 h96 h100 h102 h108 h112 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s32260 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3517,Z7450,(R u1 Z18 1)⟩,⟨(R u15 Z735 15),(R Z4716 u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1812 u100 100),(R Z5671 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2569 113),Z6891,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3733,Z7622,(R (R Z193 u84 84) u100 100)⟩,⟨(R u20 Z985 20),(R Z4911 u100 100),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R u38 Z2033 38),Z6120,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R Z2804 u102 102),Z7035,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z397,(R Z4036 u112 112),Z7814,Z397⟩,⟨(R (R Z1177 u88 88) u95 95),Z5083,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u108 Z2173 108),Z6572,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u127 Z3045 127),Z7152,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4352,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u26 Z1410 26),(R Z5376 u100 100),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2361,Z6767,Z2361,Z2361⟩,⟨(R u94 Z3223 94),Z7253,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩⟩,⟨⟨⟨Z35,Z3564,(R Z7509 u88 88),Z35⟩,⟨(R u15 Z763 15),Z4752,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1844 u44 44),(R (R Z5785 u100 100) u112 112),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2622 113),Z6916,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3774,Z7667,(R u65 Z239 65)⟩,⟨Z1051,(R Z4949 u120 120),Z1051,Z1051⟩,⟨Z2049,Z6212,Z2049,Z2049⟩,⟨Z2878,(R Z7054 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z447 65),Z4098,Z7851,(R u65 Z447 65)⟩,⟨(R u26 Z1236 26),(R Z5135 u120 120),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u108 Z2218 108),Z6692,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3097 u44 44),Z7180,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4460 u120 120),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u94 Z1482 94),(R Z5409 u120 120),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R Z2399 u102 102),(R Z6799 u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3257 127),Z7277,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3620,(R Z7544 u88 88),(R u65 Z69 65)⟩,⟨Z864,Z4798,Z864,Z864⟩,⟨(R u38 Z1932 38),(R (R Z5870 u112 112) u120 120),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u20 Z2665 20),(R Z6955 u88 88),(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨(R Z296 u102 102),Z3862,Z7745,(R Z296 u102 102)⟩,⟨Z1088,Z5001,Z1088,Z1088⟩,⟨Z2108,Z6288,Z2108,Z2108⟩,⟨(R u113 Z2953 113),(R Z7091 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z489,Z4172,Z489,Z489⟩,⟨(R u26 Z1302 26),Z5186,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2300,Z6729,Z2300,Z2300⟩,⟨Z3124,Z7201,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z657 79),(R Z4572 u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5452,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2515 49),Z6821,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3320,(R Z7319 u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z139,Z3682,Z7575,Z139⟩,⟨(R Z967 u84 84),(R (R Z4865 u100 100) u120 120),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1990,Z6028,Z1990,Z1990⟩,⟨(R u113 Z2733 113),Z6999,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3885,Z7768,(R u79 Z346 79)⟩,⟨(R u94 Z1122 94),(R Z5047 u112 112),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2144,Z6444,Z2144,Z2144⟩,⟨Z3002,Z7114,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z543 79),(R Z4300 u112 112),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1376,Z5326,Z1376,Z1376⟩,⟨Z2342,Z6748,Z2342,Z2342⟩,⟨(R Z3200 u30 30),Z7220,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u94 Z705 94),Z4656,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u38 Z1730 38),(R Z5588 u100 100),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2536 113),Z6860,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3434,Z7387,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3527,Z7471,(R u65 Z22 65)⟩,⟨(R u79 Z744 79),(R Z4728 u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1817,(R Z5705 u120 120),Z1817,Z1817⟩,⟨(R u113 Z2573 113),Z6900,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3756,Z7631,(R u1 Z201 1)⟩,⟨(R u20 Z989 20),(R Z4917 u112 112),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2037,Z6148,Z2037,Z2037⟩,⟨(R u63 Z2815 63),(R Z7039 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z404 u88 88),Z4048,Z7819,(R Z404 u88 88)⟩,⟨(R u20 Z1183 20),Z5087,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u108 Z2177 108),Z6600,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3056 127),Z7162,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z594,(R Z4360 u120 120),Z594,Z594⟩,⟨Z1430,(R Z5381 u100 100),Z1430,Z1430⟩,⟨(R u38 Z2365 38),Z6777,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3234 63),Z7257,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3574,(R Z7524 u88 88),(R u1 Z40 1)⟩,⟨(R u79 Z786 79),Z4766,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1918 u102 102),(R (R Z5832 u112 112) u120 120),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2633 113),Z6929,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z261,Z3827,Z7677,Z261⟩,⟨Z1070,Z4961,Z1070,Z1070⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),Z6232,(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨Z2883,Z7062,Z2883,Z2883⟩⟩,⟨⟨Z455,(R Z4112 u120 120),Z455,Z455⟩,⟨Z1277,(R Z5150 u100 100),Z1277,Z1277⟩,⟨Z2241,Z6708,Z2241,Z2241⟩,⟨Z3106,Z7187,Z3106,Z3106⟩⟩,⟨⟨Z618,Z4484,Z618,Z618⟩,⟨(R u96 (R u94 Z1528 94) 96),(R Z5413 u112 112),(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6805 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3264,Z7288,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3639,(R Z7549 u88 88),(R u1 Z91 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4810 u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u38 Z1936 38),Z5890,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R (R Z2694 u100 100) u120 120),Z6968,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩⟩,⟨⟨Z300,Z3868,Z7750,Z300⟩,⟨(R Z1097 u30 30),(R Z5020 u100 100),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2115,Z6316,Z2115,Z2115⟩,⟨Z2965,Z7095,Z2965,Z2965⟩⟩,⟨⟨Z500,Z4188,Z500,Z500⟩,⟨(R (R u26 Z1310 26) u30 30),(R Z5190 u120 120),(R (R u26 Z1310 26) u30 30),(R (R u26 Z1310 26) u30 30)⟩,⟨Z2318,Z6733,Z2318,Z2318⟩,⟨(R u63 Z3137 63),(R Z7206 u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z669,(R Z4584 u100 100),Z669,Z669⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R Z5471 u100 100),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u49 Z2524 49),Z6826,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3327,Z7331,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3697,Z7589,(R u20 Z158 20)⟩,⟨(R u20 Z973 20),(R Z4880 u120 120),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2006,Z6064,Z2006,Z2006⟩,⟨(R u113 Z2744 113),Z7009,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z372,Z3976,Z7793,Z372⟩,⟨Z1133,(R Z5052 u112 112),Z1133,Z1133⟩,⟨Z2154,Z6460,Z2154,Z2154⟩,⟨Z3012,Z7128,Z3012,Z3012⟩⟩,⟨⟨(R u79 Z551 79),Z4306,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1390 u95 95),Z5346,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2347,Z6752,Z2347,Z2347⟩,⟨(R u94 Z3210 94),Z7225,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u94 Z711 94),Z4672,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5614 u100 100) u120 120),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2540 113),Z6867,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3445,(R Z7401 u88 88),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3533,Z7486,(R u65 Z26 65)⟩,⟨(R u79 Z750 79),Z4738,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1824,(R (R Z5765 u100 100) u120 120),Z1824,Z1824⟩,⟨(R u113 Z2577 113),Z6904,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3761,Z7645,(R u65 Z221 65)⟩,⟨(R u20 Z995 20),Z4937,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u38 Z2041 38),Z6167,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u127 Z2849 127),Z7044,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4062,Z7828,(R u1 Z414 1)⟩,⟨(R u20 Z1189 20),Z5100,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2181,Z6624,Z2181,Z2181⟩,⟨Z3068,Z7170,Z3068,Z3068⟩⟩,⟨⟨(R u108 Z601 108),Z4368,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R Z1468 u30 30),(R Z5399 u112 112),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2380,Z6784,Z2380,Z2380⟩,⟨(R u63 Z3247 63),Z7264,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3579,(R Z7529 u88 88),(R u1 Z45 1)⟩,⟨(R u96 (R u79 Z792 79) 96),(R Z4789 u100 100),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1923,Z5845,Z1923,Z1923⟩,⟨Z2645,Z6937,Z2645,Z2645⟩⟩,⟨⟨Z268,Z3831,Z7733,Z268⟩,⟨Z1075,Z4984,Z1075,Z1075⟩,⟨Z2083,Z6248,Z2083,Z2083⟩,⟨(R u49 Z2920 49),Z7080,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u26 Z471 26),Z4130,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R Z1286 u90 90),(R Z5156 u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u108 Z2284 108),Z6715,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u108 Z3111 108),Z7192,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4500 u112 112),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u94 Z1535 94),Z5417,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6811,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3269 63),Z7292,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3647,(R Z7561 u88 88),(R u65 Z116 65)⟩,⟨(R u20 Z924 20),Z4836,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u38 Z1940 38),Z5968,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R (R (R Z2698 u84 84) u100 100) u120 120),Z6979,(R (R (R Z2698 u84 84) u100 100) u120 120),(R (R (R Z2698 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u79 Z328 79),Z3876,Z7755,(R u79 Z328 79)⟩,⟨(R u94 Z1107 94),Z5034,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2131,(R Z6368 u88 88),Z2131,Z2131⟩,⟨(R u26 Z2980 26),Z7101,(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R Z509 u90 90),Z4268,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1362,Z5315,Z1362,Z1362⟩,⟨Z2328,Z6738,Z2328,Z2328⟩,⟨(R u127 Z3162 127),(R Z7211 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z692 u30 30),Z4632,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5493,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2528 113),Z6841,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3359,Z7341,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z163,Z3706,Z7594,Z163⟩,⟨(R u20 Z977 20),(R Z4899 u112 112),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2024,Z6080,Z2024,Z2024⟩,⟨(R u38 Z2767 38),Z7015,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨Z378,Z4004,Z7800,Z378⟩,⟨Z1151,Z5056,Z1151,Z1151⟩,⟨(R u108 Z2163 108),Z6536,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R Z3016 u90 90),Z7135,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z562,Z4320,Z562,Z562⟩,⟨(R u26 (R u20 Z1396 20) 26),Z5350,(R u26 (R u20 Z1396 20) 26),(R u26 (R u20 Z1396 20) 26)⟩,⟨Z2351,Z6757,Z2351,Z2351⟩,⟨Z3215,Z7231,Z3215,Z3215⟩⟩,⟨⟨(R u94 Z716 94),Z4688,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1765,(R Z5648 u112 112),Z1765,Z1765⟩,⟨(R u49 Z2544 49),Z6880,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3456,(R Z7409 u88 88),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3539,(R Z7498 u88 88),(R u65 Z30 65)⟩,⟨(R (R u79 Z757 79) u95 95),(R Z4747 u112 112),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1831,(R Z5773 u100 100),Z1831,Z1831⟩,⟨(R u49 Z2597 49),Z6909,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3765,Z7651,(R u65 Z232 65)⟩,⟨Z1031,Z4945,Z1031,Z1031⟩,⟨(R u38 Z2045 38),Z6196,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2865,Z7049,Z2865,Z2865⟩⟩,⟨⟨(R u65 Z437 65),(R Z4084 u100 100),Z7838,(R u65 Z437 65)⟩,⟨Z1198,(R Z5124 u120 120),Z1198,Z1198⟩,⟨Z2203,Z6660,Z2203,Z2203⟩,⟨Z3093,(R Z7174 u88 88),Z3093,Z3093⟩⟩,⟨⟨Z605,Z4444,Z605,Z605⟩,⟨(R u94 Z1478 94),(R Z5404 u112 112),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z6794 u88 88),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u127 Z3251 127),Z7270,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3594,(R Z7537 u88 88),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4794,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z1928 38),(R Z5851 u120 120),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u20 Z2656 20),(R Z6947 u88 88),(R u20 Z2656 20),(R u20 Z2656 20)⟩⟩,⟨⟨Z285,Z3858,Z7740,Z285⟩,⟨Z1080,Z4995,Z1080,Z1080⟩,⟨Z2096,Z6268,Z2096,Z2096⟩,⟨(R u113 Z2943 113),(R Z7085 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u26 Z476 26),(R Z4152 u100 100),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R u26 Z1292 26),(R Z5174 u112 112),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u108 (R Z2292 u100 100) 108),Z6721,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨Z3115,Z7196,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z646 79),(R Z4560 u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u96 (R u94 Z1542 94) 96),(R Z5444 u100 100),(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R Z2477 u44 44),Z6816,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z7310 u88 88),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3654,(R Z7565 u88 88),(R u65 Z127 65)⟩,⟨Z960,Z4847,Z960,Z960⟩,⟨(R u38 Z1944 38),Z6008,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u49 Z2719 49),Z6993,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3880,Z7764,(R u79 Z340 79)⟩,⟨Z1112,(R Z5038 u112 112),Z1112,Z1112⟩,⟨Z2136,(R Z6400 u88 88),Z2136,Z2136⟩,⟨Z2986,Z7106,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z518 15),Z4288,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1369,Z5321,Z1369,Z1369⟩,⟨Z2338,Z6744,Z2338,Z2338⟩,⟨Z3177,Z7215,Z3177,Z3177⟩⟩,⟨⟨(R Z696 u30 30),(R Z4640 u120 120),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5505 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2532 113),Z6849,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3399,Z7359,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3719,Z7611,(R Z189 u100 100)⟩,⟨(R u20 Z981 20),Z4905,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z2029,Z6100,Z2029,Z2029⟩,⟨(R (R Z2800 u102 102) u120 120),Z7023,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z386,Z4024,Z7805,Z386⟩,⟨Z1168,(R Z5078 u100 100),Z1168,Z1168⟩,⟨Z2167,Z6556,Z2167,Z2167⟩,⟨(R u63 Z3025 63),Z7144,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z579,Z4340,Z579,Z579⟩,⟨(R u20 Z1403 20),(R Z5360 u120 120),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u38 Z2357 38),Z6762,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u94 Z3219 94),Z7248,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u15 Z727 15),Z4704,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1788,(R Z5665 u100 100),Z1788,Z1788⟩,⟨(R u49 Z2549 49),Z6884,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3465,Z7417,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3521,Z7458,(R u65 Z19 65)⟩,⟨(R u15 Z741 15),(R Z4720 u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1813 u100 100),(R Z5690 u120 120),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2570 113),Z6893,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨Z194,Z3735,Z7627,Z194⟩,⟨(R u20 Z986 20),Z4914,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u38 Z2034 38),Z6132,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R (R Z2805 u102 102) u120 120),Z7036,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4038 u120 120),Z7815,(R Z400 u88 88)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z5084 u112 112),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u108 Z2174 108),Z6580,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3049 127),Z7155,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4354 u112 112),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u20 Z1414 20),(R (R Z5378 u100 100) u112 112),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u38 Z2362 38),Z6769,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3224,Z7254,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3566,(R Z7511 u88 88),(R u1 Z36 1)⟩,⟨(R u15 Z765 15),Z4753,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1871,(R (R Z5786 u100 100) u120 120),Z1871,Z1871⟩,⟨(R u113 Z2623 113),(R Z6918 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z247,Z3794,Z7670,Z247⟩,⟨Z1052,Z4950,Z1052,Z1052⟩,⟨Z2050,Z6220,Z2050,Z2050⟩,⟨Z2880,Z7055,Z2880,Z2880⟩⟩,⟨⟨(R u65 Z449 65),Z4100,Z7852,(R u65 Z449 65)⟩,⟨(R u26 Z1239 26),Z5136,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R u108 Z2219 108),Z6696,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u108 Z3100 108),Z7181,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u108 Z610 108),Z4464,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u94 Z1483 94),Z5410,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z6802 u88 88),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u127 Z3258 127),Z7279,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3632,(R Z7545 u88 88),(R u65 Z70 65)⟩,⟨(R u26 (R u20 Z875 20) 26),Z4801,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R u38 Z1933 38),(R Z5871 u112 112),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u20 Z2666 20),(R Z6956 u88 88),(R u20 Z2666 20),(R u20 Z2666 20)⟩⟩,⟨⟨(R Z297 u102 102),Z3863,Z7746,(R Z297 u102 102)⟩,⟨Z1089,(R Z5014 u100 100),Z1089,Z1089⟩,⟨Z2110,Z6292,Z2110,Z2110⟩,⟨(R u113 Z2955 113),(R Z7092 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z492,(R Z4176 u112 112),Z492,Z492⟩,⟨(R u26 Z1303 26),(R (R Z5187 u112 112) u120 120),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2302,Z6730,Z2302,Z2302⟩,⟨(R u63 Z3125 63),(R Z7202 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4576 u100 100) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5466 u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2516 49),Z6822,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3321,Z7322,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z141,Z3683,Z7576,Z141⟩,⟨Z969,(R Z4866 u100 100),Z969,Z969⟩,⟨Z2001,Z6032,Z2001,Z2001⟩,⟨(R u113 Z2738 113),Z7000,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z353,Z3886,Z7773,Z353⟩,⟨(R Z1125 u88 88),Z5049,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2145,Z6447,Z2145,Z2145⟩,⟨Z3003,Z7115,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z544 79),(R Z4302 u120 120),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1381,Z5340,Z1381,Z1381⟩,⟨Z2343,Z6749,Z2343,Z2343⟩,⟨(R Z3201 u30 30),Z7221,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z706,(R Z4660 u112 112),Z706,Z706⟩,⟨Z1736,Z5596,Z1736,Z1736⟩,⟨(R u113 Z2537 113),Z6862,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3436,Z7394,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3528,Z7472,(R u65 Z23 65)⟩,⟨(R u79 Z746 79),Z4732,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1819,(R Z5706 u120 120),Z1819,Z1819⟩,⟨(R u113 Z2574 113),Z6901,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3758,Z7632,(R u1 Z206 1)⟩,⟨(R u20 Z990 20),(R Z4918 u120 120),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2038,Z6156,Z2038,Z2038⟩,⟨(R u63 Z2826 63),Z7040,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z405 u88 88),Z4052,Z7820,(R Z405 u88 88)⟩,⟨Z1185,(R Z5092 u100 100),Z1185,Z1185⟩,⟨(R u108 Z2178 108),Z6604,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3057 127),Z7167,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u108 Z595 108),Z4362,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u96 Z1439 96),Z5390,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u38 Z2366 38),Z6778,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3237 63),Z7258,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3575,(R Z7525 u88 88),(R u1 Z41 1)⟩,⟨(R u96 (R u79 Z787 79) 96),Z4784,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R Z1919 u102 102),(R Z5835 u120 120),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2634 113),Z6930,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u38 Z262 38),Z3828,Z7685,(R u38 Z262 38)⟩,⟨Z1071,(R Z4962 u112 112),Z1071,Z1071⟩,⟨(R (R (R Z2080 u102 102) u112 112) u120 120),Z6236,(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120)⟩,⟨Z2884,Z7065,Z2884,Z2884⟩⟩,⟨⟨Z459,Z4116,Z459,Z459⟩,⟨(R Z1282 u90 90),(R (R Z5153 u100 100) u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 Z2271 108),Z6712,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u108 Z3107 108),(R Z7188 u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z621 15),Z4488,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u96 (R u94 Z1529 94) 96),(R Z5414 u112 112),(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6806,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3265 63),Z7289,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3641,(R Z7550 u88 88),(R u1 Z92 1)⟩,⟨(R Z915 u90 90),Z4811,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u38 Z1937 38),Z5918,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R (R Z2695 u84 84) u120 120),Z6970,(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩⟩,⟨⟨(R u15 Z308 15),Z3873,Z7751,(R u15 Z308 15)⟩,⟨(R Z1098 u30 30),Z5029,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2116,Z6340,Z2116,Z2116⟩,⟨(R u26 Z2969 26),Z7097,(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R Z506 u90 90),Z4254,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R (R u26 Z1311 26) u30 30),(R Z5191 u120 120),(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨Z2319,(R Z6734 u88 88),Z2319,Z2319⟩,⟨(R u63 Z3140 63),(R Z7207 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z671,(R Z4588 u100 100),Z671,Z671⟩,⟨Z1659,(R Z5472 u100 100),Z1659,Z1659⟩,⟨(R u113 Z2525 113),Z6827,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3335,Z7333,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z159,Z3699,Z7590,Z159⟩,⟨(R u20 Z974 20),(R Z4885 u112 112),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2007,Z6068,Z2007,Z2007⟩,⟨(R u113 Z2745 113),Z7012,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z375,Z3980,Z7794,Z375⟩,⟨Z1135,(R Z5053 u112 112),Z1135,Z1135⟩,⟨Z2155,Z6472,Z2155,Z2155⟩,⟨(R Z3013 u90 90),Z7129,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z555 79),Z4308,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1392 u95 95),Z5347,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2348,Z6754,Z2348,Z2348⟩,⟨Z3211,Z7226,Z3211,Z3211⟩⟩,⟨⟨Z712,Z4676,Z712,Z712⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5615 u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2541,Z6868,Z2541,Z2541⟩,⟨Z3451,(R Z7402 u88 88),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3534,(R Z7489 u88 88),(R u65 Z27 65)⟩,⟨(R u79 Z751 79),Z4739,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1825,(R (R Z5770 u100 100) u112 112),Z1825,Z1825⟩,⟨Z2593,Z6905,Z2593,Z2593⟩⟩,⟨⟨(R u65 Z225 65),Z3762,Z7646,(R u65 Z225 65)⟩,⟨(R u20 Z996 20),Z4939,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u38 Z2042 38),Z6168,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u127 Z2850 127),Z7045,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4064,Z7829,(R u1 Z415 1)⟩,⟨Z1192,Z5101,Z1192,Z1192⟩,⟨Z2182,Z6640,Z2182,Z2182⟩,⟨Z3071,Z7171,Z3071,Z3071⟩⟩,⟨⟨Z602,Z4424,Z602,Z602⟩,⟨(R Z1469 u30 30),(R Z5400 u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2381,Z6790,Z2381,Z2381⟩,⟨(R u127 Z3248 127),Z7265,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3589,(R Z7530 u88 88),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4791,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1925 38),Z5846,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2647,Z6939,Z2647,Z2647⟩⟩,⟨⟨Z275,Z3832,Z7734,Z275⟩,⟨Z1076,(R Z4988 u120 120),Z1076,Z1076⟩,⟨Z2084,Z6256,Z2084,Z2084⟩,⟨(R u49 Z2921 49),Z7081,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z472,Z4132,Z472,Z472⟩,⟨Z1287,(R Z5168 u112 112),Z1287,Z1287⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),Z6716,(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨Z3112,Z7193,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z634 15),(R Z4504 u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u94 Z1536 94),Z5436,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6812,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3270 63),(R Z7293 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3649,(R Z7562 u88 88),(R u65 Z117 65)⟩,⟨(R u20 Z925 20),(R Z4839 u100 100),(R u20 Z925 20),(R u20 Z925 20)⟩,⟨(R u38 Z1941 38),Z5992,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R (R (R Z2699 u84 84) u100 100) u120 120),Z6980,(R (R (R Z2699 u84 84) u100 100) u120 120),(R (R (R Z2699 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u79 Z331 79),Z3877,Z7757,(R u79 Z331 79)⟩,⟨Z1108,Z5035,Z1108,Z1108⟩,⟨Z2133,(R Z6376 u88 88),Z2133,Z2133⟩,⟨(R u26 Z2981 26),Z7103,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4276 u100 100),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1363,(R Z5317 u100 100),Z1363,Z1363⟩,⟨Z2329,Z6739,Z2329,Z2329⟩,⟨(R u127 Z3164 127),(R Z7212 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z693,(R Z4634 u112 112),Z693,Z693⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5496 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2529 113),Z6845,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3372,Z7354,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z172,Z3710,Z7596,Z172⟩,⟨(R u20 Z978 20),(R Z4900 u112 112),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2025,Z6088,Z2025,Z2025⟩,⟨Z2768,Z7018,Z2768,Z2768⟩⟩,⟨⟨Z379,(R Z4012 u100 100),Z7801,Z379⟩,⟨Z1153,Z5073,Z1153,Z1153⟩,⟨(R u108 Z2164 108),Z6540,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z3017 u90 90),Z7136,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z565,Z4322,Z565,Z565⟩,⟨(R u26 Z1397 26),Z5351,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2352,Z6758,Z2352,Z2352⟩,⟨(R u94 Z3216 94),Z7235,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u94 Z717 94),Z4692,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1770,(R Z5650 u120 120),Z1770,Z1770⟩,⟨(R u49 Z2545 49),Z6881,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3458,Z7411,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3540,(R Z7499 u88 88),(R u65 Z31 65)⟩,⟨(R u15 Z759 15),(R Z4748 u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1834,(R (R Z5779 u100 100) u112 112),Z1834,Z1834⟩,⟨(R u49 Z2598 49),Z6910,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3767,Z7653,(R u65 Z233 65)⟩,⟨Z1032,Z4946,Z1032,Z1032⟩,⟨(R u38 Z2046 38),Z6200,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2871,Z7050,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z440 65),Z4092,Z7839,(R u65 Z440 65)⟩,⟨(R u20 Z1201 20),Z5125,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R Z2212 u44 44),Z6664,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3094 u44 44),Z7175,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u108 Z606 108),Z4448,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u94 Z1479 94),(R Z5405 u120 120),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z6796 u88 88),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u127 Z3253 127),Z7271,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3595,(R Z7539 u88 88),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4795 u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1929 38),(R Z5864 u112 112),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u20 Z2657 20),(R Z6949 u88 88),(R u20 Z2657 20),(R u20 Z2657 20)⟩⟩,⟨⟨Z287,Z3859,Z7741,Z287⟩,⟨Z1082,(R Z4998 u112 112),Z1082,Z1082⟩,⟨Z2104,Z6272,Z2104,Z2104⟩,⟨(R u113 Z2946 113),(R Z7087 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u26 Z478 26),Z4160,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1296 26),(R Z5175 u120 120),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u112 112),Z6722,(R (R u108 (R Z2293 u100 100) 108) u112 112),(R (R u108 (R Z2293 u100 100) 108) u112 112)⟩,⟨(R u108 Z3116 108),Z7198,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4561 u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u94 Z1546 94),Z5447,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2478,Z6817,Z2478,Z2478⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z7313 u88 88),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3656,(R Z7566 u88 88),(R u65 Z128 65)⟩,⟨(R Z964 u84 84),Z4848,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1977,Z6016,Z1977,Z1977⟩,⟨(R u113 Z2727 113),Z6994,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3881,Z7765,(R u79 Z341 79)⟩,⟨(R u94 Z1119 94),(R Z5039 u120 120),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2141,Z6412,Z2141,Z2141⟩,⟨Z2992,Z7108,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z519 15),Z4292,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1370,(R Z5323 u112 112),Z1370,Z1370⟩,⟨Z2339,Z6745,Z2339,Z2339⟩,⟨Z3194,Z7217,Z3194,Z3194⟩⟩,⟨⟨(R Z697 u30 30),Z4644,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1712,(R Z5506 u120 120),Z1712,Z1712⟩,⟨(R u113 Z2533 113),Z6853,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3420,Z7361,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3721,Z7617,(R (R Z190 u84 84) u100 100)⟩,⟨(R u20 Z982 20),Z4906,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2030,Z6104,Z2030,Z2030⟩,⟨(R Z2801 u120 120),Z7031,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z390,Z4028,Z7807,Z390⟩,⟨Z1171,Z5080,Z1171,Z1171⟩,⟨Z2168,Z6560,Z2168,Z2168⟩,⟨(R u63 Z3031 63),Z7149,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z586,Z4342,Z586,Z586⟩,⟨Z1404,Z5361,Z1404,Z1404⟩,⟨Z2358,Z6763,Z2358,Z2358⟩,⟨Z3220,Z7249,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z728 15),Z4708,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1789,(R (R Z5668 u100 100) u112 112),Z1789,Z1789⟩,⟨(R u49 Z2550 49),Z6885,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3467,Z7419,Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3524,Z7459,(R u65 Z20 65)⟩,⟨(R u79 Z742 79),(R Z4724 u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1814 u100 100),(R (R Z5702 u112 112) u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2571 113),Z6898,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3738,Z7629,(R u1 Z195 1)⟩,⟨(R u20 Z987 20),Z4915,(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z2035,Z6136,Z2035,Z2035⟩,⟨Z2806,Z7037,Z2806,Z2806⟩⟩,⟨⟨Z401,(R Z4040 u120 120),Z7816,Z401⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5085 u120 120),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R u108 Z2175 108),Z6588,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3050 127),Z7156,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4356 u112 112),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u96 Z1426 96),(R (R Z5379 u100 100) u120 120),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u38 Z2363 38),Z6772,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3232 63),Z7255,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3569,(R Z7522 u88 88),(R u1 Z37 1)⟩,⟨(R u15 Z767 15),(R Z4758 u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1873 38),(R (R Z5787 u100 100) u120 120),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2624 113),Z6919,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u38 Z256 38),Z3823,Z7671,(R u38 Z256 38)⟩,⟨Z1057,Z4951,Z1057,Z1057⟩,⟨(R (R (R (R Z2077 u100 100) u102 102) u112 112) u120 120),Z6224,(R (R (R (R Z2077 u100 100) u102 102) u112 112) u120 120),(R (R (R (R Z2077 u100 100) u102 102) u112 112) u120 120)⟩,⟨Z2881,Z7056,Z2881,Z2881⟩⟩,⟨⟨(R u65 Z450 65),Z4104,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1273,Z5137,Z1273,Z1273⟩,⟨(R u108 Z2223 108),Z6700,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3101,Z7185,Z3101,Z3101⟩⟩,⟨⟨(R u108 Z611 108),Z4468,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1490,Z5411,Z1490,Z1490⟩,⟨Z2401,(R Z6803 u88 88),Z2401,Z2401⟩,⟨(R u127 Z3260 127),Z7282,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3633,(R Z7546 u88 88),(R u65 Z71 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4803 u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u38 Z1934 38),(R Z5872 u120 120),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u20 Z2667 20),(R Z6957 u88 88),(R u20 Z2667 20),(R u20 Z2667 20)⟩⟩,⟨⟨(R Z298 u102 102),Z3864,Z7747,(R Z298 u102 102)⟩,⟨Z1092,(R (R Z5017 u100 100) u112 112),Z1092,Z1092⟩,⟨Z2112,(R Z6296 u88 88),Z2112,Z2112⟩,⟨(R u113 Z2956 113),(R Z7093 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z496,(R Z4180 u120 120),Z496,Z496⟩,⟨(R u26 Z1304 26),(R Z5188 u112 112),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2312,Z6731,Z2312,Z2312⟩,⟨(R u63 Z3127 63),(R Z7203 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4578 u100 100) u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R (R Z5469 u100 100) u112 112),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨(R u49 Z2517 49),Z6823,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3324,Z7329,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z146,Z3684,Z7577,Z146⟩,⟨(R u20 Z971 20),(R Z4867 u100 100),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2002,Z6040,Z2002,Z2002⟩,⟨(R u113 Z2739 113),Z7006,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z365,Z3915,Z7779,Z365⟩,⟨Z1129,Z5050,Z1129,Z1129⟩,⟨Z2146,Z6448,Z2146,Z2146⟩,⟨Z3005,Z7116,Z3005,Z3005⟩⟩,⟨⟨(R u79 Z545 79),(R Z4303 u120 120),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1388 u95 95),(R Z5342 u100 100),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2344,(R Z6750 u88 88),Z2344,Z2344⟩,⟨(R Z3203 u30 30),Z7223,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u94 Z707 94),(R Z4664 u120 120),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1758,(R Z5610 u100 100),Z1758,Z1758⟩,⟨(R u113 Z2538 113),Z6863,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3437,Z7395,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3530,Z7478,(R u65 Z24 65)⟩,⟨(R u79 Z747 79),Z4733,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1821,(R Z5761 u100 100),Z1821,Z1821⟩,⟨(R u113 Z2575 113),Z6902,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3759,Z7643,(R u1 Z212 1)⟩,⟨(R u20 Z991 20),Z4919,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z2039,Z6160,Z2039,Z2039⟩,⟨(R u127 Z2846 127),Z7041,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z406,Z4058,Z7822,Z406⟩,⟨Z1186,Z5095,Z1186,Z1186⟩,⟨Z2179,Z6616,Z2179,Z2179⟩,⟨(R u127 Z3062 127),Z7168,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z599,Z4364,Z599,Z599⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5393 u112 112),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2367,(R Z6779 u88 88),Z2367,Z2367⟩,⟨(R u63 Z3238 63),Z7262,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3577,(R Z7527 u88 88),(R u1 Z42 1)⟩,⟨(R u79 Z789 79),Z4786,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1920 u102 102),Z5841,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2635 113),(R Z6932 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u38 Z263 38),Z3829,Z7686,(R u38 Z263 38)⟩,⟨Z1072,(R Z4963 u120 120),Z1072,Z1072⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R Z6240 u88 88),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨Z2885,Z7067,Z2885,Z2885⟩⟩,⟨⟨(R u26 Z462 26),Z4120,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R Z1283 u90 90),(R (R Z5154 u100 100) u120 120),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u108 Z2272 108),Z6713,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u108 Z3109 108),Z7189,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z622 15),Z4492,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u96 (R u94 Z1530 94) 96),(R Z5415 u120 120),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6808,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3266 63),Z7290,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3642,(R Z7551 u88 88),(R u1 Z104 1)⟩,⟨Z917,Z4812,Z917,Z917⟩,⟨(R u38 Z1938 38),Z5960,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R (R (R Z2696 u84 84) u100 100) u120 120),Z6972,(R (R (R Z2696 u84 84) u100 100) u120 120),(R (R (R Z2696 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u15 Z309 15),Z3874,Z7752,(R u15 Z309 15)⟩,⟨(R Z1101 u30 30),(R Z5032 u112 112),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2125,Z6344,Z2125,Z2125⟩,⟨Z2977,Z7098,Z2977,Z2977⟩⟩,⟨⟨Z507,Z4256,Z507,Z507⟩,⟨(R (R u26 Z1314 26) u30 30),Z5192,(R (R u26 Z1314 26) u30 30),(R (R u26 Z1314 26) u30 30)⟩,⟨Z2326,Z6735,Z2326,Z2326⟩,⟨(R u127 Z3153 127),(R Z7208 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z680,Z4624,Z680,Z680⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5491 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2526 113),Z6828,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3341,Z7336,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3703,Z7591,(R u20 Z160 20)⟩,⟨(R u20 Z975 20),(R Z4886 u120 120),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z2009,Z6072,Z2009,Z2009⟩,⟨Z2753,Z7013,Z2753,Z2753⟩⟩,⟨⟨Z376,Z3988,Z7795,Z376⟩,⟨Z1142,(R Z5054 u120 120),Z1142,Z1142⟩,⟨Z2156,Z6484,Z2156,Z2156⟩,⟨(R Z3014 u90 90),Z7130,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u79 Z556 79),Z4312,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1393 u95 95),(R Z5348 u112 112),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2349,Z6755,Z2349,Z2349⟩,⟨(R u94 Z3212 94),Z7228,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u94 Z714 94),(R Z4680 u112 112),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R Z1762 u100 100),(R Z5616 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2542 49),Z6871,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3452,(R Z7404 u88 88),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3536,(R Z7491 u88 88),(R u65 Z28 65)⟩,⟨(R u79 Z753 79),(R Z4741 u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1828,(R (R Z5771 u100 100) u120 120),Z1828,Z1828⟩,⟨Z2594,Z6907,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z226 65),Z3763,Z7649,(R u65 Z226 65)⟩,⟨Z1023,(R Z4942 u100 100),Z1023,Z1023⟩,⟨(R u38 Z2043 38),Z6172,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u127 Z2852 127),Z7046,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4072,Z7830,(R u1 Z426 1)⟩,⟨(R u20 Z1194 20),Z5115,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2187,Z6644,Z2187,Z2187⟩,⟨Z3086,Z7172,Z3086,Z3086⟩⟩,⟨⟨Z603,(R Z4432 u100 100),Z603,Z603⟩,⟨(R Z1470 u30 30),Z5401,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2384,Z6791,Z2384,Z2384⟩,⟨(R u127 Z3249 127),Z7268,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3591,(R Z7532 u88 88),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4792,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1926 38),(R (R Z5847 u112 112) u120 120),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2653,Z6943,Z2653,Z2653⟩⟩,⟨⟨Z276,Z3847,Z7738,Z276⟩,⟨Z1077,Z4990,Z1077,Z1077⟩,⟨Z2087,Z6260,Z2087,Z2087⟩,⟨(R u49 Z2932 49),(R Z7082 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u26 Z473 26),Z4140,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u26 Z1290 26),(R Z5169 u120 120),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R (R u108 (R Z2290 u100 100) 108) u112 112),(R Z6717 u88 88),(R (R u108 (R Z2290 u100 100) 108) u112 112),(R (R u108 (R Z2290 u100 100) 108) u112 112)⟩,⟨(R u108 Z3113 108),Z7194,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z643,Z4508,Z643,Z643⟩,⟨(R u96 (R u94 Z1540 94) 96),(R Z5439 u112 112),(R u96 (R u94 Z1540 94) 96),(R u96 (R u94 Z1540 94) 96)⟩,⟨(R Z2475 u44 44),Z6814,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3272 63),Z7305,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3651,(R Z7563 u88 88),(R u65 Z118 65)⟩,⟨(R u20 Z926 20),Z4842,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u38 Z1942 38),Z5996,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2700,Z6981,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z334 79),Z3878,Z7758,(R u79 Z334 79)⟩,⟨(R u94 Z1110 94),Z5036,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2134,(R Z6388 u88 88),Z2134,Z2134⟩,⟨(R u26 Z2983 26),Z7104,(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R Z511 u90 90),Z4284,(R Z511 u90 90),(R Z511 u90 90)⟩,⟨Z1364,Z5319,Z1364,Z1364⟩,⟨Z2330,Z6740,Z2330,Z2330⟩,⟨(R u127 Z3166 127),(R Z7213 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z694 u30 30),(R Z4636 u112 112),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5503 u112 112) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2530 113),Z6846,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3395,Z7355,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z178,Z3716,Z7604,Z178⟩,⟨(R u20 Z979 20),(R Z4901 u120 120),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2027,Z6092,Z2027,Z2027⟩,⟨(R u38 Z2769 38),Z7019,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨Z380,Z4018,Z7802,Z380⟩,⟨Z1154,Z5075,Z1154,Z1154⟩,⟨(R u108 Z2165 108),Z6544,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3018,Z7138,Z3018,Z3018⟩⟩,⟨⟨Z567,Z4324,Z567,Z567⟩,⟨(R u26 Z1398 26),Z5356,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u38 Z2353 38),Z6760,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3217,Z7236,Z3217,Z3217⟩⟩,⟨⟨Z719,(R Z4696 u112 112),Z719,Z719⟩,⟨Z1782,(R Z5651 u120 120),Z1782,Z1782⟩,⟨(R u49 Z2546 49),Z6882,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3460,Z7413,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3545,(R Z7500 u88 88),(R u65 Z32 65)⟩,⟨(R u15 Z760 15),Z4749,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1837,(R (R (R Z5783 u100 100) u112 112) u120 120),Z1837,Z1837⟩,⟨(R u49 Z2610 49),Z6914,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3769,Z7657,(R u65 Z237 65)⟩,⟨Z1046,Z4947,Z1046,Z1046⟩,⟨Z2047,Z6204,Z2047,Z2047⟩,⟨Z2872,Z7051,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z441 65),Z4095,Z7841,(R u65 Z441 65)⟩,⟨(R Z1206 u32 32),Z5126,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R Z2214 u44 44),Z6668,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3095 u44 44),Z7176,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u108 Z607 108),Z4452,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u94 Z1480 94),Z5406,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R Z2397 u112 112),(R Z6797 u88 88),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u127 Z3254 127),Z7275,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3596,(R Z7542 u88 88),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4796 u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1930 38),(R Z5867 u120 120),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2659,(R Z6951 u88 88),Z2659,Z2659⟩⟩,⟨⟨Z294,Z3860,Z7742,Z294⟩,⟨Z1083,(R Z4999 u120 120),Z1083,Z1083⟩,⟨Z2105,Z6280,Z2105,Z2105⟩,⟨(R u113 Z2947 113),(R Z7088 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z481,Z4164,Z481,Z481⟩,⟨(R u26 Z1297 26),Z5177,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R (R u108 (R Z2294 u100 100) 108) u112 112),Z6724,(R (R u108 (R Z2294 u100 100) 108) u112 112),(R (R u108 (R Z2294 u100 100) 108) u112 112)⟩,⟨(R u108 Z3117 108),Z7199,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4564 u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u94 (R Z1551 u90 90) 94),(R Z5450 u112 112),(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩,⟨(R Z2479 u44 44),Z6819,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3317,(R Z7317 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3658,Z7568,(R u65 Z129 65)⟩,⟨(R Z965 u84 84),(R Z4861 u100 100),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1978,Z6024,Z1978,Z1978⟩,⟨(R u113 Z2731 113),Z6997,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3882,Z7766,(R u79 Z343 79)⟩,⟨(R u94 Z1120 94),Z5040,(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨Z2142,Z6416,Z2142,Z2142⟩,⟨Z2994,Z7110,Z2994,Z2994⟩⟩,⟨⟨(R u15 Z531 15),Z4296,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1371,(R Z5324 u120 120),Z1371,Z1371⟩,⟨Z2340,Z6746,Z2340,Z2340⟩,⟨Z3198,Z7218,Z3198,Z3198⟩⟩,⟨⟨Z702,Z4648,Z702,Z702⟩,⟨(R u38 Z1723 38),(R Z5507 u120 120),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2534 113),Z6854,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3432,Z7374,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z3722,Z7619,(R (R Z191 u84 84) u100 100)⟩,⟨(R u20 Z983 20),Z4908,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u38 Z2031 38),Z6108,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R (R Z2802 u102 102) u120 120),Z7032,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨Z392,Z4032,Z7812,Z392⟩,⟨Z1174,Z5081,Z1174,Z1174⟩,⟨Z2169,Z6564,Z2169,Z2169⟩,⟨(R u63 Z3036 63),Z7150,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4346,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u26 (R u20 Z1408 20) 26),(R Z5374 u100 100),(R u26 (R u20 Z1408 20) 26),(R u26 (R u20 Z1408 20) 26)⟩,⟨(R u38 Z2359 38),(R Z6765 u88 88),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u94 Z3221 94),Z7250,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4710 u112 112) u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1791,(R (R Z5669 u100 100) u120 120),Z1791,Z1791⟩,⟨(R u49 Z2551 49),(R Z6887 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3508,Z7432,Z3508,Z3508⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3525,Z7467,(R u65 Z21 65)⟩,⟨(R u79 Z743 79),(R Z4726 u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1815 u100 100),(R Z5703 u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2572 113),Z6899,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3739,Z7630,(R u1 Z200 1)⟩,⟨(R u20 Z988 20),Z4916,(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z2036,Z6140,Z2036,Z2036⟩,⟨(R u63 Z2814 63),Z7038,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z403 u88 88),Z4044,Z7817,(R Z403 u88 88)⟩,⟨(R Z1181 u95 95),Z5086,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u108 Z2176 108),Z6596,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u127 Z3051 127),Z7157,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z593,(R Z4358 u120 120),Z593,Z593⟩,⟨(R u96 Z1427 96),(R Z5380 u100 100),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2364,Z6776,Z2364,Z2364⟩,⟨(R u63 Z3233 63),Z7256,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3572,(R Z7523 u88 88),(R u1 Z39 1)⟩,⟨(R u79 Z785 79),(R Z4765 u120 120),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1886,(R Z5788 u100 100),Z1886,Z1886⟩,⟨(R u113 Z2632 113),Z6920,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z259,Z3826,Z7672,Z259⟩,⟨Z1063,Z4959,Z1063,Z1063⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),Z6228,(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨Z2882,Z7058,Z2882,Z2882⟩⟩,⟨⟨(R u65 Z452 65),(R Z4108 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1274,(R Z5149 u100 100),Z1274,Z1274⟩,⟨(R u108 Z2224 108),Z6704,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3105 108),Z7186,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z612,(R Z4476 u100 100),Z612,Z612⟩,⟨(R Z1499 u95 95),(R (R Z5412 u112 112) u120 120),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6804 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7287,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3637,(R Z7548 u88 88),(R u1 Z89 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4809 u112 112),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u38 Z1935 38),Z5886,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2668,(R Z6958 u88 88),Z2668,Z2668⟩⟩,⟨⟨(R Z299 u102 102),Z3866,Z7748,(R Z299 u102 102)⟩,⟨Z1095,(R (R Z5018 u100 100) u120 120),Z1095,Z1095⟩,⟨Z2113,Z6312,Z2113,Z2113⟩,⟨(R u113 Z2958 113),(R Z7094 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z498,Z4184,Z498,Z498⟩,⟨(R u26 Z1308 26),(R Z5189 u112 112),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2315,Z6732,Z2315,Z2315⟩,⟨(R u63 Z3128 63),(R Z7205 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4580 u100 100) u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u96 (R u94 Z1645 94) 96),(R (R Z5470 u100 100) u120 120),(R u96 (R u94 Z1645 94) 96),(R u96 (R u94 Z1645 94) 96)⟩,⟨(R u49 Z2518 49),Z6825,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3325,Z7330,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3686,Z7588,(R u20 Z149 20)⟩,⟨(R u20 Z972 20),(R Z4879 u112 112),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z2004,(R Z6048 u88 88),Z2004,Z2004⟩,⟨(R u113 Z2743 113),Z7007,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z369,Z3966,Z7781,Z369⟩,⟨Z1130,(R (R Z5051 u112 112) u120 120),Z1130,Z1130⟩,⟨Z2153,Z6456,Z2153,Z2153⟩,⟨Z3008,Z7117,Z3008,Z3008⟩⟩,⟨⟨(R u79 Z550 79),(R Z4304 u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1389 u95 95),Z5345,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2345,Z6751,Z2345,Z2345⟩,⟨Z3209,Z7224,Z3209,Z3209⟩⟩,⟨⟨(R u94 Z709 94),Z4668,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5613 u100 100) u112 112),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2539 113),Z6866,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3439,Z7396,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3531,Z7485,(R u65 Z25 65)⟩,⟨(R u79 Z748 79),Z4735,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1822,(R (R Z5764 u100 100) u112 112),Z1822,Z1822⟩,⟨(R u113 Z2576 113),(R Z6903 u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3760,Z7644,(R u1 Z213 1)⟩,⟨(R u20 Z992 20),Z4920,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z2040,Z6164,Z2040,Z2040⟩,⟨(R u127 Z2847 127),Z7043,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4060,Z7827,(R u1 Z411 1)⟩,⟨(R u20 Z1188 20),(R Z5099 u120 120),(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨Z2180,Z6620,Z2180,Z2180⟩,⟨(R u127 Z3063 127),Z7169,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u108 Z600 108),Z4366,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1447,(R Z5394 u120 120),Z1447,Z1447⟩,⟨(R u38 Z2368 38),Z6783,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3241 63),Z7263,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3578,(R Z7528 u88 88),(R u1 Z44 1)⟩,⟨(R u96 (R u79 Z790 79) 96),Z4787,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R Z1922 u102 102),(R Z5843 u112 112),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2636 113),Z6936,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u38 Z267 38),Z3830,Z7687,(R u38 Z267 38)⟩,⟨Z1074,(R Z4981 u100 100),Z1074,Z1074⟩,⟨(R (R (R (R Z2082 u100 100) u102 102) u112 112) u120 120),Z6244,(R (R (R (R Z2082 u100 100) u102 102) u112 112) u120 120),(R (R (R (R Z2082 u100 100) u102 102) u112 112) u120 120)⟩,⟨Z2912,Z7069,Z2912,Z2912⟩⟩,⟨⟨(R u26 Z465 26),Z4128,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R Z1285 u90 90),(R Z5155 u100 100),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u108 Z2278 108),Z6714,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3110,Z7190,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z630 15),Z4496,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u94 Z1534 94),(R Z5416 u120 120),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6810,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3267 63),Z7291,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3644,(R Z7556 u88 88),(R u65 Z115 65)⟩,⟨(R u20 Z922 20),(R Z4835 u120 120),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u38 Z1939 38),Z5964,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6974,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨(R u15 Z320 15),Z3875,Z7753,(R u15 Z320 15)⟩,⟨(R Z1102 u30 30),(R Z5033 u120 120),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2130,(R Z6364 u88 88),Z2130,Z2130⟩,⟨(R u26 Z2978 26),Z7100,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R Z508 u90 90),Z4264,(R Z508 u90 90),(R Z508 u90 90)⟩,⟨Z1341,Z5314,Z1341,Z1341⟩,⟨Z2327,Z6736,Z2327,Z2327⟩,⟨(R u127 Z3154 127),(R Z7209 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z689,Z4628,Z689,Z689⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5492,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2527 113),Z6839,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3352,Z7340,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3704,Z7593,(R u20 Z161 20)⟩,⟨(R u20 Z976 20),(R (R Z4898 u112 112) u120 120),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2022,Z6076,Z2022,Z2022⟩,⟨(R u38 Z2761 38),Z7014,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨Z377,Z4000,Z7799,Z377⟩,⟨Z1150,(R Z5055 u120 120),Z1150,Z1150⟩,⟨(R Z2157 u44 44),Z6488,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z3015 u90 90),Z7134,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z557 79),Z4318,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1394,(R Z5349 u120 120),Z1394,Z1394⟩,⟨(R u38 Z2350 38),Z6756,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u94 Z3213 94),Z7230,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z715,(R Z4684 u120 120),Z715,Z715⟩,⟨(R Z1763 u102 102),(R (R Z5647 u112 112) u120 120),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2543 49),Z6878,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3454,(R Z7408 u88 88),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3538,(R Z7494 u88 88),(R u65 Z29 65)⟩,⟨(R u79 Z755 79),Z4744,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1830,(R Z5772 u100 100),Z1830,Z1830⟩,⟨(R u49 Z2596 49),Z6908,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3764,Z7650,(R u65 Z227 65)⟩,⟨Z1025,Z4944,Z1025,Z1025⟩,⟨(R u38 Z2044 38),Z6184,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R Z2855 u120 120),Z7047,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4076,Z7831,(R u65 Z434 65)⟩,⟨(R u20 Z1195 20),(R Z5117 u100 100),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2189,Z6648,Z2189,Z2189⟩,⟨(R Z3092 u44 44),Z7173,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u108 Z604 108),Z4440,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z1471 u30 30),Z5402,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2393,(R Z6793 u88 88),Z2393,Z2393⟩,⟨(R u127 Z3250 127),Z7269,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3593,(R Z7536 u88 88),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4793,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1927 38),(R Z5850 u120 120),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u20 Z2654 20),Z6944,(R u20 Z2654 20),(R u20 Z2654 20)⟩⟩,⟨⟨Z284,Z3854,Z7739,Z284⟩,⟨Z1079,(R Z4992 u100 100),Z1079,Z1079⟩,⟨Z2095,Z6264,Z2095,Z2095⟩,⟨(R u113 Z2940 113),(R Z7083 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u26 Z475 26),Z4144,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1291 26),Z5173,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R (R u108 Z2291 108) u112 112),Z6719,(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,⟨(R u108 Z3114 108),Z7195,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z645 79),Z4512,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u96 (R u94 Z1541 94) 96),(R Z5440 u120 120),(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨(R Z2476 u44 44),Z6815,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3291 127),(R Z7308 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3652,(R Z7564 u88 88),(R u65 Z126 65)⟩,⟨(R u20 Z927 20),(R Z4846 u120 120),(R u20 Z927 20),(R u20 Z927 20)⟩,⟨(R u38 Z1943 38),Z6004,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u49 Z2707 49),Z6992,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3879,Z7763,(R u79 Z335 79)⟩,⟨(R u94 Z1111 94),Z5037,(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨Z2135,(R Z6392 u88 88),Z2135,Z2135⟩,⟨(R u26 Z2984 26),Z7105,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z512,Z4286,Z512,Z512⟩,⟨Z1366,Z5320,Z1366,Z1366⟩,⟨Z2331,Z6741,Z2331,Z2331⟩,⟨Z3175,(R Z7214 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R Z695 u30 30),(R Z4638 u120 120),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5504 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2531 113),Z6847,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3397,Z7356,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3718,Z7609,(R Z188 u84 84)⟩,⟨(R u20 Z980 20),(R Z4902 u120 120),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2028,Z6096,Z2028,Z2028⟩,⟨(R u38 Z2773 38),Z7020,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨Z383,Z4020,Z7804,Z383⟩,⟨Z1167,Z5076,Z1167,Z1167⟩,⟨(R u108 Z2166 108),Z6548,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u63 Z3024 63),Z7142,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z576,(R Z4332 u100 100),Z576,Z576⟩,⟨(R u20 Z1402 20),(R Z5359 u112 112),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u38 Z2356 38),Z6761,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u94 Z3218 94),Z7237,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4700 u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1783,Z5652,Z1783,Z1783⟩,⟨(R u49 Z2547 49),Z6883,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3463,Z7415,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3563,(R Z7505 u88 88),(R u65 Z34 65)⟩,⟨(R u15 Z762 15),Z4750,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1843 u44 44),(R (R Z5784 u100 100) u112 112),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2621 113),Z6915,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3773,Z7665,(R u65 Z238 65)⟩,⟨Z1048,(R Z4948 u112 112),Z1048,Z1048⟩,⟨Z2048,Z6208,Z2048,Z2048⟩,⟨Z2875,Z7052,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z446 65),Z4096,Z7850,(R u65 Z446 65)⟩,⟨Z1235,(R Z5128 u100 100),Z1235,Z1235⟩,⟨(R u108 Z2217 108),Z6672,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3096 u44 44),Z7178,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z608,(R Z4456 u112 112),Z608,Z608⟩,⟨(R u94 Z1481 94),(R Z5408 u112 112),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6798 u88 88),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3255 127),Z7276,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3613,(R Z7543 u88 88),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4797,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1931 38),(R (R Z5869 u112 112) u120 120),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2664,(R Z6952 u88 88),Z2664,Z2664⟩⟩,⟨⟨(R Z295 u102 102),Z3861,Z7744,(R Z295 u102 102)⟩,⟨Z1086,Z5000,Z1086,Z1086⟩,⟨Z2107,Z6284,Z2107,Z2107⟩,⟨(R u113 Z2952 113),(R Z7089 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z486,Z4168,Z486,Z486⟩,⟨(R u26 Z1298 26),(R Z5183 u112 112),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2295,Z6728,Z2295,Z2295⟩,⟨Z3119,Z7200,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z656 79),(R Z4568 u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5451 u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2509 49),Z6820,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3318,(R Z7318 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3680,Z7571,(R u65 Z130 65)⟩,⟨(R Z966 u84 84),(R (R Z4864 u100 100) u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1989,Z6025,Z1989,Z1989⟩,⟨(R u113 Z2732 113),Z6998,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3884,Z7767,(R u79 Z344 79)⟩,⟨Z1121,Z5041,Z1121,Z1121⟩,⟨Z2143,Z6440,Z2143,Z2143⟩,⟨Z2997,Z7111,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z539 79),(R Z4298 u112 112),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1375,Z5325,Z1375,Z1375⟩,⟨Z2341,Z6747,Z2341,Z2341⟩,⟨(R Z3199 u30 30),Z7219,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u94 Z703 94),Z4652,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u38 Z1729 38),Z5508,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u113 Z2535 113),Z6855,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3433,Z7380,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z3724,Z7620,(R (R Z192 u84 84) u100 100)⟩,⟨(R u20 Z984 20),Z4909,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u38 Z2032 38),(R Z6116 u88 88),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R (R Z2803 u102 102) u120 120),Z7034,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨Z394,(R Z4034 u112 112),Z7813,Z394⟩,⟨(R (R Z1176 u88 88) u95 95),Z5082,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2172,Z6568,Z2172,Z2172⟩,⟨(R u63 Z3037 63),Z7151,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4348,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u26 (R u20 Z1409 20) 26),(R Z5375 u100 100),(R u26 (R u20 Z1409 20) 26),(R u26 (R u20 Z1409 20) 26)⟩,⟨Z2360,Z6766,Z2360,Z2360⟩,⟨(R u94 Z3222 94),Z7251,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4712 u112 112) u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1809,(R Z5670 u100 100),Z1809,Z1809⟩,⟨(R u113 Z2568 113),Z6889,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3510,Z7444,Z3510,Z3510⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32260 ok32260)
