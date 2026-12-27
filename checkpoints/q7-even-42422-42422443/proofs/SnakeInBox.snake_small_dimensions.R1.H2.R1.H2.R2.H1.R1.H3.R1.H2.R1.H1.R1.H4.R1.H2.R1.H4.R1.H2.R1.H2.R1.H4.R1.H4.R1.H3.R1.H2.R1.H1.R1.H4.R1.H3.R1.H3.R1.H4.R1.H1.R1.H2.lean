import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s27878 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2953117731) (lf 57349) (lf 57349)) (node (lf 102816082649227) (lf 1080981565829988380) (lf 102816082649227) (lf 102816082649227)) (node (lf 12765696388745191309338) (lf 81367081844744) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 17249050869) (lf 801732000116785190) (lf 17249050869) (lf 17249050869))) (node (node (lf 1946263563) (lf 981886984287633466) (lf 1946263563) (lf 1946263563)) (node (lf 1089973376620322978) (lf 1116992771199516716) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1990851) (lf 666609715228344332) (lf 1990851) (lf 1990851)) (node (lf 3326229) (lf 97861233049650) (lf 3326229) (lf 3326229))) (node (node (lf 83572884127876) (lf 1116971880478474256) (lf 83572884127876) (lf 83572884127876)) (node (lf 1564859) (lf 122607492284424) (lf 1564859) (lf 1564859)) (node (lf 131957302051044) (lf 9003001976861882023948) (lf 131957302051044) (lf 131957302051044)) (lf 3211591)) (node (node (lf 1564833) (lf 7822203197156533583896) (lf 1564833) (lf 1564833)) (node (lf 63227757764691) (lf 1062972119015325738) (lf 63227757764691) (lf 63227757764691)) (node (lf 136905641205973) (lf 9002956945263654748180) (lf 136905641205973) (lf 136905641205973)) (lf 89619861569552))) (node (node (node (lf 1089541) (lf 136352529055784) (lf 1089541) (lf 1089541)) (node (lf 11068532857727317475340) (lf 819750793317302312) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6241869909) (lf 1062939679260966920) (lf 6241869909) (lf 6241869909)) (node (lf 2105595) (lf 93465468076074) (lf 2105595) (lf 2105595))) (node (node (lf 5301739535) (lf 1080977173353726030) (lf 5301739535) (lf 5301739535)) (node (lf 11437512784544503480342) (lf 963886874261880876) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15906676901) (lf 828753600296828940) (lf 15906676901) (lf 15906676901)) (node (lf 3178789) (lf 120958627840068) (lf 3178789) (lf 3178789))) (node (node (lf 7896026202252887867526) (lf 7822203192758487072784) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1663171) (lf 122607895674892) (lf 1663171) (lf 1663171)) (node (lf 16040911055) (lf 747678905225494548) (lf 16040911055) (lf 16040911055)) (lf 3539287)) (node (node (lf 270361) (lf 9298086838244058185752) (lf 270361) (lf 270361)) (node (lf 8929206034056095482002) (lf 1062972119552196658) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130775) (lf 765702103586127908) (lf 16712130775) (lf 16712130775)) (lf 981874338628845584))) (node (node (node (lf 1543577607) (lf 131948911886371) (lf 1543577607) (lf 1543577607)) (node (lf 1071961176664227982) (lf 954868679756480552) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 139103053766869) (lf 129749620228104) (lf 139103053766869) (lf 139103053766869)) (node (lf 1056893) (lf 12348588080) (lf 1056893) (lf 1056893))) (node (node (lf 10035172900632860393480) (lf 1135043458626453624) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 106115288719513) (lf 9150449847353957941294) (lf 106115288719513) (lf 106115288719513)) (node (lf 13282160193960349040680) (lf 909804095509233676) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3506479) (lf 1062960569982206020) (lf 3506479) (lf 3506479))) (node (node (lf 12416458905) (lf 9298239956233342550032) (lf 12416458905) (lf 12416458905)) (node (lf 1053962173398212802) (lf 1004413777510744084) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 17248952557) (lf 945837291111579668) (lf 17248952557) (lf 17248952557)) (lf 3178857)) (node (node (lf 1351717) (lf 116553870016540) (lf 1351717) (lf 1351717)) (node (lf 134705007206611) (lf 134155384815684) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712130745) (lf 8707664933691781955620) (lf 16712130745) (lf 16712130745)) (lf 878301993096364056))) (node (node (node (lf 2885787659) (lf 1116988376039227438) (lf 2885787659) (lf 2885787659)) (node (lf 62126769446957) (lf 1135039055815114792) (lf 62126769446957) (lf 62126769446957)) (node (lf 942183) (lf 990902974870536200) (lf 942183) (lf 942183)) (node (lf 3187075) (lf 129749620408368) (lf 3187075) (lf 3187075))) (node (node (lf 14161191059) (lf 864770297587531792) (lf 14161191059) (lf 14161191059)) (node (lf 12550758555) (lf 8855401031261475225664) (lf 12550758555) (lf 12550758555)) (node (lf 15772246187) (lf 1098979473544347660) (lf 15772246187) (lf 15772246187)) (node (lf 3506491) (lf 8707854105766852788298) (lf 3506491) (lf 3506491))) (node (node (lf 10477894764999764770828) (lf 981868287690604568) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1495254454881517580) (lf 1062972118612672548) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 9224480056519836713138) (lf 990893083024130068) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3539321)) (node (node (lf 1035927981061849222) (lf 837765192095219740) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16711868629) (lf 1099000919389798492) (lf 16711868629) (lf 16711868629)) (node (lf 16846250171) (lf 8707773020082839044132) (lf 16846250171) (lf 16846250171)) (lf 107214061027356)))) (node (node (node (node (lf 1204357) (lf 95660598951971) (lf 1204357) (lf 1204357)) (node (lf 1053944578863022218) (lf 1135039055815114780) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 121510733373595) (lf 945837291111350280) (lf 121510733373595) (lf 121510733373595)) (node (lf 139104664527069) (lf 1062950678270148646) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 3020005381) (lf 1135009371618508858) (lf 3020005381) (lf 3020005381)) (node (lf 3422855189) (lf 1080966172666970156) (lf 3422855189) (lf 3422855189)) (node (lf 1876069) (lf 6125057699778824273932) (lf 1876069) (lf 1876069)) (node (lf 3473689) (lf 1098976173398458418) (lf 3473689) (lf 3473689))) (node (node (lf 116558232961156) (lf 837748699420786704) (lf 116558232961156) (lf 116558232961156)) (node (lf 1441187619047604256) (lf 122609103093768) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1957999) (lf 6125057704176870785044) (lf 1957999) (lf 1957999)) (lf 3391821)) (node (node (lf 1826971) (lf 7822239225953552613400) (lf 1826971) (lf 1826971)) (node (lf 63227757748243) (lf 14965833776) (lf 63227757748243) (lf 63227757748243)) (node (lf 1135043461982863572) (lf 1062930883168501780) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 79169333821456))) (node (node (node (lf 4630585349) (lf 100066497314860) (lf 4630585349) (lf 4630585349)) (node (lf 25841409253391) (lf 954858784151683112) (lf 25841409253391) (lf 25841409253391)) (node (lf 6241869853) (lf 101166210138120) (lf 6241869853) (lf 6241869853)) (node (lf 2056439) (lf 101166478819370) (lf 2056439) (lf 2056439))) (node (node (lf 9731956875) (lf 1117009268907638868) (lf 9731956875) (lf 9731956875)) (node (lf 101717107859607) (lf 1135023662652096556) (lf 101717107859607) (lf 101717107859607)) (node (lf 7986815079) (lf 765688905688498188) (lf 7986815079) (lf 7986815079)) (node (lf 3162407) (lf 129754720993350) (lf 3162407) (lf 3162407))) (node (node (lf 10330320810210796666888) (lf 8855256889685120040976) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 56630687948871) (lf 1004418175020449804) (lf 56630687948871) (lf 56630687948871)) (node (lf 1974385) (lf 747678908983590932) (lf 1974385) (lf 1974385)) (lf 3318163)) (node (node (lf 10805780625) (lf 9150539907251877609496) (lf 10805780625) (lf 10805780625)) (node (lf 51132995624981) (lf 122609103994954) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577650871) (lf 101166076002340) (lf 16577650871) (lf 16577650871)) (lf 1134996725959720976))) (node (node (node (lf 11208351879) (lf 136352529055788) (lf 11208351879) (lf 11208351879)) (node (lf 26941189365777) (lf 1116998268757737512) (lf 26941189365777) (lf 26941189365777)) (node (lf 16913244378) (lf 1062947375842476040) (lf 16913244378) (lf 16913244378)) (node (lf 8658034753) (lf 12348882992) (lf 8658034753) (lf 8658034753))) (node (node (lf 10035244966473436856328) (lf 6420151563962208682000) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 136352328261814) (lf 9298239972726016966702) (lf 136352328261814) (lf 136352328261814)) (node (lf 1925227) (lf 1062926485121531916) (lf 1925227) (lf 1925227)) (node (lf 3391797) (lf 1062970465587003460) (lf 3391797) (lf 3391797))) (node (node (lf 1946378251) (lf 783709901133414424) (lf 1946378251) (lf 1946378251)) (node (lf 8634058124478159274122) (lf 1062972117538930708) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679219) (lf 1098959680723877908) (lf 7852679219) (lf 7852679219)) (lf 3285391)) (node (node (lf 11074289796) (lf 136347495235612) (lf 11074289796) (lf 11074289796)) (node (lf 14832803989) (lf 129757338239046) (lf 14832803989) (lf 14832803989)) (node (lf 17249018041) (lf 1062950678135930916) (lf 17249018041) (lf 17249018041)) (lf 963877532842246168))) (node (node (node (lf 9597722763) (lf 878304194132918326) (lf 9597722763) (lf 9597722763)) (node (lf 62125695639569) (lf 864786790262095916) (lf 62125695639569) (lf 62125695639569)) (node (lf 1892581) (lf 120953259130888) (lf 1892581) (lf 1892581)) (node (lf 3293443) (lf 1062960569982206000) (lf 3293443) (lf 3293443))) (node (node (lf 14161240211) (lf 1116971880478375952) (lf 14161240211) (lf 14161240211)) (node (lf 9224227823600260169882) (lf 9150548947436481200212) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68726792478765) (lf 1062926485121695756) (lf 68726792478765) (lf 68726792478765)) (node (lf 3408193) (lf 9003074068540780544074) (lf 3408193) (lf 3408193))) (node (node (lf 10478164980977407000588) (lf 783709901133545496) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1504262753983479822) (lf 122607895887910) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 68727597867093) (lf 909808493555908628) (lf 68727597867093) (lf 68727597867093)) (lf 3391869)) (node (node (lf 57727112241189) (lf 1080959575597105180) (lf 57727112241189) (lf 57727112241189)) (node (lf 16711868569) (lf 666609712007053320) (lf 16711868569) (lf 16711868569)) (node (lf 114852675792889672658419804) (lf 8707854084876131860516) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 105564055535644)))) (node (node (node (node (lf 1204359) (lf 100066497314856) (lf 1204359) (lf 1204359)) (node (lf 24741897609229) (lf 105557411594280) (lf 24741897609229) (lf 24741897609229)) (node (lf 9224371956933029675162) (lf 747687700647411720) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445872513900345131228) (lf 9002956955159259398182) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 79174300680324) (lf 963877535526600768) (lf 79174300680324) (lf 79174300680324)) (node (lf 169328146415636) (lf 963875879145439276) (lf 169328146415636) (lf 169328146415636)) (node (lf 7047258149) (lf 828752500785184780) (lf 7047258149) (lf 7047258149)) (node (lf 3440925) (lf 9002956961756329164850) (lf 3440925) (lf 3440925))) (node (node (lf 1677910023) (lf 963849490866208784) (lf 1677910023) (lf 1677910023)) (node (lf 12953526433) (lf 129757338238984) (lf 12953526433) (lf 12953526433)) (node (lf 7584210991) (lf 738671707312914452) (lf 7584210991) (lf 7584210991)) (lf 3457359)) (node (node (lf 8191210140627507527822) (lf 7600923333064909127704) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120410953392339) (lf 122610311200816) (lf 120410953392339) (lf 120410953392339)) (node (lf 2023543) (lf 6567788577942053109796) (lf 2023543) (lf 2023543)) (lf 878297594512916496))) (node (node (node (lf 2483200005) (lf 107215269134380) (lf 2483200005) (lf 2483200005)) (node (lf 91277957943849737030778894) (lf 864791188308672552) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6241820701) (lf 1098969576328445960) (lf 6241820701) (lf 6241820701)) (node (lf 2023615) (lf 9003074050948594499626) (lf 2023615) (lf 2023615))) (node (node (lf 11745222795) (lf 1135024766928781398) (lf 11745222795) (lf 11745222795)) (node (lf 135801968418983) (lf 1117012562409111596) (lf 135801968418983) (lf 135801968418983)) (node (lf 6912794663) (lf 8117333081340843999244) (lf 6912794663) (lf 6912794663)) (node (lf 3162411) (lf 1062970470687408220) (lf 3162411) (lf 3162411))) (node (node (lf 1261025489527685128) (lf 9150449830861283524624) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1663051) (lf 1099000914021089292) (lf 1663051) (lf 1663051)) (node (lf 70926084153393) (lf 6567806583544469602324) (lf 70926084153393) (lf 70926084153393)) (lf 3473761)) (node (node (lf 303139) (lf 9298140881439586730008) (lf 303139) (lf 303139)) (node (lf 64327672045637) (lf 129757338861676) (lf 64327672045637) (lf 64327672045637)) (node (lf 13872528070710259515496) (lf 990882084149395492) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 107212584484888))) (node (node (node (lf 22541666230281) (lf 878301994572759086) (lf 22541666230281) (lf 22541666230281)) (node (lf 62125695688745) (lf 963886874261880872) (lf 62125695688745) (lf 62125695688745)) (node (lf 1827031) (lf 12348882952) (lf 1827031) (lf 1827031)) (node (lf 17249050873) (lf 111055641018416) (lf 17249050873) (lf 17249050873))) (node (node (lf 1204243) (lf 8043465042451602014224) (lf 1204243) (lf 1204243)) (node (lf 136352328261784) (lf 9150666026733141884986) (lf 136352328261784) (lf 136352328261784)) (node (lf 16040960235) (lf 8707664920497642422284) (lf 16040960235) (lf 16040960235)) (node (lf 3424567) (lf 1099008059235991620) (lf 3424567) (lf 3424567))) (node (node (lf 6107389979) (lf 1080947480969052184) (lf 6107389979) (lf 6107389979)) (node (lf 7315628107) (lf 1004400584444756004) (lf 7315628107) (lf 7315628107)) (node (lf 16846332147) (lf 7748434233061047418900) (lf 16846332147) (lf 16846332147)) (lf 3506545)) (node (node (lf 1368103) (lf 102258474057756) (lf 1368103) (lf 1368103)) (node (lf 1761367) (lf 122609103339594) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 990882084149559332) (lf 8389615675) (lf 8389615675)) (lf 1135014318682636312))) (node (node (node (lf 11476787339) (lf 1080971125167358006) (lf 11476787339) (lf 11476787339)) (node (lf 91882494649641645491159056) (lf 1080959575597105196) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1876131) (lf 134148204068872) (lf 1876131) (lf 1876131)) (node (lf 3211529) (lf 120953259130928) (lf 3211529) (lf 3211529))) (node (node (lf 1946329107) (lf 819734300642836496) (lf 1946329107) (lf 1946329107)) (node (lf 16913006778) (lf 9298239993616737894484) (lf 16913006778) (lf 16913006778)) (node (lf 68727060930605) (lf 8117477196528920117260) (lf 68727060930605) (lf 68727060930605)) (node (lf 3522881) (lf 9003074078436385194076) (lf 3522881) (lf 3522881))) (node (node (lf 270351) (lf 927825091356885016) (lf 270351) (lf 270351)) (node (lf 1071978770998050958) (lf 1004423674323501094) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8389566565) (lf 1062930883168206868) (lf 8389566565) (lf 8389566565)) (lf 3539325)) (node (node (lf 26940786647049) (lf 981884780365135900) (lf 26940786647049) (lf 26940786647049)) (node (lf 136353804877976) (lf 101164465094664) (lf 136353804877976) (lf 136353804877976)) (node (lf 14020102025498824900700) (lf 9003074047650059616292) (lf 14020102025498824900700) (lf 14020102025498824900700)) (lf 116561319460892)))) (node (node (node (node (lf 1597579) (lf 107215269134376) (lf 1597579) (lf 1597579)) (node (lf 59926672416805) (lf 119852807585832) (lf 59926672416805) (lf 59926672416805)) (node (lf 6241869909) (lf 101166075904008) (lf 6241869909) (lf 6241869909)) (node (lf 1007735) (lf 801734195516145706) (lf 1007735) (lf 1007735))) (node (node (lf 1171471) (lf 1116999922857476160) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 1135012667535654956) (lf 1499191) (lf 1499191)) (node (lf 7852564549) (lf 738667311682322444) (lf 7852564549) (lf 7852564549)) (node (lf 3359007) (lf 9003074055346641010738) (lf 3359007) (lf 3359007))) (node (node (lf 10268893319) (lf 1134986279256424464) (lf 10268893319) (lf 10268893319)) (node (lf 565315) (lf 1004393985764278284) (lf 565315) (lf 565315)) (node (lf 16175194319) (lf 8117306064141126238228) (lf 16175194319) (lf 16175194319)) (lf 3424597)) (node (node (lf 4362346525) (lf 8855301930079440338968) (lf 4362346525) (lf 4362346525)) (node (lf 8929206034056162730178) (lf 122607492431922) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8121147447) (lf 765702099828031524) (lf 8121147447) (lf 8121147447)) (lf 878307490117713936))) (node (node (node (lf 11074117765) (lf 116561319460908) (lf 11074117765) (lf 11074117765)) (node (lf 131403384938639) (lf 1135007169977434152) (lf 131403384938639) (lf 131403384938639)) (node (lf 8389369941) (lf 4563795976) (lf 8389369941) (lf 8389369941)) (node (lf 9445859000902036996286) (lf 990889780730806320) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 26939175854093) (lf 1135026965952036954) (lf 26939175854093) (lf 26939175854093)) (node (lf 9076653869361651925158) (lf 1135043453861691436) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66527500754985) (lf 801717702841729036) (lf 66527500754985) (lf 66527500754985)) (node (lf 3522861) (lf 1099008063799459948) (lf 3522861) (lf 3522861))) (node (node (lf 12416393367) (lf 9298113855443775946768) (lf 12416393367) (lf 12416393367)) (node (lf 58829979639883) (lf 1004400583371014164) (lf 58829979639883) (lf 58829979639883)) (node (lf 13577380161132323242032) (lf 101165002260500) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3162467)) (node (node (lf 1351843) (lf 2953117724) (lf 1351843) (lf 1351843)) (node (lf 12544308438262509879316) (lf 122609640030276) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1693423836756623464) (lf 828760198977306660) (lf 1693423836756623464) (lf 1693423836756623464)) (lf 783709901133471768))) (node (node (node (lf 9740061028098951421958) (lf 878307492130979886) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 35737416605737) (lf 1080981565829988392) (lf 35737416605737) (lf 35737416605737)) (node (lf 193522637176864) (lf 120952453627912) (lf 193522637176864) (lf 193522637176864)) (node (lf 17249018049) (lf 129749620391984) (lf 17249018049) (lf 17249018049))) (node (node (lf 5570453523) (lf 79167521783824) (lf 5570453523) (lf 5570453523)) (node (lf 11585104751532957843482) (lf 8043735284817523802176) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16040943819) (lf 909828289194442764) (lf 16040943819) (lf 16040943819)) (node (lf 3359035) (lf 1098999263142838342) (lf 3359035) (lf 3359035))) (node (node (lf 14698373275) (lf 783709901133512728) (lf 14698373275) (lf 14698373275)) (node (lf 6241689613) (lf 1004413778584485924) (lf 6241689613) (lf 6241689613)) (node (lf 16577880243) (lf 101165002424340) (lf 16577880243) (lf 16577880243)) (lf 3408249)) (node (node (lf 100617059360903) (lf 119852807585820) (lf 100617059360903) (lf 100617059360903)) (node (lf 16577650899) (lf 1062972121699680338) (lf 16577650899) (lf 16577650899)) (node (lf 16980599003) (lf 1062939679261245476) (lf 16980599003) (lf 16980599003)) (lf 13086556188))) (node (node (node (lf 13624500363) (lf 927843788759089210) (lf 13624500363) (lf 13624500363)) (node (lf 92487031319406406267060242) (lf 864791188308672556) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1892515) (lf 6272559594774731063308) (lf 1892515) (lf 1892515)) (node (lf 3408145) (lf 134148204068912) (lf 3408145) (lf 3408145))) (node (node (lf 5704458261) (lf 954842291477217296) (lf 5704458261) (lf 5704458261)) (node (lf 516155) (lf 122604941836296) (lf 516155) (lf 516155)) (node (lf 139104396091627) (lf 8117513225325939146764) (lf 139104396091627) (lf 139104396091627)) (lf 3260741)) (node (node (lf 10551816850932691550222) (lf 1080947480969183256) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1974417) (lf 122606955561002) (lf 1974417) (lf 1974417)) (node (lf 136905641320661) (lf 909808495569223700) (lf 136905641320661) (lf 136905641320661)) (lf 3441023)) (node (node (lf 1400875) (lf 1080969471201902620) (lf 1400875) (lf 1400875)) (node (lf 50033349713947) (lf 1062926485121237000) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105067180253) (lf 990883183661023270) (lf 139105067180253) (lf 139105067180253)) (lf 131954482479132))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 10939105320) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 837765199679471754) (lf 1080983764853276700) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 121510733439179) (lf 801722100888010760) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224653533) (lf 8707664934791293583398) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 24740957921293) (lf 981891933633462330) (lf 24740957921293) (lf 24740957921293)) (node (lf 1089971177395601554) (lf 1135007169977434156) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1990819) (lf 666609717644263436) (lf 1990819) (lf 1990819)) (node (lf 3375385) (lf 945853783786160178) (lf 3375385) (lf 3375385))) (node (node (lf 954846693886673028) (lf 1134986279256391696) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1564855) (lf 14966784008) (lf 1564855) (lf 1564855)) (node (lf 138554573168874) (lf 1062926485121990668) (lf 138554573168874) (lf 138554573168874)) (lf 3293511)) (node (node (lf 1826977) (lf 8855220865286147522584) (lf 1826977) (lf 1826977)) (node (lf 63228026200147) (lf 1099000916034355242) (lf 63228026200147) (lf 63228026200147)) (node (lf 139104664461525) (lf 990873288862040084) (lf 139104664461525) (lf 139104664461525)) (lf 107212047613968))) (node (node (node (lf 872488965) (lf 138551552344104) (lf 872488965) (lf 872488965)) (node (lf 11068532859376786243596) (lf 837765192095219752) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 68725718605909) (lf 1098968476816801800) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105591) (lf 1062942977795948586) (lf 2105591) (lf 2105591))) (node (node (lf 5301723147) (lf 1117005970372755534) (lf 5301723147) (lf 5301723147)) (node (lf 101717107957927) (lf 981901273039798316) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443547813) (lf 747674510937079820) (lf 16443547813) (lf 16443547813)) (node (lf 3195173) (lf 12348883012) (lf 3195173) (lf 3195173))) (node (node (lf 1253401) (lf 8855220860888101011472) (lf 1253401) (lf 1253401)) (node (lf 1728707) (lf 122604942295052) (lf 1728707) (lf 1728707)) (node (lf 16040911023) (lf 6567788569145960087572) (lf 16040911023) (lf 16040911023)) (lf 3359067)) (node (node (lf 4362346513) (lf 7896161310237346398232) (lf 4362346513) (lf 4362346513)) (node (lf 1744981) (lf 1099000916571226162) (lf 1744981) (lf 1744981)) (node (lf 16712130743) (lf 8707628904894762926116) (lf 16712130743) (lf 16712130743)) (lf 981891930814890000))) (node (node (node (lf 2617319431) (lf 131952334995500) (lf 2617319431) (lf 2617319431)) (node (lf 8781505959233624260750) (lf 963875879145439272) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 138553297944788) (lf 134148203610120) (lf 138553297944788) (lf 138553297944788)) (node (lf 8658067521) (lf 12348604464) (lf 8658067521) (lf 8658067521))) (node (node (lf 10035244958226898321416) (lf 684626310076760080) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 136902151184567) (lf 8855392014166615818286) (lf 136902151184567) (lf 136902151184567)) (node (lf 13282196222757368004648) (lf 945832893065068556) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3309873) (lf 990907372917112900) (lf 3309873) (lf 3309873))) (node (node (lf 828750302635278484) (lf 9298275985030361579536) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 981897982089117834) (lf 1004418175557320724) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 140753663541484) (lf 990873288056373268) (lf 140753663541484) (lf 140753663541484)) (lf 3211625)) (node (node (lf 3020234789) (lf 117653515862044) (lf 3020234789) (lf 3020234789)) (node (lf 121510330785941) (lf 122609103093830) (lf 121510330785941) (lf 121510330785941)) (node (lf 17249018101) (lf 9002812838871671652388) (lf 17249018101) (lf 17249018101)) (lf 927848735823216664))) (node (node (node (lf 2885804043) (lf 1116999921649516590) (lf 2885804043) (lf 2885804043)) (node (lf 62125695672337) (lf 1135043453861691432) (lf 62125695672337) (lf 62125695672337)) (node (lf 843843) (lf 111057654333448) (lf 843843) (lf 843843)) (node (lf 3195139) (lf 134148203790384) (lf 3195139) (lf 3195139))) (node (node (lf 12013723795) (lf 954842291477118992) (lf 12013723795) (lf 12013723795)) (node (lf 16845856939) (lf 8855419045659984740416) (lf 16845856939) (lf 16845856939)) (node (lf 1941613) (lf 909804095509397516) (lf 1941613) (lf 1941613)) (node (lf 3522875) (lf 9003002010946742485066) (lf 3522875) (lf 3522875))) (node (node (lf 85837127537679366701088780) (lf 1080947480969150488) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1495254456089526284) (lf 1099000915631702052) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 2007157) (lf 101165002719252) (lf 2007157) (lf 2007157)) (lf 3187075)) (node (node (lf 8486322024707295297670) (lf 864786790262095900) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430150809) (lf 129757338239080) (lf 14430150809) (lf 14430150809)) (node (lf 16846119099) (lf 8117513238520078680100) (lf 16846119099) (lf 16846119099)) (lf 107214597963804)))) (node (node (node (node (lf 1335429) (lf 95668450738216) (lf 1335429) (lf 1335429)) (node (lf 26941055131685) (lf 95660598984744) (lf 26941055131685) (lf 26941055131685)) (node (lf 138003407855771) (lf 81370839941128) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980549869) (lf 945847186716393510) (lf 16980549869) (lf 16980549869))) (node (node (lf 3020136461) (lf 1135014320964337722) (lf 3020136461) (lf 3020136461)) (node (lf 7852154917) (lf 1116994970222805036) (lf 7852154917) (lf 7852154917)) (node (lf 7315726437) (lf 6272631652368769122316) (lf 7315726437) (lf 7315726437)) (node (lf 3490073) (lf 1098976173398474802) (lf 3490073) (lf 3490073))) (node (node (lf 116558434312324) (lf 864770297587662864) (lf 116558434312324) (lf 116558434312324)) (node (lf 1441222253865320480) (lf 122609640030216) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7584211051) (lf 6272631656766815633428) (lf 7584211051) (lf 7584211051)) (lf 3457357)) (node (node (lf 1237135) (lf 7822257240352062128152) (lf 1237135) (lf 1237135)) (node (lf 63228026183699) (lf 14965850160) (lf 63228026183699) (lf 63228026183699)) (node (lf 1117027414004498644) (lf 1098959680724336660) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 107212047712272))) (node (node (node (lf 1409392645) (lf 107214597963820) (lf 1409392645) (lf 1409392645)) (node (lf 91277957943850287122169894) (lf 1080959575597105192) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 68725718605853) (lf 91264028819464) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056431) (lf 1098979475557613610) (lf 2056431) (lf 2056431))) (node (node (lf 9731956871) (lf 1135023667417153620) (lf 9731956871) (lf 9731956871)) (node (lf 135802102669479) (lf 1080981565829988396) (lf 135802102669479) (lf 135802102669479)) (node (lf 7047274567) (lf 6567806579146423091212) (lf 7047274567) (lf 7047274567)) (node (lf 3211559) (lf 990902981044699210) (lf 3211559) (lf 3211559))) (node (node (lf 10330320810210796666888) (lf 9297978747454954586128) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 47834057990151) (lf 1004423672578670604) (lf 47834057990151) (lf 47834057990151)) (node (lf 62129856946281) (lf 8707610881700160389140) (lf 62129856946281) (lf 62129856946281)) (lf 3375457)) (node (node (lf 12953329817) (lf 9298113859841822457880) (lf 12953329817) (lf 12953329817)) (node (lf 64327135158341) (lf 122609640865874) (lf 64327135158341) (lf 64327135158341)) (node (lf 9150697582724241866934) (lf 90164517273636) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 1135014318145765392))) (node (node (node (lf 11208417415) (lf 138549404860460) (lf 11208417415) (lf 11208417415)) (node (lf 62125695688749) (lf 1135012667535654952) (lf 62125695688749) (lf 62125695688749)) (node (lf 138553297944788) (lf 1098976173398310920) (lf 138553297944788) (lf 138553297944788)) (node (lf 1056881) (lf 129754720993328) (lf 1056881) (lf 1056881))) (node (node (lf 9731956877) (lf 7084234350616960499728) (lf 9731956877) (lf 9731956877)) (node (lf 1116998273120780440) (lf 8855301946572114755638) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 7315742795) (lf 1098955282677366796) (lf 7315742795) (lf 7315742795)) (node (lf 3424565) (lf 1098999263142838340) (lf 3424565) (lf 3424565))) (node (node (lf 3959660571) (lf 864774695634042904) (lf 3959660571) (lf 3959660571)) (node (lf 6241738821) (lf 1099000914557960212) (lf 6241738821) (lf 6241738821)) (node (lf 8255332435) (lf 828760197903564820) (lf 8255332435) (lf 8255332435)) (lf 3408241)) (node (node (lf 15302172834) (lf 138546786926620) (lf 15302172834) (lf 15302172834)) (node (lf 16443416725) (lf 134155384815686) (lf 16443416725) (lf 16443416725)) (node (lf 1153058410315284664) (lf 1098979475154960420) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 981891931351760920))) (node (node (node (lf 10403029131) (lf 878307492667850806) (lf 10403029131) (lf 10403029131)) (node (lf 62126769446929) (lf 927837185984806956) (lf 62126769446929) (lf 62126769446929)) (node (lf 1925349) (lf 1062970465587003400) (lf 1925349) (lf 1925349)) (node (lf 3326211) (lf 990907372917112880) (lf 3326211) (lf 3326211))) (node (node (lf 14161436819) (lf 1134986279256293392) (lf 14161436819) (lf 14161436819)) (node (lf 16980123835) (lf 8855419056655101018196) (lf 16980123835) (lf 16980123835)) (node (lf 7315742765) (lf 1098955282677530636) (lf 7315742765) (lf 7315742765)) (node (lf 3440961) (lf 990907373722501202) (lf 3440961) (lf 3440961))) (node (node (lf 10478164982626875768844) (lf 819738698689380376) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1504262753983447054) (lf 122606687125542) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 8389599349) (lf 945837291111743508) (lf 8389599349) (lf 8389599349)) (lf 3416479)) (node (node (lf 26940786663433) (lf 837769590141796380) (lf 26940786663433) (lf 26940786663433)) (node (lf 2040021) (lf 738667307118723080) (lf 2040021) (lf 2040021)) (node (lf 14020102025499227619436) (lf 9003001990056021557284) (lf 14020102025499227619436) (lf 14020102025499227619436)) (lf 107215269134364)))) (node (node (node (node (lf 1597575) (lf 107214597963816) (lf 1597575) (lf 1597575)) (node (lf 59926403964965) (lf 113254932512808) (lf 59926403964965) (lf 59926403964965)) (node (lf 9224371956933029609626) (lf 765702099425329160) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056891) (lf 1062940778773151782) (lf 1056891) (lf 1056891))) (node (node (lf 9664831626) (lf 981890282822516800) (lf 9664831626) (lf 9664831626)) (node (lf 169332575715364) (lf 981890277923356716) (lf 169332575715364) (lf 169332575715364)) (node (lf 7852630117) (lf 738667309266403340) (lf 7852630117) (lf 7852630117)) (node (lf 3473693) (lf 9003001997752602951730) (lf 3473693) (lf 3473693))) (node (node (lf 3691192343) (lf 981863889644126224) (lf 3691192343) (lf 3691192343)) (node (lf 17248559289) (lf 134155384815624) (lf 17248559289) (lf 17248559289)) (node (lf 7449731119) (lf 738671707447132180) (lf 7449731119) (lf 7449731119)) (lf 3490127)) (node (node (lf 1318945) (lf 7822284261949826400280) (lf 1318945) (lf 1318945)) (node (lf 133605361361107) (lf 14966128688) (lf 133605361361107) (lf 133605361361107)) (node (lf 8121147507) (lf 828753601907441700) (lf 8121147507) (lf 8121147507)) (lf 837759150552727568))) (node (node (node (lf 4630683653) (lf 113260637044780) (lf 4630683653) (lf 4630683653)) (node (lf 96218744414351) (lf 954863182198259752) (lf 96218744414351) (lf 96218744414351)) (node (lf 1024093) (lf 1062942977795899400) (lf 1024093) (lf 1024093)) (node (lf 1958111) (lf 101167015542832) (lf 1958111) (lf 1958111))) (node (node (lf 11745222791) (lf 1080983770423492698) (lf 11745222791) (lf 11745222791)) (node (lf 135801968418967) (lf 1135026961187029036) (lf 135801968418967) (lf 135801968418967)) (node (lf 16040911015) (lf 765688909446594572) (lf 16040911015) (lf 16040911015)) (node (lf 3309867) (lf 1098999267706437724) (lf 3309867) (lf 3309867))) (node (node (lf 1261025489527668744) (lf 9298023783451228373008) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 6107553867) (lf 1004392886789505044) (lf 6107553867) (lf 6107553867)) (node (lf 13577380161132323242088) (lf 8707628896098669903892) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3490145)) (node (node (lf 319523) (lf 9150666008041444212760) (lf 319523) (lf 319523)) (node (lf 51132995510293) (lf 134155385372788) (lf 51132995510293) (lf 51132995510293)) (node (lf 13872528070710259515496) (lf 90166933192740) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 107212584583192))) (node (node (node (lf 9739988966106397196292) (lf 837765199141748782) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 35737416622097) (lf 1080980466318344232) (lf 35737416622097) (lf 35737416622097)) (node (lf 1827023) (lf 129754720993288) (lf 1827023) (lf 1827023)) (node (lf 17249050865) (lf 115454224400432) (lf 17249050865) (lf 17249050865))) (node (node (lf 1812111379) (lf 8855121781696298680336) (lf 1812111379) (lf 1812111379)) (node (lf 1531963) (lf 7822347334334842257472) (lf 1531963) (lf 1531963)) (node (lf 16846266603) (lf 9002812825677532119052) (lf 16846266603) (lf 16846266603)) (node (lf 3473719) (lf 990902974870536262) (lf 3473719) (lf 3473719))) (node (node (lf 12550627475) (lf 1116976278524887064) (lf 12550627475) (lf 12550627475)) (node (lf 6241738765) (lf 122607895871524) (lf 6241738765) (lf 6241738765)) (node (lf 16443662547) (lf 801722104512135188) (lf 16443662547) (lf 16443662547)) (lf 3539313)) (node (node (lf 30239724216359) (lf 105557411594268) (lf 30239724216359) (lf 30239724216359)) (node (lf 65426781003847) (lf 1062972121162809418) (lf 65426781003847) (lf 65426781003847)) (node (lf 8255135803) (lf 90166933356580) (lf 8255135803) (lf 8255135803)) (lf 2684641308))) (node (node (node (lf 13624270987) (lf 1135014320695902262) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 1116988373152940076) (lf 1466419) (lf 1466419)) (node (lf 1925351) (lf 1099008059235991560) (lf 1925351) (lf 1925351)) (node (lf 3293449) (lf 1062970465587003440) (lf 3293449) (lf 3293449))) (node (node (lf 1946361877) (lf 837748699420753936) (lf 1946361877) (lf 1946361877)) (node (lf 2064570) (lf 9298276037806919712880) (lf 2064570) (lf 2064570)) (node (lf 7584194605) (lf 909804097522712588) (lf 7584194605) (lf 7584194605)) (node (lf 3547567) (lf 1099008059235991656) (lf 3547567) (lf 3547567))) (node (node (lf 221207) (lf 954846689523761176) (lf 221207) (lf 221207)) (node (lf 1974479) (lf 1062972118746890278) (lf 1974479) (lf 1974479)) (node (lf 8389566549) (lf 1098959680724041748) (lf 8389566549) (lf 8389566549)) (lf 3359103)) (node (node (lf 57727649128485) (lf 1135007169977434140) (lf 57727649128485) (lf 57727649128485)) (node (lf 1794139) (lf 76970377445384) (lf 1794139) (lf 1794139)) (node (lf 139105067245805) (lf 101166210220070) (lf 139105067245805) (lf 139105067245805)) (lf 117660831105052)))) (node (node (node (node (lf 1335443) (lf 116561319460904) (lf 1335443) (lf 1335443)) (node (lf 59926672416781) (lf 131948911886376) (lf 59926672416781) (lf 59926672416781)) (node (lf 761947) (lf 90164517175304) (lf 761947) (lf 761947)) (node (lf 1007727) (lf 101166478655530) (lf 1007727) (lf 1007727))) (node (node (lf 1140973579) (lf 1135012670153392192) (lf 1140973579) (lf 1140973579)) (node (lf 11437260579116744491030) (lf 954876376337989676) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 7852564517) (lf 8707601870102859120652) (lf 7852564517) (lf 7852564517)) (node (lf 3440927) (lf 12348604484) (lf 3440927) (lf 3440927))) (node (node (lf 12282175639) (lf 6715398548333900709904) (lf 12282175639) (lf 12282175639)) (node (lf 581699) (lf 1004396184787566604) (lf 581699) (lf 581699)) (node (lf 16175194287) (lf 738671709728833556) (lf 16175194287) (lf 16175194287)) (lf 3359063)) (node (node (lf 270365) (lf 9150449835259330035736) (lf 270365) (lf 270365)) (node (lf 8043744303020015894674) (lf 122607492448306) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986667575) (lf 6567806592340562624548) (lf 7986667575) (lf 7986667575)) (lf 927831143100301328))) (node (node (node (lf 11074183301) (lf 117660831105068) (lf 11074183301) (lf 11074183301)) (node (lf 855780147877691534) (lf 1080966172666970152) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6241820701) (lf 111055640854536) (lf 6241820701) (lf 6241820701)) (node (lf 2105473) (lf 97863514603568) (lf 2105473) (lf 2105473))) (node (node (lf 26939175854089) (lf 1117024662070427760) (lf 26939175854089) (lf 26939175854089)) (node (lf 9076653869361651925142) (lf 8855256906177794457646) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66528037642341) (lf 101164465389580) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359023) (lf 120952453644356) (lf 3359023) (lf 3359023))) (node (node (lf 101715631349909) (lf 8855401004873196158992) (lf 101715631349909) (lf 101715631349909)) (node (lf 50033081278475) (lf 122607895740436) (lf 50033081278475) (lf 50033081278475)) (node (lf 13577380161132323209264) (lf 81368424251412) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3195235)) (node (node (lf 1368227) (lf 95660598951964) (lf 1368227) (lf 1368227)) (node (lf 14832804051) (lf 122610311200836) (lf 14832804051) (lf 14832804051)) (node (lf 1693423836756607080) (lf 801730898189238308) (lf 1693423836756607080) (lf 1693423836756607080)) (lf 783715955561054232))) (node (node (node (lf 9740061028098951421956) (lf 963865988708352046) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 26941055115281) (lf 1080983764853276712) (lf 26941055115281) (lf 26941055115281)) (node (lf 193522637176864) (lf 6979878920) (lf 193522637176864) (lf 193522637176864)) (node (lf 17248952513) (lf 134148203774000) (lf 17248952513) (lf 17248952513))) (node (node (lf 10134659219) (lf 79167790219280) (lf 10134659219) (lf 10134659219)) (node (lf 12550824107) (lf 8855392024062220468288) (lf 12550824107) (lf 12550824107)) (node (lf 16040943787) (lf 990893082487259148) (lf 16040943787) (lf 16040943787)) (node (lf 3391803) (lf 8117513259410799607882) (lf 3391803) (lf 3391803))) (node (node (lf 981886983751221386) (lf 837753097467265048) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 7315431437) (lf 1004418176631062564) (lf 7315431437) (lf 7315431437)) (node (lf 16846315731) (lf 101165002440724) (lf 16846315731) (lf 16846315731)) (lf 3424633)) (node (node (lf 819750800901554310) (lf 131948911886364) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14430134423) (lf 1099000918718709842) (lf 14430134423) (lf 14430134423)) (node (lf 16980598971) (lf 1098968476817080356) (lf 16980598971) (lf 16980598971)) (lf 10939105308))) (node (node (node (lf 1155085) (lf 954865386523361338) (lf 1155085) (lf 1155085)) (node (lf 102816619585683) (lf 954863182198259756) (lf 102816619585683) (lf 102816619585683)) (node (lf 1990891) (lf 666609713886167052) (lf 1990891) (lf 1990891)) (node (lf 3457297) (lf 1099008059235991600) (lf 3457297) (lf 3457297))) (node (node (lf 1946329093) (lf 963849490866176016) (lf 1946329093) (lf 1946329093)) (node (lf 516151) (lf 122606552645640) (lf 516151) (lf 516151)) (node (lf 139104396091621) (lf 9002956940865608237068) (lf 139104396091621) (lf 139104396091621)) (lf 3293509)) (node (node (lf 1319067) (lf 1116976278525018136) (lf 1319067) (lf 1319067)) (node (lf 16107815056) (lf 122606955577386) (lf 16107815056) (lf 16107815056)) (node (lf 139104664576213) (lf 8707773011286746021908) (lf 139104664576213) (lf 139104664576213)) (lf 89619861889040)) (node (node (lf 32438747504683) (lf 963886874261880860) (lf 32438747504683) (lf 32438747504683)) (node (lf 67626072694811) (lf 1098955282677071880) (lf 67626072694811) (lf 67626072694811)) (node (lf 16980599021) (lf 91266444820518) (lf 16980599021) (lf 16980599021)) (lf 136352529055772))))) (node (node (node (node (node (lf 1106053) (lf 4496654376) (lf 1106053) (lf 1106053)) (node (lf 1053944579064422562) (lf 1135026961187029020) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 121510733439131) (lf 101165002031112) (lf 121510733439131) (lf 121510733439131)) (node (lf 17249050861) (lf 101166210383910) (lf 17249050861) (lf 17249050861))) (node (node (lf 1946296333) (lf 1080971125435793466) (lf 1946296333) (lf 1946296333)) (node (lf 1089973376418857106) (lf 864793387331960876) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1597603) (lf 8707529812508821061644) (lf 1597603) (lf 1597603)) (node (lf 3408153) (lf 97863514751026) (lf 3408153) (lf 3408153))) (node (node (lf 116558434312338) (lf 783705503087034384) (lf 116558434312338) (lf 116558434312338)) (node (lf 1564847) (lf 14965833736) (lf 1564847) (lf 1564847)) (node (lf 138554371817700) (lf 1098955282677825548) (lf 138554371817700) (lf 138554371817700)) (lf 3342663)) (node (node (lf 1269903) (lf 9150368770466037219352) (lf 1269903) (lf 1269903)) (node (lf 50033483997203) (lf 122607492284464) (lf 50033483997203) (lf 50033483997203)) (node (lf 9298276040563618513108) (lf 8707854076080038838292) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 79167521841168))) (node (node (node (lf 1409359877) (lf 95668450738220) (lf 1409359877) (lf 1409359877)) (node (lf 1433647) (lf 864786790262095912) (lf 1433647) (lf 1433647)) (node (lf 51133398294557) (lf 91262686642184) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105583) (lf 1098971775351783466) (lf 2105583) (lf 2105583))) (node (node (lf 5301723143) (lf 981901280086278228) (lf 5301723143) (lf 5301723143)) (node (lf 101717107957911) (lf 1080980466318344236) (lf 101717107957911) (lf 101717107957911)) (node (lf 134156258156708) (lf 8707610877302113878028) (lf 134156258156708) (lf 134156258156708)) (node (lf 3309861) (lf 129754720993348) (lf 3309861) (lf 3309861))) (node (node (lf 13745439023113) (lf 9150368766067990708240) (lf 13745439023113) (lf 13745439023113)) (node (lf 5704818693) (lf 122604942311436) (lf 5704818693) (lf 5704818693)) (node (lf 16040714415) (lf 747678906567671828) (lf 16040714415) (lf 16040714415)) (lf 3391835)) (node (node (lf 270353) (lf 8043735262827291246616) (lf 270353) (lf 270353)) (node (lf 51132995625029) (lf 14966784068) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880247) (lf 9002776810074652622884) (lf 16577880247) (lf 16577880247)) (lf 1080971122617221136))) (node (node (node (lf 4764803079) (lf 131954482479148) (lf 4764803079) (lf 4764803079)) (node (lf 26941189365801) (lf 981890277923356712) (lf 26941189365801) (lf 26941189365801)) (node (lf 14832845012) (lf 97861098684424) (lf 14832845012) (lf 14832845012)) (node (lf 8658034801) (lf 111063023042608) (lf 8658034801) (lf 8658034801))) (node (node (lf 10035244966473436872716) (lf 684626310882066448) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 136902151184537) (lf 9150539919346505515054) (lf 136902151184537) (lf 136902151184537)) (node (lf 13282196226605860044840) (lf 990868890009862156) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3277107) (lf 1098993765584617540) (lf 3277107) (lf 3277107))) (node (node (lf 1269787) (lf 83565568294936) (lf 1269787) (lf 1269787)) (node (lf 1053955576127045770) (lf 1004423673115541524) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1990771) (lf 81370840170516) (lf 1990771) (lf 1990771)) (lf 3309929)) (node (node (lf 3020201989) (lf 119852807553052) (lf 3020201989) (lf 3020201989)) (node (lf 134704470319253) (lf 122609640030278) (lf 134704470319253) (lf 134704470319253)) (node (lf 141303956283577) (lf 101166076182564) (lf 141303956283577) (lf 141303956283577)) (lf 954870333587488792))) (node (node (node (lf 5033385995) (lf 1135002774548742190) (lf 5033385995) (lf 5033385995)) (node (lf 35737416572945) (lf 819750793317302316) (lf 35737416572945) (lf 35737416572945)) (node (lf 843811) (lf 990907372917112840) (lf 843811) (lf 843811)) (node (lf 3219847) (lf 990902974870536240) (lf 3219847) (lf 3219847))) (node (node (lf 14161207443) (lf 963849490866077712) (lf 14161207443) (lf 14161207443)) (node (lf 16845856923) (lf 9150666030031676768320) (lf 16845856923) (lf 16845856923)) (node (lf 7584194667) (lf 990868890010025996) (lf 7584194667) (lf 7584194667)) (node (lf 3350935) (lf 1062960569982451786) (lf 3350935) (lf 3350935))) (node (node (lf 10478164982626875818004) (lf 1116976278524985368) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1495254456089477132) (lf 1004396186532397094) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 8121131123) (lf 1062950677062189076) (lf 8121131123) (lf 8121131123)) (lf 3219847)) (node (node (lf 26940786663461) (lf 954858784151683100) (lf 26940786663461) (lf 26940786663461)) (node (lf 2040023) (lf 134155384815720) (lf 2040023) (lf 2040023)) (node (lf 9298289549712696230074) (lf 9002956954059747770404) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 102265520603164)))) (node (node (node (node (lf 1597573) (lf 95662008287272) (lf 1597573) (lf 1597573)) (node (lf 26941055131661) (lf 100059182366760) (lf 26941055131661) (lf 26941055131661)) (node (lf 9224371956933029675210) (lf 1062930883167813640) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980549853) (lf 91266444984358) (lf 16980549853) (lf 16980549853))) (node (node (lf 79174300680324) (lf 927848738507571264) (lf 79174300680324) (lf 79174300680324)) (node (lf 7852154901) (lf 927847081589604396) (lf 7852154901) (lf 7852154901)) (node (lf 7852597349) (lf 738667307924226060) (lf 7852597349) (lf 7852597349)) (node (lf 3375389) (lf 8707773027779420438578) (lf 3375389) (lf 3375389))) (node (node (lf 1237015) (lf 927820693310373904) (lf 1237015) (lf 1237015)) (node (lf 11806492703664705503264) (lf 122610311200776) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 7584211047) (lf 738671705970737172) (lf 7584211047) (lf 7584211047)) (lf 3359055)) (node (node (lf 1826967) (lf 8855274908481676066840) (lf 1826967) (lf 1826967)) (node (lf 102158438002440724053245970) (lf 122609103093808) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135041812513980628) (lf 9003074038853966594068) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 89619861700624))) (node (node (node (lf 2483134469) (lf 102265520603180) (lf 2483134469) (lf 2483134469)) (node (lf 91277957943850287122169870) (lf 1116988373152940072) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 761941) (lf 91266444738568) (lf 761941) (lf 761941)) (node (lf 2056415) (lf 93465468239914) (lf 2056415) (lf 2056415))) (node (node (lf 11745239183) (lf 981902379597906006) (lf 11745239183) (lf 11745239183)) (node (lf 135802102669463) (lf 1117010363385823276) (lf 135802102669463) (lf 135802102669463)) (node (lf 7047274535) (lf 828755799320117260) (lf 7047274535) (lf 7047274535)) (node (lf 3309863) (lf 1062960575082758218) (lf 3309863) (lf 3309863))) (node (node (lf 1261025489527685140) (lf 7822284257551779889168) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12027736546106338197510) (lf 122604942589964) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 70926084186217) (lf 9002758786880050085908) (lf 70926084186217) (lf 70926084186217)) (lf 3408225)) (node (node (lf 12953329809) (lf 8855419023669752184856) (lf 12953329809) (lf 12953329809)) (node (lf 46734814781461) (lf 122610311954524) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039929) (lf 90164651491364) (lf 2039929) (lf 2039929)) (lf 83565232750616))) (node (node (node (lf 22541666164743) (lf 138551552344108) (lf 22541666164743) (lf 22541666164743)) (node (lf 35737416622121) (lf 1080977167783411752) (lf 35737416622121) (lf 35737416622121)) (node (lf 16913244372) (lf 12348588040) (lf 16913244372) (lf 16913244372)) (node (lf 8657969217) (lf 134152767569968) (lf 8657969217) (lf 8657969217))) (node (node (lf 10805715085) (lf 7600743184681767469072) (lf 10805715085) (lf 10805715085)) (node (lf 136351858475160) (lf 8855301948771138011194) (lf 136351858475160) (lf 136351858475160)) (node (lf 7315742763) (lf 8117369110137863028748) (lf 7315742763) (lf 7315742763)) (node (lf 3359031) (lf 129749620686916) (lf 3359031) (lf 3359031))) (node (node (lf 6107144219) (lf 954846689523630104) (lf 6107144219) (lf 6107144219)) (node (lf 7315480645) (lf 1004393987374891044) (lf 7315480645) (lf 7315480645)) (node (lf 7718199347) (lf 801722102096216084) (lf 7718199347) (lf 7718199347)) (lf 3457393)) (node (node (lf 125355399856260) (lf 95660598984732) (lf 125355399856260) (lf 125355399856260)) (node (lf 134705007206549) (lf 1004423676739420234) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056315) (lf 909817289648930852) (lf 2056315) (lf 2056315)) (lf 1080971123154092056))) (node (node (node (lf 11476770955) (lf 927848737836482614) (lf 11476770955) (lf 11476770955)) (node (lf 91880723694654925561987088) (lf 954858784151683116) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1990885) (lf 1098999263142838280) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 1062964968028782640) (lf 3350935) (lf 3350935))) (node (node (lf 1220629) (lf 79167790317584) (lf 1220629) (lf 1220629)) (node (lf 1573050) (lf 9150566961834990714964) (lf 1573050) (lf 1573050)) (node (lf 7584194661) (lf 990868890010042380) (lf 7584194661) (lf 7584194661)) (node (lf 3473729) (lf 9003002015344788996178) (lf 3473729) (lf 3473729))) (node (node (lf 270363) (lf 837753097467297816) (lf 270363) (lf 270363)) (node (lf 16040714443) (lf 1004413778718703654) (lf 16040714443) (lf 16040714443)) (node (lf 8121131109) (lf 990873288056537108) (lf 8121131109) (lf 8121131109)) (lf 3473789)) (node (node (lf 57727649128487) (lf 927841584031383580) (lf 57727649128487) (lf 57727649128487)) (node (lf 1745049) (lf 747674506507681800) (lf 1745049) (lf 1745049)) (node (lf 14020102025499227619420) (lf 1062939679261524004) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 113260637044764)))) (node (node (node (node (lf 1204363) (lf 105557411561507) (lf 1204363) (lf 1204363)) (node (lf 59926403964941) (lf 116553870049320) (lf 59926403964941) (lf 59926403964941)) (node (lf 9224371956382669815962) (lf 90163174998024) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056887) (lf 1098969576328986662) (lf 1056887) (lf 1056887))) (node (node (lf 9463480452) (lf 981891934036115520) (lf 9463480452) (lf 9463480452)) (node (lf 169332575715348) (lf 1080969471201902636) (lf 169332575715348) (lf 169332575715348)) (node (lf 7315693637) (lf 7453223273088327909388) (lf 7315693637) (lf 7315693637)) (node (lf 3490077) (lf 1062947375842918450) (lf 3490077) (lf 3490077))) (node (node (lf 5838675991) (lf 1080943082922672144) (lf 5838675991) (lf 5838675991)) (node (lf 1153027620231119008) (lf 1004384090159480844) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16175194347) (lf 7453223277486374420500) (lf 16175194347) (lf 16175194347)) (lf 3162451)) (node (node (lf 2214830105) (lf 7896071238244798824472) (lf 2214830105) (lf 2214830105)) (node (lf 120410819158163) (lf 129757338239024) (lf 120410819158163) (lf 120410819158163)) (node (lf 8121147495) (lf 747687702660694052) (lf 8121147495) (lf 8121147495)) (lf 878304191582781456))) (node (node (node (lf 4630814725) (lf 113262784528428) (lf 4630814725) (lf 4630814725)) (node (lf 131403384971431) (lf 963870381587218472) (lf 131403384971431) (lf 131403384971431)) (node (lf 761885) (lf 97859890708488) (lf 761885) (lf 761885)) (node (lf 1958079) (lf 97861098684464) (lf 1958079) (lf 1958079))) (node (node (lf 13892968591) (lf 1117012567442522202) (lf 13892968591) (lf 13892968591)) (node (lf 135801968320663) (lf 1117024657037197356) (lf 135801968320663) (lf 135801968320663)) (node (lf 16577781927) (lf 8707628891700623392780) (lf 16577781927) (lf 16577781927)) (node (lf 3391789) (lf 129754720993384) (lf 3391789) (lf 3391789))) (node (node (lf 101715094462613) (lf 8855391997673941401616) (lf 101715094462613) (lf 101715094462613)) (node (lf 7181295691) (lf 1004396185324437524) (lf 7181295691) (lf 7181295691)) (node (lf 111225898279995991999184944) (lf 9002776801278559600660) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3514795)) (node (node (lf 352291) (lf 9298239960631389061144) (lf 352291) (lf 352291)) (node (lf 64327672045589) (lf 14965850180) (lf 64327672045589) (lf 64327672045589)) (node (lf 1693423836756623476) (lf 1062939679261065252) (lf 1693423836756623476) (lf 1693423836756623476)) (lf 89620398571544))) (node (node (node (lf 9740061023700435124228) (lf 878304193596047406) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 62126769446959) (lf 1117009263874179112) (lf 62126769446959) (lf 62126769446959)) (node (lf 23623368796) (lf 134152767569928) (lf 23623368796) (lf 23623368796)) (node (lf 17249050817) (lf 120952453627952) (lf 17249050817) (lf 17249050817))) (node (node (lf 3422724115) (lf 9150269686876188377104) (lf 3422724115) (lf 3422724115)) (node (lf 11584834533905444192282) (lf 8855365002464456196160) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15906726091) (lf 101164465553420) (lf 15906726091) (lf 15906726091)) (node (lf 3506487) (lf 111057654333510) (lf 3506487) (lf 3506487))) (node (node (lf 14698111123) (lf 1134990677302804504) (lf 14698111123) (lf 14698111123)) (node (lf 7315480589) (lf 122606552907812) (lf 7315480589) (lf 7315480589)) (node (lf 16443662515) (lf 8707664924895688933396) (lf 16443662515) (lf 16443662515)) (lf 3277173)) (node (node (lf 88859811084653856798556166) (lf 116553870049308) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1540295949585891350) (lf 1099000918181838922) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 16980599027) (lf 1062939679261229092) (lf 16980599027) (lf 16980599027)) (lf 10939072540))) (node (node (node (lf 11476885643) (lf 864793393975787578) (lf 11476885643) (lf 11476885643)) (node (lf 3959873587) (lf 1135002771930857516) (lf 3959873587) (lf 3959873587)) (node (lf 1990887) (lf 6051198665889813790732) (lf 1990887) (lf 1990887)) (node (lf 3326217) (lf 1098999263142838320) (lf 3326217) (lf 3326217))) (node (node (lf 46731190542357) (lf 864770297587630096) (lf 46731190542357) (lf 46731190542357)) (node (lf 2064576) (lf 122606552866852) (lf 2064576) (lf 2064576)) (node (lf 68726792429613) (lf 8707773006888699510796) (lf 68726792429613) (lf 68726792429613)) (lf 3178821)) (node (node (lf 221199) (lf 963853888912719896) (lf 221199) (lf 221199)) (node (lf 1695889) (lf 1099000915765919782) (lf 1695889) (lf 1695889)) (node (lf 112434676557187077582389332) (lf 1098959680724058132) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3383707)) (node (node (lf 57727112224777) (lf 954868679756480540) (lf 57727112224777) (lf 57727112224777)) (node (lf 51133398278219) (lf 990868890009567240) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245789) (lf 91264028901414) (lf 139105067245789) (lf 139105067245789)) (lf 119857706909724)))) (node (node (node (node (lf 1597587) (lf 117660831105064) (lf 1597587) (lf 1597587)) (node (lf 59926403915789) (lf 136347495268392) (lf 59926403915789) (lf 59926403915789)) (node (lf 8389369947) (lf 990882084149297160) (lf 8389369947) (lf 8389369947)) (node (lf 974959) (lf 93463052156970) (lf 974959) (lf 974959))) (node (node (lf 1140973575) (lf 1135014321366990912) (lf 1140973575) (lf 1140973575)) (node (lf 11437512784544503578662) (lf 1080977167783411756) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6778560549) (lf 9002749775282748817420) (lf 6778560549) (lf 6778560549)) (node (lf 3490079) (lf 111063023042628) (lf 3490079) (lf 3490079))) (node (node (lf 12282159239) (lf 6862972500923845558288) (lf 12282159239) (lf 12282159239)) (node (lf 614467) (lf 122604942131212) (lf 614467) (lf 614467)) (node (lf 16040943823) (lf 8707601874500905631764) (lf 16040943823) (lf 16040943823)) (lf 3424599)) (node (node (lf 2214797329) (lf 7822347312344609701912) (lf 2214797329) (lf 2214797329)) (node (lf 8929188018558074372242) (lf 1004423675128807474) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130803) (lf 828755800930730020) (lf 16712130803) (lf 16712130803)) (lf 954870333050617872))) (node (node (node (lf 1105927) (lf 119857706909740) (lf 1105927) (lf 1105927)) (node (lf 1071961176664260774) (lf 1116994970222805032) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 68725718556701) (lf 120952453464072) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067577) (lf 1062947375842476080) (lf 8658067577) (lf 8658067577))) (node (node (lf 26939175837705) (lf 1135039055815114787) (lf 26939175837705) (lf 26939175837705)) (node (lf 9076653869361651826838) (lf 7822284274044454305838) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66528037642281) (lf 76970377740300) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408175) (lf 990902974870536260) (lf 3408175) (lf 3408175))) (node (node (lf 10805780629) (lf 8855419019271705673744) (lf 10805780629) (lf 10805780629)) (node (lf 58829979607051) (lf 122605479165972) (lf 58829979607051) (lf 58829979607051)) (node (lf 13577380161132188991536) (lf 81368558469140) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 3260771)) (node (node (lf 1400995) (lf 105557411561500) (lf 1400995) (lf 1400995)) (node (lf 16443416787) (lf 14966128708) (lf 16443416787) (lf 16443416787)) (node (lf 16712130805) (lf 801730898323456036) (lf 16712130805) (lf 16712130805)) (lf 783709902542848024))) (node (node (node (lf 1138699) (lf 963877534318641198) (lf 1138699) (lf 1138699)) (node (lf 62125695672361) (lf 1135026961187029032) (lf 62125695672361) (lf 62125695672361)) (node (lf 23623368736) (lf 129749620391944) (lf 23623368736) (lf 23623368736)) (node (lf 1157563659344281792) (lf 115454224416816) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 10403094675) (lf 783705503086903312) (lf 10403094675) (lf 10403094675)) (node (lf 12550824091) (lf 9150539929242110165056) (lf 12550824091) (lf 12550824091)) (node (lf 16846250187) (lf 101164465848332) (lf 16846250187) (lf 16846250187)) (node (lf 3440955) (lf 945866979402203210) (lf 3440955) (lf 3440955))) (node (node (lf 51129237069837) (lf 864774695634141208) (lf 51129237069837) (lf 51129237069837)) (node (lf 7315628045) (lf 1004423674189283364) (lf 7315628045) (lf 7315628045)) (node (lf 16846315699) (lf 909828289731313684) (lf 16846315699) (lf 16846315699)) (lf 3449251)) (node (node (lf 1035927981531652258) (lf 136347495268380) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1108007568553951382) (lf 122610311299164) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846315739) (lf 8117477209723059650596) (lf 16846315739) (lf 16846315739)) (lf 13086588956))) (node (node (node (lf 24740152582155) (lf 954870335869190202) (lf 24740152582155) (lf 24740152582155)) (node (lf 133603213631667) (lf 963870381587218476) (lf 133603213631667) (lf 133603213631667)) (node (lf 1925315) (lf 6567707499954620760076) (lf 1925315) (lf 1925315)) (node (lf 3490065) (lf 101167015985202) (lf 3490065) (lf 3490065))) (node (node (lf 5704491029) (lf 981863889644093456) (lf 5704491029) (lf 5704491029)) (node (lf 516143) (lf 122606686879752) (lf 516143) (lf 516143)) (node (lf 1135039063399416036) (lf 990868890815528972) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3342661)) (node (node (lf 1319063) (lf 1134990677302935576) (lf 1319063) (lf 1319063)) (node (lf 1728595) (lf 1004413778987139114) (lf 1728595) (lf 1728595)) (node (lf 139104933028069) (lf 9002920916466635718676) (lf 139104933028069) (lf 139104933028069)) (lf 10939293740)) (node (node (lf 90068884478223274941366282) (lf 981901273039798300) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12765561280206010400794) (lf 738671705165299720) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 16980599005) (lf 1062940778772693030) (lf 16980599005) (lf 16980599005)) (lf 138549404860444))))) (node (node (node (node (node (lf 1138821) (lf 13086588968) (lf 1138821) (lf 1138821)) (node (lf 1053937981793255562) (lf 1117024657037197340) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 138003542139083) (lf 81368424022024) (lf 138003542139083) (lf 138003542139083)) (node (lf 17249050845) (lf 101166210678822) (lf 17249050845) (lf 17249050845))) (node (node (lf 3020038157) (lf 1116999922454822970) (lf 3020038157) (lf 3020038157)) (node (lf 8929061901273685835922) (lf 954865381221548076) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8929278100447367282850) (lf 9002677717688710758412) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424537) (lf 1062947375842623538) (lf 3424537) (lf 3424537))) (node (node (lf 954846693886673028) (lf 819734300642869264) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1581121) (lf 14965850120) (lf 1581121) (lf 1581121)) (node (lf 138554573168868) (lf 9003074034455920082956) (lf 138554573168868) (lf 138554573168868)) (lf 3375437)) (node (node (lf 1564827) (lf 7084369463003828371480) (lf 1564827) (lf 1564827)) (node (lf 63228026216531) (lf 14966784048) (lf 63228026216531) (lf 63228026216531)) (node (lf 1135043461982863588) (lf 9003001981259928535060) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 89619861667856))) (node (node (node (lf 2483101701) (lf 107214061027372) (lf 2483101701) (lf 2483101701)) (node (lf 26941189349415) (lf 927837185984806952) (lf 26941189349415) (lf 26941189349415)) (node (lf 8389369947) (lf 801731996492808200) (lf 8389369947) (lf 8389369947)) (node (lf 2105567) (lf 8707664936990316838954) (lf 2105567) (lf 2105567))) (node (node (lf 5301985295) (lf 1080980471888609364) (lf 5301985295) (lf 5301985295)) (node (lf 135802102669491) (lf 1117009263874179116) (lf 135802102669491) (lf 135802102669491)) (node (lf 7449944167) (lf 9002758782482003574796) (lf 7449944167) (lf 7449944167)) (node (lf 3326245) (lf 134152767569988) (lf 3326245) (lf 3326245))) (node (node (lf 18143619751945) (lf 9297942718657935556624) (lf 18143619751945) (lf 18143619751945)) (node (lf 11953940565910645915652) (lf 1004413776973873164) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8855513644349823500462) (lf 7748380189865518874644) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3490139)) (node (node (lf 532513) (lf 8855392002071987912728) (lf 532513) (lf 532513)) (node (lf 64327672045651) (lf 14966784070) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577781943) (lf 801730896981262372) (lf 16577781943) (lf 16577781943)) (lf 1116999919636250640))) (node (node (node (lf 4765048839) (lf 136350381572140) (lf 4765048839) (lf 4765048839)) (node (lf 35737416622125) (lf 1080969471201902632) (lf 35737416622125) (lf 35737416622125)) (node (lf 138553297944788) (lf 97863514603528) (lf 138553297944788) (lf 138553297944788)) (node (lf 1056889) (lf 120958627840048) (lf 1056889) (lf 1056889))) (node (node (lf 10035244966473436872712) (lf 684626311150501904) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 105565532897432) (lf 9150666020136072118318) (lf 105565532897432) (lf 105565532897432)) (node (lf 13282196226605860028456) (lf 76972793659404) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3375413) (lf 120953259130948) (lf 3375413) (lf 3375413))) (node (node (lf 1946378259) (lf 83565836730392) (lf 1946378259) (lf 1946378259)) (node (lf 1053962173196812426) (lf 122605479460884) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7852679251) (lf 1062930883168043028) (lf 7852679251) (lf 7852679251)) (lf 3342697)) (node (node (lf 88255274378863047984037892) (lf 131948911853596) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16443482325) (lf 122610311200838) (lf 16443482325) (lf 16443482325)) (node (lf 16712114361) (lf 101166076461092) (lf 16712114361) (lf 16712114361)) (lf 963859940656201752))) (node (node (node (lf 5033517067) (lf 1135014320159031342) (lf 5033517067) (lf 5033517067)) (node (lf 62126769446953) (lf 837765192095219756) (lf 62126769446953) (lf 62126769446953)) (node (lf 106994141370981130044981282) (lf 1098993765584617480) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3285391) (lf 111057654333488) (lf 3285391) (lf 3285391))) (node (node (lf 12013756563) (lf 1080943082922541072) (lf 12013756563) (lf 12013756563)) (node (lf 102816351084699) (lf 9298239982621621616704) (lf 102816351084699) (lf 102816351084699)) (node (lf 62129722712109) (lf 76972793823244) (lf 62129722712109) (lf 62129722712109)) (node (lf 3375425) (lf 1098989367538286666) (lf 3375425) (lf 3375425))) (node (node (lf 10478164982626875817996) (lf 1134990677302902808) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1695823) (lf 1004400584578973734) (lf 1695823) (lf 1695823)) (node (lf 8389566579) (lf 1098979474081218580) (lf 8389566579) (lf 8389566579)) (lf 3375485)) (node (node (lf 22542605918217) (lf 963865983540641820) (lf 22542605918217) (lf 22542605918217)) (node (lf 1761433) (lf 1099008066416705644) (lf 1761433) (lf 1761433)) (node (lf 2072701) (lf 990882084955062308) (lf 2072701) (lf 2072701)) (lf 107214866432028)))) (node (node (node (node (lf 1138823) (lf 107214061027368) (lf 1138823) (lf 1138823)) (node (lf 59926672416811) (lf 102258474057768) (lf 59926672416811) (lf 59926672416811)) (node (lf 8191345281055680184474) (lf 1098959680723648520) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980484317) (lf 1098969576328691750) (lf 16980484317) (lf 16980484317))) (node (node (lf 79174300680324) (lf 954870336271843392) (lf 79174300680324) (lf 79174300680324)) (node (lf 7852040213) (lf 954868679756480556) (lf 7852040213) (lf 7852040213)) (node (lf 7047258181) (lf 6567779557548658819084) (lf 7047258181) (lf 7047258181)) (node (lf 3391773) (lf 9002920932959310135346) (lf 3391773) (lf 3391773))) (node (node (lf 1677910035) (lf 954842291477250064) (lf 1677910035) (lf 1677910035)) (node (lf 11806492703664705503264) (lf 14966128648) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 7584211023) (lf 6567779561946705330196) (lf 7584211023) (lf 7584211023)) (lf 3408207)) (node (node (lf 1826959) (lf 9150422813661565763608) (lf 1826959) (lf 1826959)) (node (lf 102158438020455122562727954) (lf 122609640030256) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1135043461982748884) (lf 747687701318516772) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 107212047745040))) (node (node (node (lf 4630618117) (lf 105564055535660) (lf 4630618117) (lf 4630618117)) (node (lf 91277957943850287122137102) (lf 1135002771930857512) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8389369941) (lf 1062940778772611080) (lf 8389369941) (lf 8389369941)) (node (lf 2023663) (lf 1062942977796407338) (lf 2023663) (lf 2023663))) (node (node (lf 13892722831) (lf 1080981571400237142) (lf 13892722831) (lf 13892722831)) (node (lf 100617327796375) (lf 1080983764853276716) (lf 100617327796375) (lf 100617327796375)) (node (lf 7986798663) (lf 765688907030675468) (lf 7986798663) (lf 7986798663)) (node (lf 3326247) (lf 1098993770148298834) (lf 3326247) (lf 3326247))) (node (node (lf 1261021641035644936) (lf 8855301925681393827856) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12027736550504384708614) (lf 1062972117002059788) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129722695729) (lf 765693303735009300) (lf 62129722695729) (lf 62129722695729)) (lf 3440993)) (node (node (lf 105563922038928) (lf 9150566928849641881624) (lf 105563922038928) (lf 105563922038928)) (node (lf 64327135158293) (lf 14966784104) (lf 64327135158293) (lf 64327135158293)) (node (lf 70926621122665) (lf 909817289648767012) (lf 70926621122665) (lf 70926621122665)) (lf 83567380234264))) (node (node (node (lf 13745036271621) (lf 819750800632234030) (lf 13745036271621) (lf 13745036271621)) (node (lf 26941189333009) (lf 1135020364117164072) (lf 26941189333009) (lf 26941189333009)) (node (lf 1827035) (lf 111063023042568) (lf 1827035) (lf 1827035)) (node (lf 1056833) (lf 4698177584) (lf 1056833) (lf 1056833))) (node (node (lf 87970662170764) (lf 7822104113566684741648) (lf 87970662170764) (lf 87970662170764)) (node (lf 1116998273120780440) (lf 8855392020763685584954) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 7181262891) (lf 801717706465624076) (lf 7181262891) (lf 7181262891)) (node (lf 3408183) (lf 134148204068932) (lf 3408183) (lf 3408183))) (node (node (lf 6107127819) (lf 981868287690506264) (lf 6107127819) (lf 6107127819)) (node (lf 5033730061) (lf 122606552743972) (lf 5033730061) (lf 5033730061)) (node (lf 16577896691) (lf 801722102230433812) (lf 16577896691) (lf 16577896691)) (lf 3482023)) (node (node (lf 125355399856260) (lf 100059182366748) (lf 125355399856260) (lf 125355399856260)) (node (lf 1098999269653364884) (lf 111063493050442) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8389615707) (lf 945846087204765732) (lf 8389615707) (lf 8389615707)) (lf 1116999920173121560))) (node (node (node (lf 13624254603) (lf 1080963977066709046) (lf 13624254603) (lf 13624254603)) (node (lf 91882494649641645491191824) (lf 963865983540641836) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1876163) (lf 129749620686856) (lf 1876163) (lf 1876163)) (node (lf 3178761) (lf 1098993765584617520) (lf 3178761) (lf 3178761))) (node (node (lf 1677893651) (lf 783705503087001616) (lf 1677893651) (lf 1677893651)) (node (lf 16913006778) (lf 9150666041026793046100) (lf 16913006778) (lf 16913006778)) (node (lf 8389533805) (lf 1062926485121712140) (lf 8389533805) (lf 8389533805)) (node (lf 3506497) (lf 1098999263142936668) (lf 3506497) (lf 3506497))) (node (node (lf 270359) (lf 864774695634173976) (lf 270359) (lf 270359)) (node (lf 13893197967) (lf 1004418176765280294) (lf 13893197967) (lf 13893197967)) (node (lf 8121131093) (lf 81370840334356) (lf 8121131093) (lf 8121131093)) (lf 3506557)) (node (node (lf 57727112241161) (lf 954863182198259740) (lf 57727112241161) (lf 57727112241161)) (node (lf 2039961) (lf 76969035268104) (lf 2039961) (lf 2039961)) (node (lf 14020102025499227553884) (lf 1098968476817358884) (lf 14020102025499227553884) (lf 14020102025499227553884)) (lf 113262784528412)))) (node (node (node (node (lf 1335435) (lf 105557613084712) (lf 1335435) (lf 1335435)) (node (lf 26941055082509) (lf 117653515894824) (lf 26941055082509) (lf 26941055082509)) (node (lf 1810525) (lf 801730896981164040) (lf 1810525) (lf 1810525)) (node (lf 1056879) (lf 9003074048749571244070) (lf 1056879) (lf 1056879))) (node (node (lf 9664831620) (lf 1080971125838446656) (lf 9664831620) (lf 9664831620)) (node (lf 169332575600660) (lf 1116998268757737516) (lf 169332575600660) (lf 169332575600660)) (node (lf 7315693605) (lf 8117306059743079727116) (lf 7315693605) (lf 7315693605)) (node (lf 3522845) (lf 1098976173398753330) (lf 3522845) (lf 3522845))) (node (node (lf 5838921751) (lf 1116971880478507024) (lf 5838921751) (lf 5838921751)) (node (lf 1597507) (lf 1004392886252634124) (lf 1597507) (lf 1597507)) (node (lf 16175194343) (lf 7748371182666264117268) (lf 16175194343) (lf 16175194343)) (lf 3391829)) (node (node (lf 2214830097) (lf 8043645190834743672856) (lf 2214830097) (lf 2214830097)) (node (lf 133605361377491) (lf 122607895986226) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147479) (lf 747687705076613156) (lf 8121147479) (lf 8121147479)) (lf 864780748316999696))) (node (node (node (lf 10000375941) (lf 116559171977260) (lf 10000375941) (lf 10000375941)) (node (lf 131403384971407) (lf 1080963973643681832) (lf 131403384971407) (lf 131403384971407)) (node (lf 8389369885) (lf 12348424200) (lf 8389369885) (lf 8389369885)) (node (lf 1827007) (lf 97861232902192) (lf 1827007) (lf 1827007))) (node (node (lf 1187857) (lf 1135026963804553306) (lf 1187857) (lf 1187857)) (node (lf 7010591510958326464662) (lf 1135039055815114796) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66528037642343) (lf 9002776796880513089548) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457325) (lf 134152767570024) (lf 3457325) (lf 3457325))) (node (node (lf 10268893333) (lf 9150539902853831098384) (lf 10268893333) (lf 10268893333)) (node (lf 5302214667) (lf 122605479002132) (lf 5302214667) (lf 5302214667)) (node (lf 13577312605488510992432) (lf 801722100888240148) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3539297)) (node (node (lf 417827) (lf 9298275989428408090648) (lf 417827) (lf 417827)) (node (lf 64327135043605) (lf 122609103093828) (lf 64327135043605) (lf 64327135043605)) (node (lf 1693419988264583272) (lf 1098968476816900132) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 107212584615960))) (node (node (node (lf 9740061028098481635332) (lf 864786796906020910) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 62125695688721) (lf 1135023662652096552) (lf 62125695688721) (lf 62125695688721)) (node (lf 23623073824) (lf 115454224400392) (lf 23623073824) (lf 23623073824)) (node (lf 17249018097) (lf 6979878960) (lf 17249018097) (lf 17249018097))) (node (node (lf 5570207763) (lf 9297843639466133225488) (lf 5570207763) (lf 5570207763)) (node (lf 11585104751532957909018) (lf 7896161332227578953792) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15906726059) (lf 101164465569804) (lf 15906726059) (lf 15906726059)) (node (lf 3522871) (lf 990907372917112902) (lf 3522871) (lf 3522871))) (node (node (lf 14698111115) (lf 83565836828696) (lf 14698111115) (lf 14698111115)) (node (lf 7315628101) (lf 122606552924196) (lf 7315628101) (lf 7315628101)) (node (lf 16577880275) (lf 9002812830075578630164) (lf 16577880275) (lf 16577880275)) (lf 3375481)) (node (node (lf 88859811120682653817520134) (lf 117653515894812) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1540295949585793046) (lf 1004423677276291154) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 16980599019) (lf 1098968476817063972) (lf 16980599019) (lf 16980599019)) (lf 4496621596))) (node (node (node (lf 13624369291) (lf 878307492936286266) (lf 13624369291) (lf 13624369291)) (node (lf 7717937171) (lf 837769590141796396) (lf 7717937171) (lf 7717937171)) (node (lf 1892547) (lf 6124985642184786214924) (lf 1892547) (lf 1892547)) (node (lf 3375377) (lf 129749620686896) (lf 3375377) (lf 3375377))) (node (node (lf 1677893637) (lf 927820693310341136) (lf 1677893637) (lf 1677893637)) (node (lf 532543) (lf 14965850175) (lf 532543) (lf 532543)) (node (lf 8389500973) (lf 9002920912068589207564) (lf 8389500973) (lf 8389500973)) (lf 3195205)) (node (node (lf 188431) (lf 981868287690637336) (lf 188431) (lf 188431)) (node (lf 16174932113) (lf 122606955397162) (lf 16174932113) (lf 16174932113)) (node (lf 139104933028083) (lf 8117477200926966628372) (lf 139104933028083) (lf 139104933028083)) (lf 3408255)) (node (node (lf 57727649128457) (lf 981890277923356700) (lf 57727649128457) (lf 57727649128457)) (node (lf 51133398278171) (lf 76972793364488) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980599029) (lf 91264163119142) (lf 16980599029) (lf 16980599029)) (lf 119859854393372)))) (node (node (node (node (lf 7158066364012550996100) (lf 131954482479144) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532859376786292772) (lf 138546786959400) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6241869853) (lf 90166933094408) (lf 6241869853) (lf 6241869853)) (node (lf 14093889000144529899582) (lf 990885382684278826) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 3154255887) (lf 963883583041880142) (lf 3154255887) (lf 3154255887)) (node (lf 11437512784544503578646) (lf 1117005965339246636) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16443613413) (lf 747674507178983436) (lf 16443613413) (lf 16443613413)) (node (lf 3522847) (lf 115461069619268) (lf 3522847) (lf 3522847))) (node (node (lf 14429905047) (lf 7084333429808762830864) (lf 14429905047) (lf 14429905047)) (node (lf 680003) (lf 1004400582834143244) (lf 680003) (lf 680003)) (node (lf 16040943791) (lf 9002749779680795328532) (lf 16040943791) (lf 16040943791)) (lf 3490135)) (node (node (lf 4362346521) (lf 9150512885654113337368) (lf 4362346521) (lf 4362346521)) (node (lf 8929206032956583854226) (lf 122607492726834) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130791) (lf 765702101170208804) (lf 16712130791) (lf 16712130791)) (lf 963877532305375248))) (node (node (node (lf 1006706695) (lf 119859854393388) (lf 1006706695) (lf 1006706695)) (node (lf 1071961176664260750) (lf 927847081589604392) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8389369885) (lf 6979715080) (lf 8389369885) (lf 8389369885)) (node (lf 8658067569) (lf 1098976173398310960) (lf 8658067569) (lf 8658067569))) (node (node (lf 26940249612297) (lf 1135039060579942512) (lf 26940249612297) (lf 26940249612297)) (node (lf 9076653868811560468630) (lf 8855301942174068244526) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 13282196226605860044900) (lf 76970511958028) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3457327) (lf 111057654333508) (lf 3457327) (lf 3457327))) (node (node (lf 12416393365) (lf 9150666003643397701648) (lf 12416393365) (lf 12416393365)) (node (lf 129207314800843) (lf 122605479182356) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194349) (lf 909808493555744788) (lf 16175194349) (lf 16175194349)) (lf 3309923)) (node (node (lf 1466531) (lf 113254932480028) (lf 1466531) (lf 1466531)) (node (lf 14295916693) (lf 129757338239044) (lf 14295916693) (lf 14295916693)) (node (lf 136905775554745) (lf 801730900605157412) (lf 136905775554745) (lf 136905775554745)) (lf 878297595049787416))) (node (node (node (lf 1006739467) (lf 1080971124630487086) (lf 1006739467) (lf 1006739467)) (node (lf 35737416605713) (lf 1117024657037197352) (lf 35737416605713) (lf 35737416605713)) (node (lf 843877) (lf 134148203773960) (lf 843877) (lf 843877)) (node (lf 3162371) (lf 120952453644336) (lf 3162371) (lf 3162371))) (node (node (lf 12013707411) (lf 819734300642738192) (lf 12013707411) (lf 12013707411)) (node (lf 16845856947) (lf 9298113881832055013440) (lf 16845856947) (lf 16845856947)) (node (lf 16846250155) (lf 1062950676525318156) (lf 16846250155) (lf 16846250155)) (node (lf 3473723) (lf 990902975675990090) (lf 3473723) (lf 3473723))) (node (node (lf 51129237020685) (lf 954846689523728408) (lf 51129237020685) (lf 51129237020685)) (node (lf 1495245658788495372) (lf 122606553202724) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 16309182643) (lf 945857086750343188) (lf 16309182643) (lf 16309182643)) (lf 3506553)) (node (node (lf 1035923583015338118) (lf 138546786959388) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1761493) (lf 1062972122370768988) (lf 1761493) (lf 1761493)) (node (lf 16846250203) (lf 909817291662245924) (lf 16846250203) (lf 16846250203)) (lf 95668450738204))) (node (node (node (lf 1140957195) (lf 963877535123947578) (lf 1140957195) (lf 1140957195)) (node (lf 837769598262853778) (lf 1080963973643681836) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1925283) (lf 828743704692031500) (lf 1925283) (lf 1925283)) (node (lf 3522833) (lf 1062950679075455026) (lf 3522833) (lf 3522833))) (node (node (lf 83418980732527781374738436) (lf 1080943082922639376) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1581247) (lf 14965669896) (lf 1581247) (lf 1581247)) (node (lf 1135039063399416036) (lf 8707854071681992327180) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3162439)) (node (node (lf 1319055) (lf 7600842268271616311320) (lf 1319055) (lf 1319055)) (node (lf 50033618231379) (lf 1004423674591936554) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028053) (lf 8117513229723985657876) (lf 139104933028053) (lf 139104933028053)) (lf 878285499884830736)) (node (node (lf 90068884532266470469812234) (lf 1080980466318344220) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12765696388745191374874) (lf 747678904554258440) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 141304224719085) (lf 1098969576328527910) (lf 141304224719085) (lf 141304224719085)) (lf 138551552344092))))))
set_option maxRecDepth 524288 in
private def p27878 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b363ba86cc8e7b1d243aa469d8ec61a7232fc7630cbd1c563b187148c3f1ddc30f473b8ef2187a39cc7730c3d119e39e84668d3f1cec233469d8e72119a34dc73f08cd05e634e81788d331a7c0bc468f8d3605e2335c69902f1000e33580028cd319a400146638cc6000a32fc65f0005116e0cd845b0e5a1dac347814b02ca1da42e885ed0e561dd436c828d05ad0b5617c82d485af0be416b42d985f20b621c7c31f071d382e0d38e0a8217113c0854f9586463e520e4c1b903913f4e0d28f60861f193c1874f73899e3dca7aac3211ea93d662af8f589e8f0c847a34f21837e3c827a0c2f91e813d3e1908f4e9e6b0c6c79a4f19860a3c627e8c03b0e8508f6182823c84870c1412141cb8372072a1b8c45306e1080e0de8202840f06f41034205837a0812206c44f08190d26190834886870c841a1434186420d0215cc30305710af618182bc857f0c0c15f439986460e62174c30105d107860dd81e083bb06ec0ee41e38376078a104c1bd041109fe0df827e850706fc14143a186460e821cdc3230735076e0dd81da87bb11441ee42bb86060aea143c1bf050d0a060df8280850b06fc142434586420d121a3c321068d0e7e191839e882b113c20a4411889e1042207c44f081d104e22784129f2f12847ab4f9186463e427c2c1bd1f0912162428f969f9f128c7ae4f3b837e3cea792c3031e493f360968fcb8e5e1a1e3ae8686847f076c0f084b3047d3f2601983269f8f0f2c2c44fc587da162238fc7350e3d1b463ae86d09f8701240c84e0f8a36150a0e6c1db03ba001423481cc9a4b34947074fc1879204127dfc4f909f6121a7dec6390472064200fc0b30162007a193c319064d3eee006846f1e053ee623b801303bd382e32784589a4f096c12e892e873b0c8c1ce4d259a4a349c1db8e0a9a4b0ebc1d58d249f6f10c47cc4fb5860a02b478c4fb38332052c0b24fb1875e3b0a0abc157015206427d7c64708623e7c7d6c19b0e6e059434bc6f30d2d3e660d38f989f5706a40a14f4b9e96058a68ccd191b9e34441d48dd09f53145c28a8486856f0c0c08d82b69f4f066c2188fa58c8e11647d1c5b11f431cbc3adc75d0eb53e7e0cd843108b13bb656d8ae106fe2b8a708cd871d960eb4776439d8abe0e72707cd2d1c220eb47074f9d96962f6c1d68bc09f37396c6a483ad1cdd0e76075839c9e7f194c79f8f8f090d3e6632784591e8a0c327cbc477002607827cac0e1073d3e4e22883f09f23113c22883989f1f12d425986389f1b0c8c070839c9a333e3468b83a51a313e361d983ad1bc53cfe3298f3e9f170c8c1ce4f898956011426180571f0f1d14339c7290ce53e16270807904113e0e31e856b0bd909061828240839f06e425181ce9eff123c2614cff8a46147c24341ff836a01840ff4ce399c63dfc672834d19fd3dfe6718f7f069633a27c0c48f064d3dfe1a88ce399ea33c41ab8ce29efb00ec0804ca383ee07ac6514f7b985e31040f68c6e9ef318fc2f64f779bea07bc72b4f75860215442aa82e89d930d4c1a78ec89ee706d403381fe8df71ca437d41c9807207227b8c3cb1edf04fc0824f6d893e182c2c34f6b8c1a3da61e385888d031b943404c6598ca31b41d58c589ecf0d5c1ac8bf88bcb11cc23a85e49ecb03f40b24f638c860c2a7b0c64b08b53d7e35886a0812f025c32886389ebb06e401d81cc9eb73d6c24d84971da13d6e6ea84931bad3d6607583a0853f0bec14f46718ce21bda187c2f7061d3d5e01c8f029eab01bc1a146bb8eea1aea7a9cd0d03ce34827a8c45b02c6175e39685d58ed61a3a04bc5d70baa121a049c093000e025a0efc1bb03bd3d3e0378344862b0bfc32c82c306293d3617f83149e9705d40624f49829a10027a3c06f068d3d1637787338e6a1cca187c1a7061d3d0e01b8f0d003d3d062e9815105ad178618085e11e7f145431c4f3d889e0c042f186389e77157c07582829e7302b40d680ce9e6f153c243859f0b153cd62588047065d3cce0e3876580aa1a8c338c7650ce13cc62ed86389e5f194c3084f2d83ea071a795c60f0a053ca60f9820b038d3c9e17081909e4b16a408f82ba9e4711c423682db05093c862ae85e305093c7e34587350ebd3c761e581049e3705fc0be82410c5e0af278cc51b0481042e2ec8410820b042c00481049e2f3c5c10c821717f13c5e5f5821b18413c56036808c9e270c84270807906893c3606e80db03211d0e0dc81c88d533c3435446ff816e1bfc3a14f11860a08fa755c4530a4a0dc2357c1bf1d5519b633686ae8e071ca438146ff8042025a330c6610dfd3c3e37f8f0d8ec61d02385c74f0e151ac63b186b09e170d4472a474381763c2a362c4ab0659199633287428ccf199c36247018cca1c02785c029004632f2355c7650d5508ee182823a9e1319142da4f07827e0402782c7630d513c0e0dc81ce9e03032433dc7310a0f1d3c33d45038a0e11ac281458f8db21dd43b3430d85ee0c322c4c58f08da1622711ccb5195208747114cb58432085c1058cb49dff32346da82151b313bf66f88db70436327277dc21d0432332a755c0df0aaa0a0a74ece9d1d420d3c7554e9d86a60d6474e4ead9df63ab41ad8e9c9df70d541a78ea4838f06c40e34ef9806e042277bcef71df2008c0138c749df33bdc5fe802d17d13bde012802b00622faa77ac1a70615) (q (ReplayFast.packedGroup 6 0x43b6320841d08b1419e0d29066a1d7166c08b82a0a08707ec82150e9886e059a873c1150b2e0f5230fc6db0c3d439673b8c6f03e237b2871cf510be1438687090e31b8e07c472450e383ee07d46d450e1986e31440f98c18a1bf117486c86d78dae1cda7a1c06d037a3d0a86ec06d0129436e0cd814d083e3fba371c14b03361ddc2e886e2a1b3044c2cc82a0a1af435c10e821b1b65435e66382191931435686a8cbb0432324286ac21d043636a2869ccdf042e3722868cded1cee085c68150cf8782105238fc597218e1d7c399871f08ba05bc1ea4fdd897a3f72866c4f10be10f7608f83dc9f973f2c22e4955883a2552865c5cf1f0143260d08130a18f165c2da4a7d8226045453e50c5822642da074cce30e6a3af41ad8ee081cb03a40728190a187045485b50c189de287a85fc4f309de2ae2502c433086a106c50250bd843637a285dc433086a255285cc9450116255a85bc647206f068481b50b5800a003c04a44238b9e108c7bc50b3833e0bda83ec11720f942c603690af89ae081a808c5d320211dae21f84ef0c7e066c3bb876b1f01418e0cb863f010a418a832c08520c942b60509065832e40a63bb8ef58cf60312348c64b034a41920bcc1170b3605e436a829e83b302cc0ec82408d1b069481480c68177045477a845c8173052c17c81970176058405c80bd0d1e1a1c09440bb8d221a34343866b017604a2849d09302aa09fa855c49f0b0d42a602181d6a103149484050a78476062c15f50939e76424c14050a589be0822851cfd5016a14947c28370a14305cc16c509f82ca05cc094509d81e606540b2509b83361dda84cc5cf0bdd1dc63b8816aa12f0a2c62150958d2605aa22dc64108b5424e2ae8410a12318a479082baa11f0da4388c7110e61423613a8f40a11710bc0d09086a11309a41318a1ca10f1164842cf510bd93e063208f80a1070c8c190840ea10302d4120507f8aaa3db283ec59b053d41ee00881009fcf3f9c0b050798d0e1a3a81ac4f104c619047e990350ed71cc430d876aa0ef014482d445b886e116a7eac0b51fa9407e078901ea0eb199437b50739ea2116282dc19b01ea416c7cf507188d611ec2c5506f8946072a836c7430396001c2358206a0d71c743974fd99fb20da2834c7250e59419e05080c4a05740ac19350658a1e19fe050867ea0c713bc82450618e361cac22e505f8e66116282ec45d20b73f2c0995059998a32f41a58cc0a0af1c341b45055869e3962829c33320a3144c1b445598ab218e2827c5130459413633286a2a097412c1ac83531ca1412e72a834f1cc9412604f85110cfd3f667ec80c4a08f141c3988456a08b19ac3958456a087052c2e882d8a083135c102503f8e7e1ba281ec1a304be021c800503b83f60b6281cc73308a940de22e8fcb026140d63258f631fa540ce11d82410a3e0822818c14b205f059c816c5d50e5a115a815c6a70df940a633d845ca04f1aec33b50258ba60ccc2005023814e0daa810c5e30829407e0a381649ff7066c13180831fa63fec3988175203b141c062501b882a104c80cc3910899405e0d480cea02b00dc0475001861a400406246e589de18fc21f814d0b9e0ccc2f786e508011dc6348868702591a5e34b8770a027059c34980c4a0230544200500f8c8210cc27b8f808edf12840e546e58dca1dba7fdc19b1ff540367f285388a7b05642f184128a6f14f430b8536a017066c22c50098332400a184c309200f1bbc802c73308b9400e326830ca00319f43774fff815a3c427fec5830c213fee7e985d702cd3fe639986c09fef02b47eb4ff59e8a11627f9c14b02cd1bce32786f29fe301bc04a4fef82ce3fb62eb84589fd717642094fe9811613cc1114fe78baa1a127f2cfdb08b93f8e34586ee9fc314147074fdf829a173c1bf83fe9fbb143c29d4fdb8e661d427ecc70d0ced3f5e28d8f109fab14947884fbd8a2608ba349c5070d253e0622c8f638bde3d4639f872c9e7f020c0498c8c9e5307bc6d94f1b8df61a6a780ce4b1c820d6c65d4ef58cd61caa764c1a5010e3c0422c46698cd21a6a710c1ab1e9919fe06285390cfe1d4a693c6b504451de66d584991b6d1dde320843708b11dd61d58d3a8ee7331c73b82151c411dae3a485388ed3146c11e46e385b21b8c39b40eb81d6157c142476383763cfa3aec3051f7908fe0dd823e8eab066c7a8474f8c8e11623a6c2591a4d055e22781568e6b0d54764472980523e0217bc2f71ec506060c08f1a8d8b0c6c362472789223ca2116c2fd045907f60da81fc865f0c6c19742a185f60a820ebc1b303ad07560d981d4845f0bf4117429d85f60a7214dc2fb053508c617e823084570bf41154279836e09e2379c2f71de90c2e17b830a86130bdc184438d863e0e32196c31b06591a6637986988de31bcc37846e38de61b8a36bc6f30dad1ae637986b88cff1bcc33f41798e6a05e234ac7350d291c4e39a87128dcb1cd4393467d8e6a19f2345c7350d15000e37280028d4f1b9435346758dca19d2334c7290cd11d263a7874c8e231d3c38846bf8e9e1afa35bc74f0d6d1c663ae87188d971d74365471d8eba1c7239fc76b0ed11c963b587248e2f1dac38b47098ed61c2236dc76b0db51b263b586c88d6b1dac35a47398eea1ce2335c7750cd51c8e3ba87228e371dd438d470d8eea1c3236cc7750db1) (ReplayFast.packedGroup 6 0xf048c84bbd83fe46648e14b7787921112351c56f15e107fe7ed8b4903fe2d842278453068211ac7ae41ff9fb6057c88d8b770d462d245c081ff233a2f625c0c4ab179107fe5de8b93170212440d8844f08a607fc2648340977b2e4c5c0802d0d423cb458846b1802a04020ffc31f0d621a740ff854d0a8e0b4c5d08bbd17cd1a8e351835b17112dde7ed8b930d462dda5c0c21d04222e0288dd18f1fb51a8e7ed918f02be46c4351866503e612448e091a522362d228e0d1992382470e1ad835d177547065ef8359177d46661e49198a37f02dc1bd51bd81be04028d8c02d0922085c0f981c6927b1144227893ca0eb41d41934fdba36246647ed4bd197a21bda8d8cfdb079246c28ddc4ad008607bc0ea493d926a24f41bf893a9e5b124479651b9889e0f345af51b789ae08228dac3c3231146ce2558b568717197c1c5869ca3632d041a78b3ca34b12ac59f4fdb9fb60d648d24bc389562f0a8d7c1f7171d46b63418130a34b0d4c5db51a389562ed28cdd1a517ad465e2299133098202dc294837a9fb73f6c5e6515189562f1a7edc34f17752f967ed853897c707cc59b4bdd87ea45425e8c665097d2ef62aa8baf81be0a124d8c49f0c1645ba0afc9b102be0f1c8d1415f9362057c091845107e2171c5d74b478bce110a596c04709620cb24d8c44f177a465c5e8834b17ba11145de919717a20d3c59689b117c62f948d6919b168d46b65de919717a20d2c1e48bdca3573e842dc51a98792110a347c71d0d1d469e08a81a10c8225567e6845882bf25545e8815f069a2ef28d2c3bf231146862358208a25b11a4896519b851e466a0afc15f17c646848c58bdca34746845ee5195889e46528d0c95517a20d2c5de415f87da057a5cfc609078e2e7a8cec451089e114c1a18341002a11ec1d04955889e114c4aa8f5516592e7e22784429727113c229807909c20d225afc60d088d2c3e2aa828492ab25548c78be292ab0d6c5de415f889e057c4aa85e7089125564aa8be3177a26c68cb834d17a1029630b84588147028c052865e93431d6c2dc4955889e114c8c78bd112aa26c419989a092ab183c0af462d89463d5a0afcbdd089e25545ee862d031e189c0c18b9f168e46745af91a10c223e5c5968b93019e2c3c0af80bd118546868ce8b5f17ba182c2518be31eae0d74596519d97ba4684305919d17c546865cf8b47051e2f928cfc451089e461a8cec35717792e7e78e919f16be2f948ce8b2d006e040406f828b173d46768cf8b5f17ba468420f844f233a25da8d0d19d128d467e316862723263f3c308519d842e2e4a4aac955083e10dc4d8519b9f2e2d7a827c0a7209d46662278444a32f113c2298f55231e2cb41ad8be28c3f3f6c29d45d38ba6187c846503fa07e17b233fc6fd0cea19fc88e4b1f963e2cb28cac60908854626228844f23113df606f8f7ca323154c7c8518981c20e6a8c3c3231eb12c7e58f876f162e07cc58e4b1f891e46448c786f50dee461c38a8665165646248ca85ad162a2c7c598876f051e2c5a8a6c4c1229a015258fc44f08a6182c7b68f6b0b1211ec2a9855516560e8c5948b1f22a20fd41a08b268cff1bdc33286fd0cea1bd433084ab22c6011426080550a1e098c0ce867ea32b0f248c5519389423d728c8d18f230e2cac8c583a307920c9c0198b14a31f113c229918d89aa0d028c5c44f0c1e110a8c4cf7f1649461e1a58359164d461632085f0a0b3412c82c517f886645fa8c1c1ab058a3d328c0c42f0ad245fe3a7917d9f4216d24aac955129d3cc63298f30a2630394898517b83ee446a8bcc04703a9300e601828b051a2ff2601cc03051e305a8bbc2db1f0945d616d82a304fd45ce16d8208a27b135489e51718bb210328b7c4d70a0945b626b8500a2d713541a2516989c20d1a0a0c14122cf04e40c8516585b60a128b1c4ab008a0cb28b0c2a303c1457e25690a88d5712ac26146638d56198a8aec2a30505456e2d483dca2b300b40138bf2a2af04248aac01501293e562018f94a29345242da51538b8e3daa8a8c0d90a9a0e3a8a7c49f0b19453612b81d4a297171c2c551498de21d828a3c3c91edd45163068588a28711ac23d85848cdb19b437e5141801244fe00a808ea27b183c282513b843a071a89cc0551f0e130289bc24904be2afa89ac4ab098119c63388326a05700d481581c6a26700a4193867100a944c61de8f8a8d371c0c34d512f82963eba896c4730a0944ae5058253142144a623984fca24f11ec27e5125822a431c78fcf1f0259448e29484c0a24313547a7511f8796182c2c4511d808a015a7ecc4fd0d8b11ec2c341e3850209fc23a801103c514ae014835b069a12ac02286a10d4a1a8c33086730cca1b1402b805509820674050852f0a563f6288dc52f0981446682684c0a22f133434e4f4789aa3d1a88ac00f011d444e2018f46a2230edc193510f89aa13f2886c5550501442e18082ff05d944260368202a20f12ac022832e9eff12ac7bf510581c2041a881c28104fe440623680091e0543fe17c85d10e7115662ae8558a1fb166413a829ca1f717442f750f9810a065c0b350f78af6160c67f5051814e4142842c6230c5e150a3bbc41d0b9e19040cd90850eed423e0d280a1211e117287ac1150c8e43ce0d08fcb9f9604b2878c1590bc61042843c641210d43be040814902cd))) (q (q (ReplayFast.packedGroup 6 0x19d43538665038e130c10c85ad1f26048c223d11d15fd0fd607783a5099e46e45d64387a3722d721a4c34903fe0e042678b19169a00dc1c38b7505162d9c5a48b68870f2c545b4434980be03bc5b5848f08ca0c9c37e86750a5a0d245ba83f50a8a16bc1c385ad0b16128c5a68afd223644721c3c0ef07ea0d245ba852d09522dbc228844f09722ba41c38aec87eb03bc5b58465091e0c9c37a8715094e12a45b7838f0a5a1bf4340844f0b5e03fc21483f5088e2dc22d7c34916ea14b40918f930973171c5b443f581de2dac232848f064e1bd438a84a709522dbc1c7834916ea10a43068b70869303bc5b58465091e0c9c37a871509522dbc2538547071e0a3c25c8b4d06922db41fa8b710c1e0d345b944b996d614b425c434981de017c5b58465091e0c9c37a831b007e113c2298b9316ca06d47f1869d16e613242508349000e3c0a25cc44f08a6110c25c8b708a5b14b45b883c716ea16bc5b9828f0ede2d322d7c4a916de03bc5b58465091e0c9c37a852d16e20f1c5ba85470b5e0d345b645af80be0c6c01f8b93231e2d947f18b728a5b2dac227845309730d2c5b6918f1eaa2dcc1ae8b188953114422783231eb22d9c25c9191095112e6228844f06463d645b383bd09530a345ba44a788a2113c06b80d516de461c5b34465806600d41c08b4c809b0a8c31b818f009903be02f846501de03e425383a323220ecc1d68bd722a62eaa253c3a3232200c42488bb9160a0ea40fa8f89177616b47b540ef88ca03bc1478bc081df11940768451089e0edc7ce83231eb203ba232c465094e12a45aa83b716c512a61d180ed08a2113c25c83b709523e7225cc3a308a2113c5dc84a9873644047c844a788ca0e8c8c8906f16b511961d683a9075e2f045dd91531749118e251914a88c32d8c077c2891745017e02f848f1769017e5da831900be0e8c077405f80be2d5c1c0846123122ed2230cbb5063203be58387290dee199402f8b57007e1dbc077405f80be2f2c5c58b07007e0fdc5e4828b051e2e6c7838ba687ef009c248917b04321d1c3538f2c80bf017c2678b15174d017e02f8bc507ee0eb45da43f787ee0a245cd43f7960e2e9c2e3805f178a0c7c248803f0aaa2ed439486f70cca3db4077cb8b22f62f22031cf5f1ee5017e02f8bbd1795017e228844f06463d641458b9a809b0b6c11f40418dea0c9a01fc4ab160e12ac8c58063179600fc0ff8381099e2c948d9813f006e0a2c8de8b9a807f12ac0318bcb234600a457b84a908be118422783b7051a0c9c37a86fd0df21c5434086750e7a2e6c8cf8bc5007e035c1c680ff071e053402084b90aea179c215844922a100fe255806317960a345cd919f178a468c014845f076e0c9c37a871508c203bc1c781270956468c0318bcb076e0a3c8d980ef007e2bdc09284a908c200a422f83270dea1c541468b9b233e2f141c683d70e421a6438e86f70cca129c2318465029e0fe41fd865f17861cec8c7804d0b5e2e0429684c6807f00a422f83270dea12ac2318465007e197c02f81c91649018e8c584ab234600a457b84a908be11842318465162a469434783a3078e0ef41939151178a1bd406b8715071a0e3c1fa83f717862e4c8ca8127024a0f5c3908699007e197c0318b7aa32b12ac34783bd178a0f1c8a884610746462c58a91a501ae468c014845f064e1bd438a838f0dfa1a0420f80fe8d1f12ac8c58b15234a171c8d1802915ee12a422f846108a246441f88bc502460eb406b83270dea1bf438a86810cea0e341c780ff029a01040fa906f2365010602d8057032e010401f868f07ad462e2558ba6a3130edc1d68bcb23222f128b9c24121613c1e267813f1e0d448e021805703aa447e782866ea23707a40fa8afc9e0f133c06f8f07222f00dc0804f0783fe2c7a776c47b08da14125f1c06d22e52d2606f8f06968301b410343c5878a2eac58ac5c716292cde0f981f515fd2cd62678b3507de3c7259ad11f099d2c6e33a8704962b04fc1e58f92878b0f148c444cf870207fc0af8b1516663bb45a484cf09222cf401a8b1b0dee199437e86a7093e2f8c59a8727166d2c6e2278f4716820c9c1a583a3232a2d12267cb4b1636113c0ff8b151dda2d247a38b41063a057c1c08b33092206c48d28b3d006a133c235846d22360c9c37a91170d39446e1d183ab1f222d0a267cb33006a2d2c58d844f1e8e2d0424884cf064e0d2c1d1918b1689133e2278f4716820c7424881b1234a1bd437b869d0cca133c59a8be38922469426b8be32246140288bc4cf166a01b4104828b05b62ce2776c1ff162a113c2298eed069a2cf27aec44f08a601bc1a44eed9eaa2d021c0c93d07023bb47cb8b489ddb24f459e893d08a60e042278f55069a2d0258dc451089e151c2a48b43230e2ce249ecf5d089e11141e48f5c87033d740ff8b1507923dbc1c0484181be04221c0cb25163e2cbc0af86330c4e060c7a68543163a14bc255848b236a2ca418f818f08a2060c2278af9019e01148bd87410cc20cbc1c08fe307922c6c776893d1726097c59384cb10821a721c0d1b51652113c2a38b31070e0e041e68aea963f2c7c5914fe3836a122c88b4f5d9fa23d727edc12d1fc60c2a7aecf5d03fe113c2298b1516922d147aa835116813d760ff91931f2e2c525dec3bd232107fe7ed918f03fe2ef41ad8b3c97b3) (ReplayFast.packedGroup 6 0x33a7c8cf931f21438e70590d19e8a1bca7e1c64f1f8543367c380549f2311a42518fd114361d0c0f681f7000a31cc6178f911819432e07c87c70d0e418637586f29f273e4c830846b03921d0c003837519be0d14756508b835a3d3283fca9704ce2872830c09306f60db47568cdea0bb314c05e8cdea00311ac2349000a0a72aa42b58aa6a09344fc0805001a0022e9a3b8c1950ee14096812825704aa242a812ca6904d62412804c093200343745ee4ee186663b827c9c4a308d23f440e48743000a3e4c188900903be3dec800500988d2128c7e881c90e8600147c98f39200f14941bd500584d212f448b500188d611a42938a0b04ae23b405780ce9ef707dc7bd4fdf87d628527c9c5311dea3e4c12a8267141602b406781931f87401c1854f93942207dc6398c0d1ef63e46146916118913e268d5845c9ee703e44ea4f5f84d2236a7aec46b08d218d45d180cf0f9202b42934f59970e0d346ef4f478b3216e2798cf311ba20d446e64f31869a0d5c6ee4f2d8b322a0a783c25f04b6291a77acef51216099c4764ef584d209ac5084e159c2a07ac6384d53943e09a448c4d4f952a13bc54c4bdd815a08ea5e4c33314312f1639887490a652f0e1298a70977b297c1308a48975b08d42934bab939a09544e94ba786ea149a5d1c17b030a033a5cfc0e305052e6e0148b95808646ec88f8054971f02f44764b8b943613dc5304b8786da3d3a5c2c115206d2dd6235846916e92e0e13089c69703099454a4b7b80861bd437e86f71e0a19d4332914c96eb08d40ef800f040d0a1e236846905464584008828696e72ef48984b718342417205dc1a101752dbe12b904896db068c8004b6b8c7a46025b4c48b22f514ae24a852a96cf10748654b65a1ae43425b0c63f21992d260cd90e8966f190484541fd960607f239dc19b0e751a3e0d2868e894f107c2534b29805a44ea592c48f1f912c761808f309633029c829415182a2409258bc4251fbd07360dc81cc80c308540304b158cb63d321eec5a907b92c460138f2c961707bc8af4b07806a4562394c3190e5124f6076893c9607093c124880283fb1e1c122878c80c3018426681fc9603100c1a34affa066080a57ec599053d2be603680691e210dae22c871106d52bde32584ef15eb438c84d4aed802a0024066808e95d718bc31585611f51075625681d495d32ba414582891ae92ba66a7828f1d1527d64fa8e97051e354a4fac28b0512362a08ccf8f03c204647e149ad8ab20a123e4c453015e06423e3c19f02590f761de83dc8e77107c22c47218f8e1f2424346998d3203f407989928d33252c07c89f48a3b1474243468f84ae027c77a8fd28d0313c431f85388c6f098480445af8142143c1b5454b80ee10241a3452d80da0822264c6250c56184225fc14b0c8e066c20f84590e5e1cac396875b0db217542dd8f41051a059225cc659230512a620d8fd2894f05341fb4465a0d2115a223c19b02c90fee0d290ec87ef066c0b343d383323fca1e5c2eb22050e1e32390c686932f545c98b82865f191c0d0906121cd0496147828d16a103be2a1837a809b01340778bbf166a01340778bbf093e41bc5aa860b05122e945cc85c701ff15542c340ef809a41bc5aa803f160a0fdc5c4404d869203bc07f804d162a133c83784a7169e07dc57d404d8aaa0a8c14182810022013207fc3cb01df03fc2478125006a0cbc59081ff01de0c9c37e86a723622e1a197c125006a03fc24785c7162a133c07783270dfa1a9c144832f15f244ec580907f16210cbe0928035091e017c58a84cf01de0c9c37e86a7007e1bdc33284c1038e1bd41c380d7036203fc18d80452266197c131807d1639049607f805f091e049458b838101de00cc57c83270dea1bf437b86610cea1994223412580be00fc24781ff005603bc19386f70cca130c26086450dfa19d437a87150cc20e1c06b856320de2bd457d804522c6447419791330a1e049409383d3218e02843ab87610d321ce41fd854b071d111e01f84c3098219142b18045223a0cbc09383c5a18e40143af438781fe017c2478bbd0ac600fc59481ff005603bc19386f50dfa1bdc33086750cca0e1c26184c10c8a2c2c022911d065e439c863871b0ead0e1e5de91af161503fe02f80ff070e00cc0778bbd078a2c2c24783270dee199401f804503ee465a1e2cbbd171d0e1e1e284ce81ff03fc1c384cf166a2c545d843878c5a03fc2238465070e2d82232c62d08ca12a45cf8b5c8953113c7a3834b16b1119607f862d166e111e019848f01de0c9c37b866500f600fc26184c10b5a14a4223805f007e123c01980ef064e1bdc33284c30982191437e86a716c2071c33f8b10888f127c7b6860b224d0e1e0f98b9481ff18b41c38b15099e00cc02f848f01de0c9c37b86650dfa1a0437a871501ae171c03d8349063600fc7b5844701fe048c23284c1059a0a8c2538b5d16a22f740db854d16b21a742648f5c894f07cc1448b8488cb14bc1ab8b90888f138c31986270a8600cc24783270dee199437e867501e611942978b4f166e111a232c03f089e12fc1fa8aeb07da26b21fac64721b50e1e1c383cb970e07dc5814387891e00fc1c3838101de0f2a1c3c05f091e00fc1fa8387099e0f2e01983270dee1994260852f170d0e1e1e58357070d0f2e1e5848f007e00d419386fd0dee)) (q (ReplayFast.packedGroup 6 0x171c38f4da39b46083464d51e7841e36828cac0b1232946ee529825b12691aa625691bb0d5213028f2cc2123bf083c60951318436083c6454c239806308a70ace1508d611a48ef83750a4e44c48f1c1c91e7144c60e49130a3bf0f941f5837523bd47868a68adaa3bf11ac2348527094611b431586250e860724003800917463ce41a28f8b082a0bd422286109c2b018470a91dea2fb16642b7917d08b9477e80389228d4715ac35151dd9b1a086c6434d29830a34a411d51db82b20bca491d1db11fe091449151db8492096c51551d991a609244c151d785ba0a128e9c1a123a544de89b892f048e248a8e9c5990226191c8e951d584b2091455f4fc39f86291a783cf070e9a23fa70ace1500c1474e22e872f239f1a1c368875b239d47460128b94a39f2bf4096828d0b69473633780549c2b09741318261039238548e183111eba1c7e48091cd0c8a0f9c1f688fb11f215bc1c3871f0ebe1d6439986c908aa0ea414b51cd9202231432281a108ba1cbc36591cb11f20f7c47d90f501e623628e5c0f90ade0a5a8e1c8f5226344c41684e1587ca0fac1f791bd06220b0c7ae88f111f22314089864b034238528deca431482257488ac64b184f068407bc1151c290186613806101ee438450d4f598c7a15ac2da40f780c2309c07b8f588dab436436a87331f8b191c137c1a108b903de188846b08d2470c07b8979058209bc7ae84a506ea149c05f8bdd0a5a0bac7e2426f943611a448a826f183e07ac05e8d9719320784002911484df11a40f681f71842306c60881e1000a003c04691bc81ef286c235846901ee149c538824f06ea245207bca1b156a0c1c2448225239602dc13786c30df6191c0d0845d0e5e1b2c3ad84a50ac60a5c2dd80f901ee07dc1938c1aa397286c48a80511842306c04991bd86b62faa89dc58309493e9654a911b12f13d660308f59152a286c1268a7104ca245405686350c662ad416882c9227619240d4811b00f606440a289db05da06640ac830b155e1bbc34a842902cd3d6661382f50afa1292030cc271f22309c0308f58971f0a346c84703942a1ace134890e80c30c4423584690c6a18cc8e58225237a12e416080611eba02b405f8bdd0a5a0b848b340bf8c6a18ac319862502321c0c0f040619c020184359852f183e365c0f588ed141a02fc2cc83ed027e28546e98d1b0ade0ecc7d246b381262e3a030c12308d22dd40f08005007a003c0468b8f0a5e307c6d08c99017a008c03080530ce61aca5c7cded1842326c8028b8ea39711ac234852706ea47068e0825104d224128dec31108d6472c29791bd1eba2e1c6efcddf069a374a8dec52f237a13bc6a951cb984237b40fb91caa09300dc82451cb92ae12947b88d1d01e626e28e4c96904a2255a8e3c113206d3cd627789de8e0700148d846ad8d5a1c0c79a51c5855207828e1c5c709494706476825714153d666138f58a37b37b42528dd30c1a0d5c6f34f5988d646f46f68dd306b63d6464c51bd8c5618942978531184207dc50881a70de61bbc3998459082e10cc2168a1f23673ff450a51b180d602528d2c6d121d5465e0a583f6a27f0114899511f952e09545394f919b9214bc6e34eb7804a306a694c2e100ea40ca613c6250c5e128c6138d291f22447c2e58f4d156a06ac4bc89db01e63adc6b1856b1f82132455b4f898c8e3e2288fc3111436072489f4f919a522a5488f8a1a9a53309c7c886251a5246948459196a35f231c1348956a34b34a47c88c27232e1d0c0e4915f007602b406781930352468c6b180f31f86274a8d1c95704ce25ba8ceca7904ce28328cbcea30126465a8cccea3232f0d6c66e5001a0023d72694cc271a514656036823aa31725bc7e18199128d42260798fca9c2b117407c8fcc9a53128c2368fd10e86072400280091c2a0c446948f5d211231c4605856b051a354c62390ed85d60a12844c46d094607243a1800921123d744768251200e2412844c269017a3414667856b050a3c8e1758a1e9c2b072477a91311e4534a623683111eba380416182831a52311c638828d1815380684489169a5311b423481e10506333c05e88ed03d63854694828d1c01333e6828c83051a333a791c743001200140e4862f1dea0b1c5d18f5d02fa0bb487682bf1e462f748afd15f04aa099c505515f942209445344c279f2214bc613915ea31303cc5b851838b3216d28c0c0f308ba1cbc39686870baa45ee096817302c1457e251862f0c4a172c55a8a1b03ee457c48a908b152a447e0e4911ea2bf18941328a951e9a06ac323897913b62dc485b80f5022a456655283df1555309e6138f90a2a32a548a6c1a71f85452e88d8a94a24f03cc4ed4c278a5e128c7e88a1b0e8607240f681f7000a0024613912722760c4489fcf5d122a093c8038a70a277286c54a82d104ca2454898c1a91eb9449e161911f1529309e236846903c20a0c5ff8c31051a309a88fc265122a3e4e7ae81931f853e467c88f931d69446e0cf8fc2a20718d43198f0d02013e4e2518ef308d23f443a181c91b1200146818c6f017a3e4c5d18f5d032606b417690ed1c2607ac7e18a10a1db11a43158b7522c20ba27c9c8ed03d60a3470991611d293e467c98f91094618bc31285cb156a18ac75c856b0ade2adc552861107920fb44ed8d6501e625e2874c1f718a53d767ae90e78316) (ReplayFast.packedGroup 6 0x7cc03d825107820bac14389cd14ce1b5e3258689833610d40a58fee850f11ac31281ad05d614b4845846917ba3d4414391b1006e1a22345c1c11806303c1448c4a8d13311c60543c1826609440a4806103e207940f981290a120f044e68a750c7e13bc5e2909a878318940d6908b00f611ac31585090a4a3d3c34586d70c96066c21a84590e5a1754253816702d22acc0a280fd051e10543448aa9078231c236bc46b0a4a3d3c234862b0dae113422491db082a3d441e183c117fe0a3c61846d7886e31a2345c9df1e6a192c21985330ea21d2c399873f08b217c40d0856b128e12e44ee4689a3b6104a0aec29b14fd0526099814902ba2a540d3864f0616276c377873308b205b63158625082e10c430885831549057603d846b0c56099c8af85250c96274c0cd8f4f086a116439685d502d20fdc25381451526104c22080fd151d0526030813302922a5455b81a70c9e0c2c37787332136276a0a4c1f304ce2a64325850909de10cc0a3c53320721d42099c12900c2286c312815d2116284432681a7028e04cc4dc4147a2be14945098a11034e1934402807b036212243158509143e26e421b909b1f221cac39680310e1a17540e384a716921a8450c8175028a051c0a4836b06d2197c198832b082a104c80c8a1682d305a40b6816a82bb01ec0ae8a1b1372192c0cd868905d6283c0a58fef0c56189420b843123651a2603d89b91436287c21b8689143a15ac57b4689943e066c1628957033303cc7c8415d9436284432682f513720664099c30b0dde1ccc22c81330862160c50a413388b2426c20b84c9143d04a603080931ebe07940948219196a085c5ba8ca4825304cc7af81f103ca07cc38f8525052211b4312862f122a2a74050815d1e9a05f40d5897913b603cc84f8129156e29fc17582bb175e358a0aec133122a1c7c2928a9d1ebe07c40f281f30522276c0cb80a102ba25e425c82c1156a3cc453f415d81e604a453f82c3156a191c5b84129832e0bec08981290d061a2434386cd0cd6141c39782a1018218540ae845882673d7c0f882910c4a09745c081331e9a06ac3259189235d04ce5c0825d04d207c40f9846d0dae158c09984b905823804483868b0c8a166417585b31aa61d7c399909a8267158c134825d170207c40f281f3235e03cc7bc89070586380432281328daf09a412e81f303ca2e0477a84b90582380448385990c8a18ac312819b1f46354c17586111212105c87e86d708b13e8e2b58fa321353bd6134825d03ca2e040f891af1ef2241c1618ef49ef30654079811302521a0c34286cd0e7e0a6c87582a1051609d4488861912120bac6a98f79082e10ac21e8913121e0e448784c478512311a345c909120e0a0413a8c46826716ec3af868b025f04cc0b7812e9ebf1c7c1488f5f21d2286c10c8cb5042e2dd46948cdf046e18d43198311032204e44e3896301e64702874c71f044a07048748f5f225e0a428eac0851f2144be5c0912f097228748ea82eb0b06283c50a814b23cb03f47d751d58ac643646a9512f9702255c07988ed213e354c175857d0b06283c50e912f1429427e0cb843721363e44397872d017a1a1c2ea909ea38b05cc0b251c19ee23212874c219196a085c1318b6519d22dd46528b9b1e2d436621b8af69ea318ac31986250c5e37643ae4e3184ea389a5b0c43721363d445b04be3a1b20a3c1448e3117c63a6286ccd8d1a660a2c29682db1aa93e4621b909b0bae05aa7afc1c109493bd65c0825d235e3804079864516e1376e8e18a1497032e0412e8f5e9703236413189b88e3f248c8e08a1b122a093c53842918e9a3bd450d8b811229018638f80611f22376c1484de99202098c52f4ddb8c4a422c8038922852337a43a68f5d035205f40c98753044a02dc312862f0946172c5de829121b22dd46ed821b17e2328466e8cd519462e6a86cd0e90436083c656429184c2097432289bd12ba117439786cb0da21d6c14882bb1462166486c85b903a214bc6ed429184e603cc1484f918e3e18947c8908b0125470e131825d11f144de89b826104c6092c48f4f9180c21c7c0e48de99f221d4c2928de8a26307845ee50e99d6a43a464d4ffd809607827c4cf8918a207b46144f8983ee07ac7034ddb9d6a314c7528f7b173638225decbbd04b209745724da3a262368a6dec4f716cd344e6ed8d13051a36f27b5c06f01213c1e6ea821b1925248e491826304960974477474d9e0e1d34130826311e90f761ee82cc9e6316647c44c1f886e438a3a9cc1f04c2092c12e8a248d731ae43a94e1582b20ba26f4cc9b04b23dac5ba8f13238a13dc57384a50c1a378264dc62b0c4a291c379864f034e1bbc3998459082e10b42198a531ffa298238fcc9b0e3e3854030846b08d22e9c235852523863ce47a784a522a637867988de11baa0d2c6f451c38a4a470c7b58b751e2612948a98f31238b3dec6f651c3a29a291a7b5d1e503ee479c6f64c1fa3aa291c1238a2a982330440f68c1e9bb3012c8e24c9b9c2a018438f80b708d611a41ba85271bb2326c79c4dd9894a171c12e82612386326e279807b1842122425291531ee2376238fce1500c212942e3871f193623fc0498b6503ee3c5a64dc4a51ed6024c0438c9b192e0d5c649471f84c6097438f84a49bb309746f68dd51bb237a468e853100520ecc33f8b248e3f)))) (q (q (q (ReplayFast.packedGroup 6 0x40968d7825d04c6231257ac43715e93d7631283d31f8606b4845853108d611a481c825d204a0bac7ae86d6a067465481946d7928a256c85c86d6a07318941e98fc3035a422c298846b08d2409417590391ebb0dd41608f5d0a4e02fc2968bdca073251c4b6864b033610d40a584590e5a17541fb807b1eb940962818060a03315ac5b04fc3a00e1c7a7d6cfc3138d2506530825b12813dce07980f913fd198e0798f728253044c343875b026207dc7a340d3a3a23f2a032c1a10c961174395870d11da20044028a0d211e02842d782fb02264314624866b0252011c7e5804f01a601943314fa38342117439685d501e63f2c5b88173017a05822e9c2fb0ba5376e7d68458946b068451a80f91bb528d6325845d0e5e1a1c0968113022a28d2298c5311f461c7a800c6250c5e3f9e16185ca9b4b36941068c9c9f87276c12d88e69f471494298837a9f2723dc1318a129bd3380412e8de89e63297c1228ac68a6311ac23485311e61380e0568625035a422c23584690c6a140c7ae82eb1c0514c62358469174e02b403083d30a0618940d682eb21160b0c29881230942127c23584691eba01ec533852d17ba0a8c7a8868b028a30bc4e38bff1ef3191c52f4c2f83ee07c46174f5f8296300a298c62507a6422c29882c308d611a4798cba70c4a0f4c0d6908b00c211ac23485031e720bac0a4852d000a44c24fac9f5185f30bc6df8dee8a6311ac2348ba7015a01841e986252116048c1668503035a0bac250849f09c611ac23485091e623ce403d8a670a5a2f741518f51149a1a2c0a2853103ee272421a80f30ea93cd6556864b17093cc605680610c4a0f4c0d6908b02460b34281860f05d602dc250849f09c611ac234862b0a123ce45c38a670a5a05245ee8007001200841518f5102b610341be8a4d097a1a2c1978ef595d2308e022910716372c6c02a468b8d16308a2f5c5eb0c3216d249fca5f04b624fa6cec73f230932466ce8c91041632b26cec217041a3672770c20d19253ab652f89c714763a563238e2781161a22701c1490a5a001411f8bdc9b7f0a341478dbe99371ab40944c718ade38425e1c0f90ade2f0a5d7c641085e1162566c42d08ad29360d08a4c87a72b345d783d304b2069c7e14baf87a62b340b689da95ef05cc3aa4ad59ba607c462d4acd87a6291c0308acd093e12841f283eb07de2b8456d8999022a10b40d084570e5e1a1c098812d03e207dc6f783b71ba52b361e98a95177a191c57b829100c211ac2818c7103523d745c3807b0a4a2b5431589f909c6066c21a84590e5a1754384919706c62b341998baf15c531c61e980610942291c16890e08c9b044c57e43d380c2138c28483d307ca0fac1f7914d0c9a09748de464d94222a448d1864b022a068481b81f714990f4e1488af70a4a0184235862b18e20984133864d1426140c88d91a303523d7403d8b871372069c271843508b21cb42ea870907a60d8c507833314322ebe0ac8bae98e30a4457b806118e209745de85250c8a140c51f84e308da11ac3158c9b12ba06a41f383ed1eba290403d8b87085a1154396870906c60ccc522860f1a27104c20681551f15326e2928a3f0c560684623872d0baa1c244de84e3011610d41b18331066629145d7814507ed31c603084e3142241fc25e8509149a066c4e94c498342437a623c64b08b930c63258454985f27d468d4ae995d2344a601c1951fce04b25ffc19b17c710d47f74bc39a6a082c68f4baf8c1e104a57bcaf7226e409448a8bc3152905760ae875322be2a541268a70972b03cc0b44b759a52064257bc46b08d22e9a559c045153b433489a4a67806e440a526c64b178a11723b2d07902591d2e07381908cf73ab466f8cd5069a3362299c34d17e23d3c6274429804e2c4402287648783047c15e4287832a0662138c5690b75075613a8908826719ec0604129896245e2030c129026601840d68f5c838b039c8eb4061826604a403081c5043232d410b8b75194a1d4c11281c116ca079405b81c11e2e009c5ca41c5826604a40e28f93152905b632781a702d90716099812900c207040e281f303e2099c8af80ad0a12033c0c981a912de274c325843520b6116454787310e9214cc277913b1531071650881a70c9a26e40b6c43521a211620aec75322be286a099c06102660864105815d03ca07c40b6415d82ba04a4030813308d611a40ea8ba70c4a06b484583070416086405b846b08d218ac112852504e23d3c52686c3038a19cc4e38149006e2f8c1e089c70a5a0b841758287089a433c22443c1986634cc079805a83ab0574030813304160864094846b08d2092c5d38625035a422c05b846b07822f74800852d05b6008401b842903aa30341448c4883ab010c02a866f1e0a075474a82891b1110a669582891c050f062348b751ea246c4002803722c234cc1448e26850f104c52d84291dc105760998061038605720b6cc3316ea30ba0aec06102661d4c64d852500f60704235862b04c209744de864b03363d3c21a84590e5a17542538167148a051420984a50ac6183457b8a4a829302548d8806d1ea22f72099c14900f60a1c09982eb13b62a240cd816d206104ce1438061026607940a486250252422c03d8ab713b6066c84d8f910e5e1cb407982890da217544bc8b49058205cc0ae4287829204a4030813303e2) (ReplayFast.packedGroup 6 0x19628d891b0a4a142438186470846200c50d8f9311da201c032908f21ee13242208bc888470684381901f0e5e1d6c32383df123a09a4802891104fb165c2dc40658a36246c0d085250e06407c39586470a3e148c11280610a12200c50d8f93100e287c24383df142e165c87f8a0f065e0df40d0901f0e5e1d6c31585090c5e0e1c032856304fa1582138c2710a36246c2d981a108460f942d788091556276c08a890581ea10c489d45af8a3e148c0308803100e16bc2bb84868847146c2d9891b0e06191c4828423122a41dc4ed442384d22e0407a8431212909c628d891b0b6609c41f28423101224545558ab700a204548e0480984d2445448844238a36246c2d981a10a4a147c29180610c561894284880314363e4c4768807143e192c623908f090e1cb4198873f0b5e158c2e385531e9a05ec2118415143116be28d9001101109c628d891b0b660684292822507e21c0c323901f0e5e1d6c2d78271166e2ada138cd53200a09c22d7c1a1203e1cac386872f0e32191c1e88a1b1f2623b450f85af085e15a464d90df141a456c1be91ae944f146c28f897f80c2140248ec91515560144861491ba04a25e2482c95711da44dc4dc4809943628d44ab47039c022ad22d9c703154912960d3864f094905ae320920080c305ac030851b0b66440c1bc89048b6701841bc85b28d93066c47046c78c8e15bc8fc45b380c2146c0b5912a894b10cc7fa82f6852709d42cc8293094a1b1c0b99202894b0a4c36386c90db21d6416b86130b6505ae25280610a363ebc25c91ff1f5e05ac252862503563d3423682c123f60bac14080610a3611ac10284fb06f2091412488f111e607ec13a8e310432086c6cd81c9195505ae7d7850900c2146c28c84a502d6096c1bc8808901b022c5ff4809894a18940d58f4d08da0b048fd82eb0502018428d846b040a13ec7d7891b123a09d446e8093011625fa0b5c123144e26ec0b5837911dd05ae3238809101a05aa902c57301fa0ee2901c6cd15f948062198454a3f73ebc25284b900c2146c8fd91ff86f247f68fe825b048a24928feca2d049224028fdc0611f5e47ec122825b0a360de449384f71eba23728fdc0611f5e0de428d90b923f6092427b8f5d11b147ee28d8a2f09ee3d744dd51f98b6a1d7c399842d08a947de27b8f5ca3eb15bc2b58a56a3e710cc8f7c6470ad647d27d7cfaf07da12927d7c625094a06ac7a682c10972018428d91ef23e60bac1bc8faea3e70de48fb4f2d8e5e1d6c2b785b523e63cb28fbcba707a647c4323856f085e47d68f984549f5f2e9c8f8853101fa3ebc0a58909049e283a298c531137147ce397872d0eb61cfc2da86191f0547c6487824f14290f4e1e98a1ea3df29b45398a650ade191c2cc85b50ebe1ccc7cf89cca3db022c86d51eb80e2081a8f4cf8b082947568ea80f313ba474c4e751e78296111a668c1a114c633444e551d981f227028eac1a12276115c0b981130e5a47544e751d78342044c89d51d58baa111a8e8c69702c941ce83990fa9b4713dc6d181a1219e27228e4c75b0e7e17aa5cac08b172946ce2b591b2985b07cc0f28c2ca383190481b51bd983a07cc6344da38ad6368a252c4a506f201828d9c63d086606848bfd0870c3245fa6d1c63d086606847e14d9783ee07ac0f88d969867082c6194cb5996a368a59bc1a116d615a430c8b36a35f03e41dc49e39f46278a8cac6470bd715ac2f54e3183f638c28c4cf1f0b692346323819b011610d422c872b0e5a1c342ea873f20a22c640b483f722f20cc446880fd028a235c2098441119d43be16d820499a3022c57bc43515ed25fe66887bd841e32aa3dcc5190a3625fc3dc87bd0a12191c4a4816b834a0284043843506d6116439687310baa141c877816b018145e632384f70ad610cc2f8501f8c8e11720b5c04502d6407c07d865f0cde44728afc173205a058a89dcfcd08ad3e8e3238fa2a26f10c40ce864715ee02f482d4af781e6191c57b8fcaa263067407991d4894b018428d84a5225f440c8958905920a0964122891e920b242c1268904a257440c47688ef048e23d2881d10304b609941278a68a20744ac12f82491449406e08f82be894b0184252851b2036096c12288c92206237280dc51b2036231446c9103834210d4535c0f3011629aa80dc24912b226ec0d08087086a03cc535d02d02d51296030851b094a380c28c862b0a6203cc535890d120a10d480d9095123143a60f88d1aa12b06841758909029641e68168446a03710d407985e72136469c395872d12221c342ea90511632111c1988913028a406a535c0610a36380c29880f303421464127805114d6028421a8085212a0302252c06120f2255c0d085191426146c50588ed08d611a42848093137203cc0428f91143e43a425282eb0e860814002803b18f2077c1138c76a1d315f42c18ba7020a191c8478c85069a3202867c0f301163e4285cca2f0492240a84fc08711b141e629f80609f8741cc8c24e03918e093c4b44ba7943a245c1278a728a63236c12789cc87a724641278a7480c33f0c2358469174e0f4c29881ab0c4a3d341608fc31c0601827aec56b0c7a2bd274ac983048a258a298c06107a641e42988f5d12f2258c12289831c06127c80089b312f2140c17589511d2a263283cc5311eba25e480391d8a073472412e824b12b1)) (q (ReplayFast.packedGroup 6 0x29b4129890e904f1bac37786870d2a3cd2211c0610a2a145c2118065104e2aba581c911142e093c537469782ca1a5c7c14aaf8a2e1454032806108462c0c7d4497192e22abc8c544198c9e1062575c37d04e62baa7fac32322b620ea701caa5085a438a6efc4311f4d047615d82b9023a077a4d0c3df13ad25c6162806500c218ac557897912d21ed43db897b0a323ea432389711bbe0bac4a3896d0336052c8f28973086a1164395870d163241444bb8331088226826efcaaf12fa47cc4bd49558c8225525d3c64101e64002557caaf174e0b141bc8ab49a5b347c0f28d2c955f2abc8e991d5086a273a557cba706f2191c1628a1b10122aac8ad81a1203e1cb42ea89db1b3610c420f8aa507222aba6a9d0b30ad6452268dc37d12e92e9e0328ba71a36354a413c827049e201a581cb031049354e0328a4c9a3701942988cab8c8e1482617d1f114d9293670189568ecf18f452642c580ca0b14294815c87bb09d4397872b0da21b646a942c580ca30bc1ee862521160b1481c8cab1bbe0b047fa8d1b0ece0bac0cd864508ba1914397872b0da21d6c36c8f47097a282c507814b04ea354e87e822705a90b1616290389a371914526c19b1c610f768618065149a346c07c81a10c961174397868707ba354c09650c387d60f727b2c14b1ec9354e08a83e51aa525560d080f9085e2552526c3dd00ca30bc325862521160b0c7fa8113149a377a84ac57b0c2142262779194a0ef05348e89098a00b192c5335001886e3e9a7faca6504a228325d5c4d109fd0f7603283dd1756447a7e6c4db16813ebe7d08270975701943228bab0a4303cc21a8fa687bb01946ef80650c4a30bc655864521161484091819501e63f342b1912507ba3eba7e6c065195603cc0ca86450a5201940308e310ece3e9c20b85bb09913ebe5378251142d3e9e0ca84590e5e1cb434385d51e6b47140964e31886e38062b5917e9bbf26e412889cc9b370684079816502e644ea3b3ca1f04a229d22f6c7670bd9354e53782551521148603285209a3729b412a8a8e8b77134428045218c96148420c85bb195729cc1288a1c8b77048c2dd89b88a4329b41288a148a3b148428e4c2f80ca14a438f4419886203d47cf872d0baa111c0b9841897ff0f9c4bc4bc988ba25ac3974a7d801a006404a4a27833e289a4b5c75b12d6158c8634a67822629360d09088946b0c8c41d915b1055289e0798fda93430e4c20649758ac61582424d14d152d034e08990c51892034c7a3455f837e0c8c2af8486908f1ed43db8486906f211c424848684fb20dc41c848681ef30bc34540658a3601948a880f707da09f24b5c59b022e18ac317871d0da2289a13ec06512d6099c547864b085a0f9c5488c310e5e1d6c1f7827d20fd25ae032891d942a044621690e3142103de07b811107d6146c032806114360b440e590e09013165c08a81a108ba40dc39781f7134104a60d0901f02521cba088c065234603dc08882670342192c1ef8a91188e1cbc3ad827d07d62a5a13ec4bd04f904460328111234503de28d806501ee3e9220cc1a101ea3f347cf40f78832202403291a304ce2a3c32581a107ca03dc54844199012146c032891d12f22a9455a8a950c92068420c8a7f02521cbc2168e0a8833146c032806105221b0c4228cff152a2a941f8851b22b60e5c557841921c5247640480652346099c83f8a8f123712f40d08c470e5e1d6c2b78270901301944ab8111a2362842032c065022216de312908b058206b405685230c6a18cc136cf39017f02fc694916682230444032826d07d6146c55a85b70a3625e41ef90c3155516de28d8a1b12f201840e59127123509b6088806504da0fac1ef85b712f625d425e86450b2e16e43af873308ba066c4a346c3837a06ec5ee45b787be189484582cd00c206b40e580ad0c6a18cc32581a10b6e3cd422e8b71206e12f4397810d0eb606441388d29054636fa2dbc0610396147c28481f103ee3ce45c38ddf149909b60888065016e0c1c2928225142609b4361867307d6255c50e85b307be285a2d9c1a1203e1cbc38e86870b2e04541eb90b7025a0cac01280548b5f198c4b980fd128d044603281110a3616cc4bc8aa50b6e146c31285af211516de28d897901f201840e58ab51236191c82d89da8b67189484585b3058601841f285c70b6e202248dc1ad015a24722dbc64b0a3e148c315862f0b6e1cbc38e86d112361ed43db896b12ea121c2cd8117144f0f5483e837d04e6158248dc1a114fa198c7e5480992e629ec55081a114fa192c404845c8b6701840e5862521160b3431281ad211602b431a863307e2047c0c88d29054616cc48d897b01f2192c5b8891d83e207dc79c8a671a35246e2d985bb8c8a12f42b782710ebe1ccc2dbcc471f3e06844a345b392e62a9c0d08647097a1174397875b04e2158c08289f4822301940d680ad016e0c1c28d82250c6a18cc50d8957142a09b432581a10d8603e45b886731f9604340888f390322015401091b080cb019431281ab1e9a0b0428d84b90b6e0fb42d945b78e06191c2dd89150b6e29fa2ddc7030b7609a480289070ade16647d38b808b77191c4768a0d0b6f06948be42718b7618542db406584e20fac0324809a06e1cbc0f591a480cb09c451380648b5f06841618a7f01f2044c89d843113b5108e3c7878d090d) (ReplayFast.packedGroup 6 0x16e2194c219042e32120a4c0911969034e28d80d302920ca48a689988653146c069814913660ca4032851b1e7201ec4a88647033610d422c872d0baa1cfc8cb9179131a0bac4da4181846a06020ccd0d521a505260a480d30a36018416881cb21c2446c5234149865205240d080d30a363ce403d819915e60bac5038ad101e610d40a5915f180506660d08199140d0526194806507a6034c34482eb1e72147c2968bdd0c8e18940d6908b0a36148c16681491ea20a8c00380090f12056c2d98a01072e456a3c2c64710391a260d0901f0e5a1cfc28d85b322f228222d9c1a1203e1cb42ea86470f09034e19483d30a3e1494032862b04c2192c06985b3133e266c79c807b170e21bc17589530d12263a437c953136e2d8437282f30ae626bc0ac89a9072610522d9c0650b66034c28d8bbc8b670ca406985b2909308641058d32903b068421a8fed172916ce325806504ba16cc17589c9147a03cc0a58f3900f6206621a87548b67019412e8da314c5034e03283d304c216cc0698819130e252c03282610c96066c2cc845d0e5e1d6c4b585b5132a15bc1ef8992903316cc19486250daf0b3484540d38652089405b806504ba09842d986d701a517ae396873f0e5e1d6c2f540d38342407c397875b0c96034c51846d78b66192c19483d30a36147c03280611e7216ec36b82eb0a5a2f740e88c4905d6068480f872d0baa1cac39185250f0a27ac4f6881113de15ec2648417088205444f846d7865216cc0d0901f0e5a1cfc2ea872f0eb6192c8e98785211227ca2d9c06504c209742d9895d0dae20644b346d785d61b5a40cc76712891e260d0901f0e5e1d6c315862f065e346c86345b38b660684325806504c2097480f872d0baa1e244de48118342407c39586d90e5e1d6c365856f01f2472c2da8fcb041618648504789834203cc6cd8fcb0862045452083df148516ce19483d30b6618940d682eb21160684325806504ba02b428d851f0a460184315901f0e5a17543c287891f9603e479c89c10a5a15ec2dd814917ba184400380091ea211040ad478980c2072c03286350c66043408a8191138634a41ef915b046a2704082855317851e160d080f31f9605cc0b0807b1e7116ce032825d0342192c80f872f0e5a1d6c39f85b3139617ae27885ea8b674064668456d8342191c830833d822616648e7432b8336230a194c51b00ca0ca419588d304b6258a195c0650a360ca4241832b02de0f7c323833d11fe202449d433d9f463eb2195c4830c8e03e46ef8fac8653019428d84830c8e0f4c2a285250a1209741318f93204a1e143c481a1203e1cbc395871d0eb61c34408816f07be23ec2cb8115065e16cc1eb90c7216e3f2c06b866f06520cac2b680250e2a028c34e865f071e0cf41b448118906068480f872d0baa2e042188d9a8abf006400680951e71108e80f859723550f4e28d806500c2189421186c319fe174c8458811059a0f4c2af48119176097441045d38ba6225c12c881e8ba7097413088188abf019428d855f0c8e174c4578809103d1c6e20b83ce8ba7191c0d0806504ba207408a8fcb01e61f62211c0610a36019424186470ba6108c4088cff0abe04a438d48118a360a4431281bd037608ec0bf8615859a3d322e9c6470a3618bc1e985d319fe157c30a88090e371e2c131881e8c2b1e7c13188ae8ba706f40dd81bf214d157e3e6825d0f6514c65c08fac890737a449f44238a36108c67f887104ba204a211c86f04ba20421e9c11f22b6147c291862f0646157c67f81bb057d0b164a0825d04c6240a0b7d1c32375044607c81a1085a44ea032c11107de0b141bc8064823b19042178fc280cb01945268111023a05bc1f58c2e82df0194162842302221894317816f0b9615dc2988ba707a505be032816f0226068407c812d0d061b3438d82c50846120c240811100ca01842e383e51606166c83e8aeb07a9047603282c5084644bc28b81110c4a18bc161811d0aaa172a162c11107de0b121eec2eb15110b1616283eb02210b161628979154a0f74032815d00ca0b1453881110c4a422c1618a1b14fe074c08980f9034204b434186870d9a1cbc15086151f050f76032871e822325c41f68110849f1824282416f94ca28341278906822305bc088884884fb0f9c5484271834a1172088ce0302de09f4032811104e2273412689d284e315bc32380fd1f3e1cbc365875b04e207cc14b427d80ca0de4557416f9c06145c28c897100ca018431281ab1e9a0b040ee81cb02de2a7c5398a1d03563d3405382fd13ba0b045408aa7033603f413e82eb1516052c13a817907ce2ab213ecaa7157216242b985d282df25c4701827d035618947a6806505820f744e689b9139e191c0e985990ade16d43ab86cd21fa0a844e8816f05d62dac4ef43dd85820f74175856f0c8e3e7c8f2872f02961d6c8c18a768ba704fc69643dd8c8e3e7c2188f2c84fb019453681ab0c4a3d341608a7b142a074c28c8a9b014e018428b851504fa27540cd8a7b0b32019453682fd0c8e18ac284862f1c622aa41758a870296174c13a90fd07ba05e455186cd08b22a843ab8417072e16d484989749c0725c41628625156a2a948008e031529430e21790e2a003191c0d58f4d058229fc2cc856f0b6a1d7c3998f839f3e276a79ac47508f6149a413c0f3032a209c1854aaf951e))) (q (q (ReplayFast.packedGroup 6 0x192c13845b18ca2184229dc64504e2016e39787310eb61d242d8861d0a75016663a828d191d000602d800100b11c4e8fa8a550ae6298a121c1bb048508be28990510e2608ba5e4c11b02852bf657e8e551cea0edc6a14bc588d244a25e1ce551cd60eb46a14bbd8c8640fc8594bad89ba0d025cdc4d309fd2e5631586210a852e1e20b874e8e271c4c3604b81809a057a54ec0450a5e122c0fb8a9c96eb095c8314b61996a2d82575c4db15d5291624e8a4493d7138c4f54b6b8a26408a594c49716510f062d483c096d313645c3438b863e0e2a4f0c9e1188d2d8677f8ac11c4608446644a03834226d23baca030eea3e6a581c4a11e052bf657e8d49076234ea57ec3b50766396a53dc24d04ce2b0a259c4b303b92656325899493e729ec4f94af78c962f1422c4aeb89662eb2568cc371c9207bc6f94ac19dfe084c7114abf955e439255dc113120b066c4824aaf988207d46da4aa9834244ea551c4b70b752a868a68a1095370ec41d28c66950f011c3344227844e289a53dcd97185a304253bca29148209545294a71893237ba526cd591ace0eac6af4779949a30643bc8c50949b29346c981ef1b8d29360fa81e71c0d291624a848f1bd9290e2488497093a3b3251bc4b303bd28c673d83b71a8d1de60f48c2889371de424d849d1cb5289e0f78b9a941328241db83ad1d5d282675383af1d3d281e5038c0718120eac6074a07940e0edc1d68c66940f317c1d78c5693e7281c61f89f31829281e5038f291b1d281e0fa81e71bf5280e7cd83af076e394a500c00922a927ce0fa81e9184927c60cd902e93df01140218df693db00c460349eb892a3d6a4f3c19b1369278e5d1841493c3192c30f47118e2241424dac64b136926de0058017012926d6279900c935f35fc1d58d6c888f053420f8446933f10d466247758eea35024cdc64b201926565f284568613069c3278308931f104c1d043c58c8e0f124c3c4d906da0d0216bcafd02e60b5a4c2c4410c2125d60d289748e6b15a4217908681d3338c074873506ba0d64760498396321c4422b4975810a2f8a4b8c0eb22b5075e02381d692d703cc08980b88da71afc36947578eae3d624a0c1a5203d24fe39f85e8826704cc22c44238c8e108a49dc22719350dae320836a924f15ac2b78938924b0654079917a9243002c00b808e923f3d340be82bc91c318ac312909491bb10dc839474b893e13f231ac6350c66038c3a548d1a3323ad2466c649061523262778ef0902f34741468dc0902b15541414811851635523dcc4ab16d11c7621a841b14051b0e0d3819b0342252a344c0150509174e3258fa68b6f05f487344b788d212da293c115144d12de235852687ab160c26440d389b20d12034c06b00d2064205fc0d30a36149405f837a846f18d43198235046e2dd2192c811049223e2136c6350c661a248f58f26828f039c16e827e81a7034c05f809300ca248c0308625225e06ac7a681cb0a7e145431a8633196a1a2410382e100e2459a05fd14d01a6019405f852904da16dc5de81a9015a033c03d851f170e018429485010d860f9c0e5837500ca097405b85090ba628fc5218cff0b2e13cc2a281470a5a26f431a862b0c66066c21a8c470e5e1cb438e870906c60ccc522815903221054086837d07a9051e279825d102e2054322812307da29042168147186212ec25b872d0e120d941b18325066a1a74337805b0a4330cc610426d8c4a034c294806504ba092c0ae8a2d21160b0451085990d8e0fb451440bf81a606a403286350c6618941bc80bf15ca297c84582c1048a2b1c29180ad04d902fe06983e700c2034c1bc81cb11921ee487081a9015a033c29186350c66148416080be8a43034c57085970a411ee63618625148e207c8458cff0582271c1f38a370f722962464c62500ca057484582c11192091455d85990d8e0fb456148c982ba189484582c1146e166436383ed14a5224e13a907c90e3033c056815c8f73191c0cd8bc88ee301d40c8414789e610b40a3469583363e42290c6c707da2b6a069c06501a6148434a90391d29148634a80650f7209143b880d302ba148452f486f802a040a215c19501e610aa40ec1bd037e224c70a88748f731dc4069869513d21dc40698695158e14840b68abe8dc303d421e86411f4d1a5e0ca8af68d2b0de43dc869700ca0924461869700ca1ee412488d504962074469458f886e410c2c786e104361a548cb481d8a32233431588d08f73034c34b89851192019412d82630f72260a2c7d0430b1e43ea404c1a1219d1a5e06980650d2e202440e886f04be278a437c81d01a61a5c88d891e903b0194069869710120194123824919562382404c809124a097c56048098492091c49846978a42019406991fc8a4314841bc86968a4320240328249048a191c29088d88d2f01944048771048a191c29089c68857173c215814d0d2d2046490825b1451202640e80d31956191c03282eb13762784408880907be279a408c64710222792107cd0b041e347240ec0d30ee220741bc91b315912076069886f103a0192437c19500ca191c7188a2f04b6249a40ec8dd04b626ea3c4c20f19651dc60698065049609743b88a2c82c3175c0b0477181a6019412e824b0c8a14844dd468989b608122f5c1a10c8a17ac62345b382261dc21e9c0610b750e5e2cb81151e3e) (ReplayFast.packedGroup 6 0x3d920aac2d11e4903260aa8395081d030e061817101910a7e38b872c8537106c199822388b241a420041cd869a3c2a086c1cd021a233c4af897304b6253404189ab086e024c2268cc4839b0434467895f12e6096c4a680830536269c11189a9020a0a7c16a81c903961d0c23684fb094600248768ccf03de196465d8c9f1c1e0b0c0e642d5821a233c4af89730386096c79f894c853f25cc4af81c3021a233c12d894d01060a7c0e48bee853f0434467895f12e6096c60a429d8386305214dc973021a233c4a680830536260421a868e853704344678263129a020c0cb84f3086a3d8434889950e5a26742848709016a0d8c1988370844704344678223134e25cc4a68231886a3fea111c10d119e25344b98083032e407c398850712be096c83383731339087e124809f018904364b9821f135204340fc8223015a3fdc78889a7017e257c8f181c3097a36ca115c28d1b6d088e086898103f6262c17589ab16ba13dc17589ab178e087c4d4856b0c7a25342f8876d0d6e088c0e1895e843f257c08681f9035a0bfc10f89ab12e6070c14d89a704ba08c40568bdd062a08fc4c482eb23c60044115827f1b4d08c610f89ab12e608c4086429b92e604340fc8ff704630bac4c081fb1315087e4b9894d12be04340fc81ad0386087c4d38ff716ba0c544c0898903a60ddc4ce8c0705361af2111c08b09ee088a10fc95f038613c412e8be3058608c43b686b7044601ec10f8f39130108c64c4895f04ba13c431f81c3129a2f1c08681f9035a0bfc87d85ef2132262c30c85cd134a113c0ac82e904e62e444c081d3053a1b3c35a8fe8843f144412e876d0e921a02086c1ad021a0c5410f89a90b12087c4d5856b12e608c44c0821f135625344af824503862dfc5ce89a68463087c4d5810d035a0c544d485890ad6257c4b981c313562f1c8f1844d1bd5087e08681ad0caa25cc4af821f062a070c17591e3046202fc28f8d990a5a3ce2118c1ad1e9a478c4af897303860c5408280ad05fe090478882ab05463ce457c852d19a211ac23d86390b162ccc0928b62843f04340d6831513520de44d3895f097a19144c0851112e609140e184f3043e1ae429a410d929a26245c989ab021a269c175898b029609d416a86dd0da208c414e81d11f6a26040e9895e845b142405f822c84632e4c4d58655021a269c4c482eb131609d44a6814b05aa1b74368907d1346114436f86bf05fe16444af82311302146c70785fb0c7104365c989ab13121b5c115810d0b360f944d1422b84ea08aa086cb9313562534086814b04570bac4c5410d972626ac4b9895f04ba26240d682ff0456260405682eb13160b5436e86d1053e0a7408681d11a5108ae28881d3149a08aa36bcb931356195436b4bc7887e25325ddc48f22652e4e5c98972973b0ddc4ce904f1ff2426a14dc08b09ee349a118c1d305360a740bb861d04612e4e4a6895f0c82066c21b81c308b21cb404584f70d6a08825aec981048a257a086c10d022e2d740c84b91815a2f7478881910a463ff25bfc25d09e236dc3b78e7a96bb11444d147718c96417a101c20300e21dc2526c6d30539187e325861f04e128265048a4c968b11fc23885048aa3070464d85509657125424784991de529c62478a70936342fc55a84f715e5090e23e846f09f903560de824280bb3ea42a1404781aa2eec4d88b5d070200cc0af803f091e0c6419386f5008e2e045f08dc100ba2f345c9918f16fe3f8c5ef405d93622d741a7834d16563e5c5ef4047977618cc0c7844f08a60744023805d06862f341a7834d00ce2cac5ef917316fd03564d88b5d07022eec1d18b45075a2e445f04047977626c45ae83810066035418c81b30cbe011c5e34b91a3222f5a543c1b3150d2c3605e8a9c93632eec5c88529161a12744d8815f1b9e00fc88c8b1097232c345ce849d006a26c4229837b016e2e440f88f32968b0edc1d5919b16892e760228bc693632e746f189b11bbe378e5bf820b1721377e5f0828f168a2e4410b8b2b00da00dc04a4b9d97be08645c840d581ae03545ce4dcf82be07cc5c84dc18a92151c5cecb9d233e2f5a6ddc64305ee1bac8e486e89aaf19047e14d519b76355c1d58d509b770edc1d68e908d5712440fa8b11209a1aaa3abc96301e6271a16bc2750b32174416b87569b4b196c2a142d78d9a1b6416b4be584e23d145f2458182fa3d322bcc5810af2121a6d1c3050a4618e26cdc19b1fdd365e03983449b2711348784d858bb210522efc159204117762ee85df090d21be003886e9aff11cc2804d7b806e3fc26afc3c31f29355633091069a9b1a9c58843d7988e41ac1eb422f814e08ba6a0c49f1fb114762bb857d0a3934ce18185a30c7134b603c91689a37369410b820b196d338e23e846f0a09326e64d828f05163532666cc9705163332668c2e32149326e688828d1b7530a628d8f19185208f2647c5590501321664288ab0ade2302642c5730ad622a2633cd851ae20d2c6bd40b3847a3c4405981e0985b003c05881e11e31156e7898c2d0689155e2ad85570c7131461d38dce98930eac6f14c33a20e30c67879134985f45ac7898c2d81623c42614c0b10411309626985048aa335cc1448e888a9f15442a786389823065c04181669813128c2c64c07814e3ef2601c59f0b3a121a5f2c26b20052f8e32c908a84e3)) (q (ReplayFast.packedGroup 6 0x71a383cd550de91b8e24e81c683af12c40eb463b90e6456c458455f89c62b0221fc24b136904ce21f83750266227419083230abe22542ef870b088221dc3f58417111e066c0b8c4570e5a17540b8455f911a024442c841b06662c64387870d0e4a1cac3f58f490c261cea21fcbdf087e225c3cc809110b2157c20b863b0d1d10fe371843e8dcb0c841918d848dc71e640d286e3082e024442c86e513062252372c1a5082e0c8419185df10ee1fac04290308dc72f7c2afc0910642326c82c443f86e62232099c1330fd50dde21b819b0c822c5c83484588267179c099824306e610fa099c55f087e04cc1bb8896887f066c320843f012221641908323111a1164395872d0e1a175439f8b1920a222542ef88771fe60d5487d455f8336190421f85e70032003419083230f32023c074845908921cb42ef85d50e0e21da099c09110b22dd41ba879881230244099855f0fd6227437188970dca21dc2e884ef15f11b9609980910abe227437188970f1622343f583210646177c37288948dc70244099855f0fd6066c7fb81f9113a0c8419186e310ee177c44a8dbd10610b5e3ff82d70fc50a7616d83fa826702442af8133012211bc23e83790a0104ce3f5878b111a02440568019001a0c841918831012a022c1bc889709e633d419988951122278a048c13301220a64009847703c20a743ec448583c20a76237800d1e0627ca048c133012221ac3c7829d090a1e8a403c2ab03c11e8e3d887e303560b0458a87f90ffe105c81a87dc890b0a7432a87b10fc606ac5c9429d8f1e0a7402887d8853b1f64237800d1e061f7412d829c8267024443587a302650fee0d582c10236291415d41678582046c84841338f1e059c00c800d011a105c04288071f761e2c41a80a1109a065c1fd8269108a1904099805103d607c43db8c89173a12121fdc78b106a42b4426416782ce196c237847d1fc1059e3c7808300320034046841708de11f427f816704c613cc664416781060c8419188bf02ce22cc2ef82f282cf065c0a681670baa1cb41fd47a3812221ac3d1880e8d271a4c25347a38caa183c707478f99e21e9432d878f1c1e183c179478f8f1e1cb43c183230642177c3d182eb0f56190439d478f8f061e3c19183210bbe1e8c0a684170baa338a678c7830336105c32584590e5a17543c78cf10f2a0c8c19085df0f46053420b8ce299e3105c6784d0182964272678c08b232d338e04583f69177191c32588ba90d7024400c800d011e21aa636c7e322b61fca44ccccd1a01224600c847d0c56176c1048f1090d73114237847d19c61c2c28086550bf60bac00e8013003211f423b8c290412056c0f08fd702fe063c0c58f4d05561d72385c321064645c208bc50f133502966808c6d017a39d2048c0910a36203a048c79906420c8c0d28091082e029444a85df10ee045c44e864108b21cb42ea87eb0e0f02147f9411786460c8405288950bbe21dc17c844f0122105c3cc81a50f16223440780a1060a194c2ec87eb0c72052c08b88990c8e389c41841179a6616844358891022e411231dcd270f31029604884170f3206943c5888d01420ccc31d84e3014a349c1b140a58e0e1c2c3868731014a0da231dc78b111a0ccc04884170f32069440780a10c761164395870d0e460da430d8f490fd518ee31d8e0e81231e644078019001a02443c5888d0642365444a841b0666349c6784d9586420c8c2ef9083081a21dc3f581850bb23f5c44e81f90dc5349e04287ea901f1e2c1bd4791834a031c283873104e11e2e2928321016a0dc2126c78b04ca09343c8478b8f16094c4074ccf8872108445c4c9b8f3220c41248858988b0c840744c1fa0ce409c8274be1816a3aaa5efc019001a02425ebcb0f01d6039c0854bcd8586168c15d817d06290176234847500b905960a5819b0c8e1cec397872b0e5a1d6c36c85d51e82059414690c68bdb173c58b863d0ad21c8c2f642f791da28444dc8a1f03460bda5e3c65b13563d325cec1ab0cb62e4e1608f4c8bf3180c2fc863896ff06b418a4b5d8c8e25d22abc557073d17968ed82e50bc90ade16082b6961b066c20f8dda93fb106c21a842d13f92be621b819b1f011ba6219842d14ad154664d855085ef10dc17b8d9d0dd12af637088d889a3134426986388e071c0c0ae4a7b983e2362526c49d20551c0e14880bf0ed904762b9811c8907120c3814a458c463d32496c267125924c6498890104b2245a521cf7301fa25424d9c4d109ae3ffa4d4d08101a626a2362c46b0d8926ae66883130c7126a6789823c934b290c5228dd50916374a4d1c5770afa121a4cac935132a294a4ced0811e2526561328ada84d709a41358a40932729ec55e825115b5262e1208f19131301845d5407189ae01c24c0c9811b2a07b46e9498183e607947064971815e02a41a248d595f202523a5c10d132501c68db820500e20902304c6090e951db605682408e2f135c29646df80ca150a36ec5a920351b5e71f82891a9115462a88dd68d9f39ec66582151c491afe0d58bc88d730e8474146b786b638d4742835b1d023114340c0231619101e26e8407068d18fe039836f068517c62038bac8bdf1024222459b8cc2458a29ac9711e4910a60fa8428880310044d9896504ba25ea21dcb810a9d10061bc897b11aa096c4b242d58746041457e41718876) (ReplayFast.packedGroup 6 0x6432b85a306061204237824d0c720fac2e58543057b17cc2c6424d8a36093472083211c8a14fc392429b803204cc32c80911f721604087424387de00620c2c3e50031059e04181fb1951043e2d182bc82130eac76b401985ae10b4084801906460c8421c4019862e059c19183210212177c32384550e5a1cfc00c82d7021e0a6c44585cd0c4218ac2b485e909c6150a084c10f088a0b5c18b810f09020074237800d0646042200cc18506460c840b388850bbe22cc3fc814d05ae108418b810f003200343238f9f088a1cac38683f910be2c644508375011e1e94121808519ca0eb43aa43f9a1c6024213cce9d19b5090e19083231db63b0c1a78cf8830b0b5c0b382790896090c0c2870b11061084213860b088d090e225827905ae059c18b810f090211bc2c2824307f2222a0c2c417089609e416b83230c1a1dd423380ed062e19140b386e50fce05140bd81850eaa01ec04280cf0f29112e13c844b06460c842ef8467821e1112225c2d7021e1204237858b085a111e1918e751cd60eac72a44278642103673981cd1cc90fe62b484ef1cf509e616b8167062e043c240846f06420c8c21385970b32111c2ef840d199e1614121827908860fe2206c317084e059c2cb8599081a20ac0b3840d1fe9111e191887f22b621a221cc5df0dca05140b387e7088e0b5a213c3170d8e0b5a206c2610496024409982eb10a90fe62b488c885af0c5c16b8649021e0c8c190816710fa177c452883923da1fc216bc10f05ae22ac0b3887d05d604ca16bc10f02ce21f42f383230642177c221848108de043c2f3858506460c840b3887d0bbe22942138c8505ad059e087840d02ce1fc216bc46f08fa0c842c94167862e0fe420682d708720c8c8ad8467062e043c1fc801d05360fc40b384fd026510e62338439062e15a4240846f021e0fe42c2847d0642112c2c9cee31d960d342828ef08897043c1fc844a89fb17440d3873488cf10341fc87fe881b0fe40878019001a0c84226840d08ce0254074446788de11f41bc84fc881b0064006808f081a138c1fc83170296191c0cd897511ba1eaa206c10f07f2113462243f994fa10341fc8ba30dc9103620683170f1e043c36387f0881b10341fc86e5028a111e8f28316881b0fe43728145062e043c5ae879c87f30c5c1fc883f0c8e389c3fb43f9862e043c240801d08de0034191864708360fe422281098b16042463843f99072389c3f843878a1e14443f1878b0f310c5e18b83790ff60fe445a814d070e043c454842d08190fe619083230bbe0fe2206c8bb1b350fe644383870ff6066c08788a9085a40c21c3c7fb090211bc23e8477011620da18bc7a708fa11bc2408477106e043c454842d034a115c3988507010e087c431878b0122228c12f906685370c84191844d08190a561318538821f043c14a8863229a024214ac10f090211bc23e8477106e043c4108245021e3eec41081c3021e0fb43e7801d001a1fec08080f31a19067e0798446821f0fb41ef819f021e1204237847d08ee1c8414a88af062e22b47e2872b0e6e1c34378841b0fe60a6c3c5837510ba1a3c3cf429b915e227c58c885d012218dc41d429588fa11dc0cf846f09021c840d0810f062e22b43238295082e11643f9872b029a1c341bc83730f3e227c05083330536186c1b44295862e22b41d1832106e6227c20d83331da63af463082951dbd067e1f6819e82cb107c0b2431788821c2a185c655211508a6288850f0f7e1e2c3e1419f833e043c114801d001a0c8c08087b1079e158c38587cb0c8e1cec397875b070d08a60cf810f090211bc23e847708821ec43e5864723da211a0cfc1150b2e08a4099819f0c920c8c1858fdb0dd61bbc076875b0e6616d42b183cf082e382a114c1150b2e0074006810104520c8c32381a1231204b42b18687079e1cbc5c34229821e0684183809101e61f843ee801908fa081c237800d1e0608a4046878305d61f9c0fd808719160a3c1e24229860e02443f087dd04520de43fc422986ea1fbc289843e821f043c114884c84f30c8c2cb87a28453043c46083ed0fa212042378587045204cc32482790ffd0b666858d31051634d2114c01908fa0c1c0488207021e219c237800d1e060fb4411824503863664237800d1e061f4400e810106460c84183809110ce07ec44585df1172208c0e18fb90c760b6411480f30ffd08a617e8321064634546848d1707f208a43b242d9832a1ffa14bcc910fd50a563838728821f0fb440781330fb2190c237800d1e0612042c3810f0f9e1fec13cc01d001a0c8c41381010e35043e08782791eb21d8437886f284f31204237847d08ee0c8c2cb85990e42456c3e0410f8ad6190c18b83232166067c6a986eb0dce36ec30c85930b2a166434386cb0db213a44f58bbd082e0f3c07687c7052e0a540b9810f0362084c23382d90cce09e23ecc643090211bc23e84770f6e20dc3ec8d52901f1204237847d08ee203c41b87670fb9203e237800d1e06006423e83070122081c237800d0a0a02545b047eb9c3636a41088cba8fc70c8c436915b113d1f662cb8599146918ee1918115022618ea3d1c5990c751e66191885122b621723c7c3230b2e16646364771927e1cb23a8c7710ea11c961a68e4a8d1f02143474189831218e215cc5a30571094e1298f988e1f3c84206406380c6))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa6c5e9834b177d0a6e1ab8351176d095e22784531eaa095c5df835d1645095e1ab8359165d094e20d8f60848f205c14788108447035c1d6838c83cb3cec2ef41b9810640a20c4c35d1cb1002e0058189037206ec4f98786831303540f281891242088c04380850fb5088e0df81b9043f323465c828b199507f67268da9051638ca0f2c2570b19002e1b9800a8313002c1b981890c160a6c16b880283130b5c238847f09fe0a6c4014167810a267a087cc15212e30d207dc0f318f503c621a868e811b352469b828b1a19006e089811503ad002e06a80fb013e006c005808d0fb61fa4327903c811b069406a808d03120924041821f0a0e1cc4376909b061e226c43a85db1039023606a841f02ce094c41740178baa3042005c0170016023406a80fb003606e40de81a501e21f6c3f28249021e0bac3fa87fd0abe2d9a078c1a501aa03c40c48083043e19dc33c85070e1a1754398909b03ca21e4444888120a20cc421a85d907ee05a40a280fd0826110443d41e5821e0bac45b4189905a043c41e40f1834a035404f82fd029a107c0b3882d10661df417585131096426c3208b670b9e0dac3bb872b04462c3426587390ae203c20b3c1a501aa020c349821e81f7006c06a82fd0f021e6c3bd87930336029c289810f0f42053420f878d02ce0bac3d4909b0c822d9c2e7836b0eee1cac1118b0d09ea13a439c80f18ace062419d80fb01e212bc5434167848e3e643cb401b83fa006c06a87810f361e340cd814b03f6413c36086bd0e661b6c81d861308b9006e00b800b011a006c06a81bd0fda059c419401b85a60bb400580d50036164c3ed85950d82301c40181d31052079408087b501e6170e0288c008b2b19f404290668b2703540fd8087183d163e2198f988b1b092442144e18c96402a03cc07909c2081a2c2c0c50c2e415c33b44c7a16a033a111c14d0336088a196c69b06590e3e06b838e898b18bc31285ca87870f0c7c641d78d5a075a22fc4c708be1312006c00d13450176006805c8af300342bc4581801a1772293c00d18051476006851c89fb003487b44db801a3d0a261c00d19fd121e0068fbe890b00347d44481801a1d8a04bc00d012d11f60068f3688ef0034243446f8ede150a223c4471df9119e63c828f196d016602c8c9c8897085c10c8ce8888f085c10c8d06845708ac6d34189837e06e40dd828f171d061e0c38188862f066c18b41298c8e04a221dd10b087510fe2ec89848873069c5f244278c92149a11bc23704d909360a9824c884300d437143f9893a29c21c3c2c10d7d07f60fe80d4864701b4668401f801a089406a801e8643066c6ed43178c822372136c4db04d90bee320858e85b3190457a42b78aa62dca0bcc2fb02f104463258110848f035412382490f2d07960df81bb056d03560f281bb037a2f7406a42d7837206ec4f940d583ca03541bd81bb037a1da206ac0b50a4a035215ecd47057336d41448e3c853706e40de892116c1079614d81e510ae3e6421a87de853726dc41281b9037a32d45a2860f0fbe022c21a8cb10416325a13dc4e316c109ae0798051025d0796412880b0572213c1358853053609ec15c884f03ca09ac42982cd05350ae641281e50f7606fc0dd86dd10b6202c08a826b10a6006c0dc81bd0016070c3ef810101e6342c686820d1ebd07960df81bb03ca0adc42741e58972079214dc2750535079643081e504d6214c0df81b90376202c13a882503860a4c6c881ed1b4d0a6e0df81b9038636e213dc1c304d6214c0df81b903760b0c427827504f507963ef81e50f76158c0df801b037206f400580f302020b6414d88251a1a08344db8c74853706f40df856303720b641458825041634da0f2c1e510ca19540d58f4d04d6214c160884f101609d414d81c310490a6e0df81b9037609ee6c88da703d6305a0f2c01b001609ec14d87bb020209ac42981bf037206ec15c82c3109e202c13a80f31a1e348c0f28d36857306fc0dd82b9109e09d40798d4a853712e413dc56b10c109ae1758825037206f44db8b4516c1043e0ac810e849b09ec17442438c8e3d1a114c5bd0b8618e20c6c53f0a82153a099c4ad092207a42614131893a123c6d9410f837e06f42f182e88123105420785d9089900766608e5106b639a200cc99504d624b447c401389320c9a006c01907de0034009819b0f61004e0068013021e453404887bf049608a44da400d821e004c8a6809102660684325800d022604541c3843f0f3100360d08fcb01f203b481b8013188e1cbc3438019001a0fac098400d9f7202dc00c865908de00347818481003a2dfc84582830b8e2ba42a889f513e606160228bba822306945b7410f803206141f583ef0026192c41d8839184e1eda009c1110026043c23b8484822300641f7801907d6043c3d988131036044c088410f821e006412685c7058604cc12183eb05360de415e818d0f890af6006801d020e0c8c3ba911b0f6609943bf429b821e00641f582c30266090c191915b0f9a22bc45381152195093600c810f08de003478182430b8e09344f982a307d6007400681070d15093600c801d001a0c8c1f58107140e206a098c131025a03e40c6c81b00a21e72087c10f103e3eec870410f853600642d18303090211bc32b8379031a043c0e88fb90a360fac2e58e0f17020af431c418d831a) (ReplayFast.packedGroup 6 0x44cc37b826300cd083e424820e89bb137409346b99d5208646e2444b88963c1a2e2c2891cfd0ca61948c75043634722dfc5bf0b8a049a356ced11dd20d2c778469b879e0fc2269c4d304511a4e2d581268d1f005409043d387a6172233fcce1042e372a33ecda1041a326233cc3b519c919de6e5820b1c55119e105821708cd10ee21d8f6c8363049c17481b10b5519be4a18ba711d1199e3378667126e098c577466f8ae615bc4a1826315e5199e49382630d45190e17082ec8c770b8403a91b68c730b8407746338a9e098c313cf7314860432310c5fb0c0a049a2e4c5c10b92049a30bc46b1ead17e60128c228be700a42478ab28bd304dc09e80ee85f728ec51589c705f629822b8cbf91a06329467480438ae2092c02145e1a3622e8a2eec46903c1173e33f87288b2b12d440345778ca6150c03080bf090a15dc262459387be0f6c04884448b1b00e47ab806111a9157e250855e888706cc79e8442831b03340c645759faa0dea2b8c04304c6289a0c6c037031a46c4025424f893e093a27ac4fb0ca600fc2f984f4812f149c04b456786e20dea2afc9b30a0115664d9897f1ffd010e02184ad03ee00a424786a9098209248664557808612b489c44f582f211da115c4f50455153e2a780f901fa230a2a7c8cf01e6238a2a2cdb71df639ea289c513211d13fe64b90bd1b6113d614786d689d336c470f82131ce5136e0cc90d51c9513461058c78899f0c6c18f8e5c899706c4141440b8816061a258c581082512be2ec815a890f03ac29e918689031c4484d411b8606046c077447f835202b407744718e5a175484e446185b603aa025c04b009203ba229c48d2221114624c8fc8889f07dc2568b7a879b0f3477c441d883a113c6c083b11ad5113e1d283a71ae510764d78d8687ef17ec28243c785fe0aac154830f00ea03ba1d7c5a31fcd0e366db8e7903ea310a1c4c34506861374208418d819a064201fc03f031908a601f8228870300fc6474349807e134219dc03f0aad0cde01f85f8861f00fc4d542d7807e2f1a0a0c03f0281080e01f820284ef00fc5c84257807e368a111c03f135901a601f806883ff00fc2a741b5807e34ca08cc03f023106ce01f8b1c836300fc2ac4191807e136a072c03f01c9063e01f875c830700fc2404179807e3e3a04bc03f012d057e01f85e0829f00fc7864127807e18e2077c03f0321034626b820500f214f203ec55522c9019e332913480bf053458640578a8e3f8a023c4750b1500fe01f8633031e189c0c1845303921dbc06780ee807f06d401f8047228e0b5c033807d16c62ccc02b815f061e16b41f58b55075e095c01f8047089e2c9437c873d168e15d202bc07d16660b5c0338b63075e0cdc57d8045004a2d3c02f80570cea1bf40098b5480af015c0fb815e80bf01f45a78b3315f6009419b82d700ce035c5b183af04ae0c7c02f81b501a2048c0938b5509320c9c37a86fd0e2a19d41c78223029e2d3415182cc829f3c143308045036612c40f58b2d0cbe015485480a1029e05e203ec07d051e133a03ec2d704ee057c5a581ff1f3a2c9437a86fd0cea1a9c589833705ae2d2c018806701ae06c418f804503ea0154588865f016e01f40498b30866f2d5c16b8b3f051e2f2a13bc2d717820a3c59e4273893e09da0f3c0270086079c02b41ff807e011c1be8bd9236a019a0dac44f08a606d40ff8b531eae2c841398bb1231a2ea41a78ba484e70d6c5d241ff83fe0b5c5d9844f007e011c14791a9167507fe16b8bb301a22e5c01f804704e62d4c1478b3b03fe037c59083c91df109ce5d2803f008e183c5d881b51eae09ca0dac1b5007e011c3078bb108d62e94227845306820d345d4427386b62c820dac44f007e112402340d1836a034414682d7176503460da80ed04e600fc0238337036a00fc0239153051a09cc0e4876f17822cc41ad80d0836b06d42674337a2a6017a19ac00520f506d601f8047237224f419a81b517650cd601f9147008d0c7600281de85af00fc023844f078e2d7a14dc41d138909de26b860b09fd019e227845100be461c0338b4284af151c2a48b5b233e2d42113d12d03c106d61458b52824b045487940d197420a345f3406797b60a3c5ad405f80be2d2c599828b1671017e0928460809b11ec2368500807f017c01f8453009a0d4c1a582d7163e0dec05b8b0517122ed4022806716f2135c38b8501093e12845e08b5505b60a2c5cc406782be07dc18e8451089e06d4033833516aa0e0425080250a02015423d866f0cbe034406b83a11771017e8c78256809b057c01f845305362edc5e9848f06f602dc5848b8d03ee01345be84d70a02127c02f8bd5008a0ec4899404d82be07dc2478227066a017c0268b59008a2f541c083b5226500fe31986270a8609dc229844f06760d045db827708a6113c19d834106b22c9c0af848f08a6113c1a08b8d007e14a47cb8b5903e600d426087450e8e1bec35383270e4e0ecc1d88b3506910cd6105842900bd09de19a837904ed0cd61a58351177d09de1a98b1f1f2e057c01f834b063a14a4228844f17122c145aa8bb503e2011401381b1092213043a087470cca19843539163220e1c9c19b833516f2197c34f8717228209dc2a2838905b61ae219dc47308fe11ec16b848706750dae1bc80928677113c502430f891a12445b142d784ae)) (q (ReplayFast.packedGroup 6 0x486090809284670c441e3412180ce478c0d68121015a2dfc05f8241078e422c32a90e106f201ec11989630802259c80c8944846708cc14389c70bd62722119ca630d2e272a0c6c6550c290486049818d1a52019c18280ad035a090407780bf140242d41f28120831b0c8c03d8067007a0c1411a8da5031a072478a80050e820c4c32a90e1058a1d8c1438530831b0c8c0338305031a196485a8740831b019c8f1803d134a0c14119818d06ea3c4c166908b0caa43840d68a01216a0bcc0f082db05c211a423a80ef0b0e04841ed85930d790ad607482f104c3113422483bb0bbd096639e825904b624ca033c067007a07e6707865305e9046e1b986e480cf0a440568067202e0a4403381a9015a09840fc8643023509861f7870283f30c1414880ad00ce06342c68323007a280485a874103c211a423984750a5a0dd41f382e11e2605041f783ed21c219742c58f8b0c0e02441308de11ac20a3c759415589e62e2a08ecdc90b8a3592033c06705ea0a442db811d02aa194418285a305da0b6c17182bf046a049a0aac06705220dd478982f5023a02b45d1803d060a0b1c02a82410ca203a42fe83e507d6049c3a084450b3a00448f4411d807a019c08e80bf03b21c0c14882f5060a0dd478980e90bfa181c09385950cf5019e17a8291016e00f411280d500da0c8c5008095216a00e40108037134a07e403386510b46046412b8061046a147c26182ed001a27cc16d84c90aa21a2c4fa8561144e0eec37186ef09e634aa033c2f5140242d403680950072008401b81f9007a26941918291015a0c1405f8703019a0bb416882db05c243840aa80ef056a049c30085510d1627d41f88ae90746019a0fcc32300da0a440568305019a07e4328874104820b1c02a41f9852202b405b803d060a1c0c16781e10e82438435c84730c02082416d82e101de048434589f507a2308a08ec291059e1b9a08cc651036901c63a181cb000a177202ac5230df100f618284d70c76047430285fb0c1e182c01e82eb1f0a46dc2098007001e005438e804d22da43b4030812700e21d045e683fb0b5204041d0869a807b04742fd86050c76135c01e81f905ae047430285fb0c7600f40fc84fb0396089406a84d7060a146c09385a50ada0b2487081190c16183c16d8093229a015208cc3051f6a06a408c41f9860a45b4148846900c202b40d4847f0482046c7fe403d823a17ec30284d7007a07e416bd1b7001e1c720fcc11d0bf600f427d81cb09ae15b416890e10c16183c16d81cb06f2024c3b08055844226f201ec2ed052202b48b68061048204742fd8605060a049c05b84a108d20134305860f0c760b6c0fc85ad0b460b1c3a090e1007a42d419a89f50aa23bdc3458ae900aa3e1c7bf41f985a2438414880ad04820c1409380b703f20ad407780cd04422e0c4de4221811610d444c42019402445a0fcc7410b5642d419a83d113ea3bdc77a868a823b135c18282f50a061414896851b08da0bcc08e8201053a12e40d5873b05ad016604981f90eca1ddc02c89c883f3112404989cb1206293c52e8083086a0ccc6668cf6823b0bd4281851b06f2135c282849f094211b4244865b0c76138c0fc830505e60b6c10082e3024e047412d82d9036a16842d9825b0c82088446188e511be10cc0d091a7238e355c0fb8dbe8443070c84d872d0d6a022c11045b391ae23ac49580f3086a475a16cc25b01260b642d9867f0cde100233fc56b0cfe0aac4f945b3859a438216cc94311ae1e14475411d8a06146c32d837909c61d640da85b301261df40d28059023a0fac4e0405981061a5416c80ed051e01623bec8c5101223622d9c9cb12ce28e404580f3086a16ca3acc5030a36196c182812706f2024c89684e30ef61d943be87590efe100489889c88eff15ac33f47598b220aac4d4875908022e9c4e447598ad61ddc7ac84130eb2105c6ce477d8a36196c18281270a520b342d58b1507a205fc4c58741066a1a2c4fa8c3315d11dee4e589670f0a298a3bbcf5d034a2d9c4e2476591b23d74480426381e610dc3b28263234e29623b2d1a711f51d8e462826312c51cee1f385aa8adb146c11280d5060a195c293812684bf097c46289310ada23c238ec22501aa0c1428d84fb0e7630a2130c71d086a09844de476184be05b446c475d8b920b3a3a0c17903c11cf6525825f12051cee09381790b4a078239acee11b3d1c9e7fb809289a3134463a472587661072390c41d076e384235ec6bd0aa2346420e82891aa11c6e4fa855120ea117a388c47b04111c2e56f8ad915ae1d2c20d91a68de71bcc2568d248de7281c8918d248dc71a2c4fa8ab315d1025e28d822501aa0c1427d80968cf3346420e82170dc619e467544638de6086c23147078076210237cc22501aa02fc28f84c5801a1312365c6cb0e0e086c37c8ef28e0f33ac682804317f51bb632a82f288c71bb42318c0d008635c237cce171da2010c63946f38dda320c5f480431901118e641821b1b110ef61de84628ddf453434c46ed98ee086c69546e786ea1b96789867a8dc70eb41db8cfa8db703947c546d798fe086c6b246cb9c2e086c65346c18d820ecc1da8ea68d833a841db8eb28b4f0ec46b045a58b4e169423b46bf87d61afa319c633041d199e2c48667088d1afe319810506511af634589f515d21544033c0450e52) (ReplayFast.packedGroup 6 0x2cc0d680cf0156076c17f85b702820bac101831317461f240fc8cb500da0f2c0e5846908d611b40308971007a02c4093820d0b823cc2106c5ad0e760b3201ec001003e092c12e852f1446288413a803c83f302cc1758001003e1dbc026860f0c1627cc14081f9049608844e341f9844226ea0cccf731486269a0c1c0b305fe06b400f80010b6e0bac10180cf01522e8c3e4834301d218348a386cb08c60a3401e821b0f790506000801f016606b406780ab03b60bcc281831301522e8c17f81830e86072c004846b00c2132c103897105d2178c0a041838002140c05981ad019e02a417f85b7003e32d44f9826d061e170404a4141889203a2036c06d0f12340a036c20d043638ba000c0010125010e32c83ae80030724059800116fe007c021908b21c2195404a4043940242d4059800116fe02fc0d682ff003e0c4c160806d13e607e404a82eb04461b74021875714be43d452c406d8b2a077c154812700d2015417284af0bc9016675680438496288c51689bb0296191440640018392024c00f80b300da42d40ed89f305d6280413f8655211602dc0cc89a5000212e42e382010aa227d43458ae90052010c559852f048e385a000c9a5019627cc175827f0caa422c0d680b705fe007c05f818d024604e40a083e707da04fc1018183236201642ec80210002049c33a86fd041e18442a889f50dc61014394824b0de5083e0ff858b08d216aa0ccc3750166280432a908b05d606b417f8f2b009a17ec890819907a606320ccc13907ce0fb4689818280db01b40cc41f9a072258a0d9c04b03b5066600f90b503b627cc17d824b144626ec51785d10336403a036c5030166007c85a81db13e601b404a84b90402083c3ab824b207203cc4dd40958332271c52f8a6117163d72036c01f016642d40658503134a06b405b82ff00da0c8c5a08fcd03220b6c04a8021036617245f141b3803e066436286e28333092c51689bb203228ba0c1c05500d2056a059c01f0ea502c62fe85d9175a03a2033c38901d10166290821923bd015606680cb01dd00f62b88e87069e3a3200fc03d1faa019c059801f0a36196c6d287691fee3f5c271818303a205fc058916b062a2c543b782ab054610ec02a80590317070c33e81f717d60834609405985e63cf402c4055803e00f4393401f8166019c00f818b017e0b0c02a401f8166019c01e850303320fec25c8387017e037c788801f007600dc65a41998a0602cc033803d033219645bf8bcd075e15541f58f1d181218ca0ccc0bf031700f47ff8574816702cc0fc80b300ce0bd40c1c51b044a0354182818189f2194c27d85fb02df169409341218c520b7c15d40b3807a089406a82911ffe189431580bf0a46147c05982f5001a18441f583ef007a0a447ff806103963f04377820e816700f42ac829080cf00f40338181097202fc11e8f11009202cc32d8da503060962059c067007a060425c80bf1e2208f402481e108d2072c0588121016632d480a820f07da05bc07e8530816702cc32a81838bf609da0c0c06707de019c01e81210e9a3f5c3b4804903c211a40e584b508ea0c140c08cb5030600f403381210e9a1da47eb8049044d0606033803d02421d347eb80b1031605fc80a82c90285048618280ad17ba06a40c04067807a04840cc825b0cb206cc1318cb500ce146c3b48fd704ee01242fd822680cf00f41318cb500ce02cc305853101e60fac08284d108ce08346854277860a08f478880490e81098e0e5874308d2018400281e1047902ce5e289890165097e02481e084b700f409080bf047a3c440bf8049031a07842348259178a06cc0e58cb484b3089c6d241b3807a04840498199860a02b45ee81ad030308fc13b80050bc1048601e81210e9a1da47eb804903c211a423981810cae15b41fb8e0e830300f4090874d0ed23f5c02481e1096a11d423482cf03020bbc01e8769044a03541828577030717ec0c14181859e00f4090874d0ed23f5c02481e108d206040e58296830304843a6851b007a1da47eb804903c212d40d98259059e11d42348f5721c2161c12f86770ad62922090c03d044a035418280ad1ffe2f7411f862f0c4a018405f800509860bb42f08f75058e172a033c76304b60974469403d80ce04840d5803d053a0b043768f4c807b019c09084b9007a02fc6d281811e72120c0cc82bf058a1d0c0e5856b000a11a425181e10d950666033803d024212e405f8da503023ce429881ab033219547a683ed027e05bc07e8328833312e479c83ed0ccd06060498067024212e405f80ad0482478c191803d060a0dd485a8f130e820784189865508d211d4870858707da11346f082190e261ab2090c067007a06640c080bf1b4a019c0cc8121030319645e683af03020b6c2fb82f28243019c0908f39007a120c13182bf058a14c416b825b04ba0a1c46942d78a620b143b182879fa2072c2b580f309464772131c06702423ce401e8b651e2e07dc3b18483195614c20ccc06702423ce401e81990cb2383c14382bf04c60b1215fc2eb0e86072c00391a084c714c4131825b04ba234c1f586e102dd098e3b1853107ca098a143c03d00ce048479c8199007a019c32c8e0f0d7d066605f8da509060664143825b04ba24a409488d2850f1d8c16685310e8603cc01d86d683330b340cc41818cb20c5416181810369))) (q (q (ReplayFast.packedGroup 6 0xde40ae80650ed910761848a40876b0a1479a822285d3000481c897885c3038c170414f86f2140a083c14f020d0b16162841d076a0ba22b6ca3314a640144e044b19d3638a449d8e0484f33a7413c84b1069633622b0cd631b8e0a2473e455f800207cc526440b89b20d0215fc40b057d15666a285591cf1157629e80ea896b34f425a8e62842f20542aa80e781ce038c10b82808ab30a3471d455789b20d1a2a2cd391c9a0a3471941898a8a32f40c48e548a8b15141ab835919911516739835b198914b6789801c895f0b6c5b0401d895e0072290c54f04d2189a282cda9088f111c69c425d8caa0972274c2ff09bf019431044dd9e6a07fa26cc4d909b9134e17f8065099500be0178afc89a301947ff815c825f03cc097402f88061dd2015c02b006600bc63d44c983863432261c3df138512d61478dac84af1dd41ce808c831f095c6ec818e889719642d1844a811b08ac04644b19d3a33520b7c30302dd12be2579055199112be1a683551979128e202839e88df00d42374499932629da242ca15097a2a9a23fce4d1a720edc72041e983d2395a015ccbd005634ea237c02f1919016624f85ff00b107a66fa81e91b55119e2348d7e88c735146d982891c75117e2478bd1064d0d4e22f84631ba20d4c649446386960d3c64b445f992a37341ac8ddc88a7391465d834f1c81112e161891e888f0a24719443d86f2157a21dc4470a89109600084e8884310f49024415800226d2200c0010ee50fee0008ec8812f13e404b43f98066114a1fbc00113cd0f5600086de87a700047db42758aba09d21e5c6471f3d082616d846d08d61a24104430f85fe0c3a1e3c6451fb90a563258294878710942f643af83de1aa21d4cd391b520a3c7264065800201921d0c26506110e1e5478a150687099448743359b56396410e8cbc865300046868d47043a31ea192c65b1c410c7672d8dab051e34ea17dc65f00810ba61d487251d890b9600781de85c710541e184b085c3039c077415382a6015216ccc4d06b6314a16bcf8915a1061e1728186856b10cc15a42c59c221c847d8841c857f039419d42bb83e2379a15ac6411ec605aa156c6410ee2116214eca11143e430c50a405d8cae0172115c0ed04550a5e31a827e850f1304826842084ef146c259427585be0a0203bc077068509b602581de84c7191c2b78faf1f3d09762ec812684b7366c4e9424b87aa092a12cd0f1073a007a0bcd10b02f1092e470848482bf11cc23d85ab02bd092620d8435138908862f18220848b10c421789ca844f10d421689c08443104c20a83bb1f15086e7208e450696391a10ccdab1cb60a2c71a4217860203ba108c001197a36ac1088e1c841f3f447d5420d83de155a102c1cb0e8611a418e41f98612292a0c6c1cb0e8611ac0038344831717ec61241839c3a32f410a8e588293123c2458e588283000436740bf8002386c72582151975025665c86b71c79022632285b880db126424e89eb1be101865748551227e1a2a02cc3490a0100fe31c8202807b137c036401f8bc63852009c6530a85000601f80130002194c2a180610396004c01f80010ca6150c28b80bf007a002c28a800d07de0fac0828093003e111c2258f1716ca0ca41db81f7064900fe0008013007e016432b854300c2072a02cc001002602fc6d282f4807f0004009803d0016007c01f865700ba150c28a808903be27cc85c801f007a000432b8013001601742a185150112077c4f983eb064a44bc25c8058811300140078207029100fe01f8013030632d201fc01f007a000400980bf1b4a01e404982b48027000400984f9003e00f489782eb040a13ec0e58093031617ec305865b05fe002c01f85270a7e049a01fc01f225e072c17582051a360bfc00580bf23fa049c14b856f0b4a0c4419283ed0319004e009849f003e00f4897803f00020bfc282853f09a5016602c824913761b844ac4059957a2312009c76f0282000400f803d225e00fc021912d03ba16b429489f30306016422f87450df642e468d8573012a004c3948b0701122faa0a0c001007e0f9400f803d225e010c89681dd097216b429490b1215e135c8b790ef000e0054244846d094204044f98ef707d61c6c7c5844d0cf102ce007868e807f000400f803d225e0bfc059803f1ed902ce3b78001003e00f4897865b01663d340d590e1012647f43bf877a816702fc000801f007a44bc32d846f23fa0bfc059814122de14141a482ab13e6060c0fc420b87f215420a0c01f007a44bc0598311017e000432d846f23fa0bfc23581410306062c0fccd1b0ad642e20c1c03d0125050631d91eb00da03bc15681268167007c01e912f0002196c89682ff059a02cc282847b0e760d22059c0bf0002007c01e912f0cb611bc89681dd13e60b348fe82ff08d611b41f383ed0b5647d4093806d0126346a04ac7350416085c657406d85c6081202cc67d0416085c659403d86f2000600f8923007a000405982ff003e06b45bf80cf017e02ac036865505d6422c16080590e86072c3b7800908d2128c11181df0dba0fc421f818280b300f4059806d0caa422c17f81ad003e00042db82eb0406033c0558b7f017e32d42fd81270b2a27cc02c406d816600f45bf801f00d900f600f89230166007c01e8be321161954036c09504ba091456489e923ee2b1a01ec01f0002) (ReplayFast.packedGroup 6 0xd64663415f85a203e601f80d105d63cac17f8467009a03e41f382c106f616ac85186210e3e057a07cc0d1007e0bac3058f2b0ede0bfc1bd90a30e3e03e4310815f86da416207cc71f059a138c15382ab13e6087c10c832b069e16e41ac857711d9034601f800b0ca614fc27c84fb01a217ec0b782c881a300fc27d84f90a7e194c00582ff0ede182c17585fb0c4205bc2c882cd07020fb409f808d000203dc50a86c7143902965f781ef193d00fe281876f09c60dcc2a0853f036200fc0528c2f05e214f40688a050c6a41641a9845f000203e42af82f70b922872052d12d225e4164198916b03f2003c339403f836200fc6178eed1eda138c179853d140a034431d820d014a0fb438940d1940a181c27a8001122e47bc48c403f83623bb47b6831105fe44b4179818713e600fc160820d01a2057a106c4e3231a281414b86ab00020b520afc01f054e3cf201fc2f3059a0f9c09c820d02be00fa0c3c1dd04da0aac0c34297852e281400082d684c3000404641b1836230bc13082f2836344b41798261089a112426a80790be2152c1ef801f1e7a0a9c0d846ab943a47bc50f463b8eca240a106c3ed07ce113412c8a050c76083215dc2bb18d1160e1f683ef0b1103060ce80c0852f281414b90590b0603e22c0c433086a272a27ac607237a07c40fb80bd1931131673583ab1ce913060f981f717f90426216810887eb106c4fb410987ea130426286ab1d76042476c433580020cd20ddc4f9037511e60008a02837300040dc425d85fe097202ec47900b90c060058379108506c618081b085c71604171432d832e404a18dc31b065902c62fd80b0837706ec27a422182b20882358c50b0a1a1a72356cad3022e2b6a354cd43051a38e234dc32b08b903e607c8ce48d2f001c358469586122b72345c68b1bfd1a3e4ce80788b37166c37a457788ae1cb4384857706c519be0d286c889831304632432b83420caa2bbc0850cde15dc4e3404997c20122345cd21051e363a344c00908eb457423a91608cff0a9c16f812685370c0413f41538602054a14bc8c51206236447e81a101e60a6c320907683cb0794140423993e60a8c07b41e383c60e0411c829681ef03dc046467d854627ca33dc19b08b919e65318437139119de0fb81f3183919ce0ef89f28cdf02144dd4165920223f447d88d902ca23ca2dac6470b6919b60fb81f31835199e18182c6874f394c72d83a71ca9197e014803317f9082e6d58e5703ea30e2030c20b00c119763368b0a8c771c4c05246079b6239c40fa8c3c896701cc8b5404983b612cc02483708b0729341a943f98a960fe22bcce8f069e334a1fac57907ea160a2c7c01122c1160e6288dd68af337ac6248dd0898b3bbc76383ab1dd5130654d8c57074e317a256c4bd0a6d117e7638cfd069e3b7a227c6e90c290fd61d883a51bc9039e073828287870d3c1ad8ee4857f047c2d483df057e456a19fcf6718ba0d745f942d78b72331200dc01b06d60b5c2588379197616e4312420d9202240c46c88fb11f20f0c47e41b9834a06e200dc3250035079e19f8444807f47ac01f413380d24052098ce4119760d6472340f9817a316200dc0f90002006c09882d7154104c6225800106f20b5c506895711da26e408980f3174e02e42ef8a1e81f3006c2d683790a520fd43b790e11c92390461b8df3026236a42488029026612b4106874508be021c3398cbb03ce03e48248d3887eb006c32b90850b960de4005805d0a8614542bc83f5089a024c0c443f986de03ba1fac3790016145428b84c48237000408d43af86b63162127c97b128e0fd44bb411b9a8e34bc10a8c7a8037046c1b5837305ae0de41d7800111da28744ab81a50c8e1174397872d0d0e175400d87690c0e0cc426089251371006e26b8f1304f2093c2608cdd17e233546508cd719c200a4247801b089e0fe487944c1817a31341a78c4e875f0b5c1bc85291c8230dc6f98e491976390c247802315660ebc112834f010e181a143c00111d904c67208df31c9236a409884ad050d12c60008aa0862f2364481831711e5046e16b858f06f214a431c836b11a2167408d8f0120ba12c41e883f107460f242608583189a1a0474d45ed8bda44d231cd14d11e918d647a8a7b120512c6258835b1942335c49d8cac8c67438c47a45a78d8235642d38d668b8b0b645f8458f8cb63d340c9858f05ae0f542e2458f86f200040498f008a2701cc1a341f983f2163c32088f5144a144c51f459d8b3a18cc1ac835b1d6118ce66f835719b5181e50e8a0b11da181c509462f8bb60bb22e2c37306f228744ab88ed142626e405085c48c4b0c2450846159f322902195c1a50655181e3238512853710dc14d45ff80723daa2c1c8d1098233522bdc57b0b0611da2f6cd4d0e8d023e034808e8b3b3a94750835d19a913062ce8593064e1bdc33284c1095a17b465045fd98aa0a3c60245ed86b638222f5d0c1143517961a58e688bc305e413645df85d6283a2eec56f0789174679e82f28b9315a450f405f8c96017a2e2c37911da3f14398808520390afe15f80ee8b73022c84f45b39882305410e8bee8b4b0d9c8df40538052014a2cec48f092a3ad22c9c029006630122c6c4f31c95161e3a885368aef14444cd42e185c20a12251c0ef01ca128a2bacf99151d0b7615282dd01dd0ff60a683fc8ae3)) (q (ReplayFast.packedGroup 6 0x25143b390db12ce042c4b0416183420494879845d138605cc0b0426f87c2456c166422d8c963de20ebc0471f8105ae1df8f6e821f043c17f8037174606b42db87c9006e011c0828ba3228e00dc00383bf00cd043e1bc8503008e041400380371e7242bc17f8ba3035a16dc3e4803b00120de432a82eb0c1617ec79583b50bc227cc8b58feb006e0e8c01d80ed06f202dc087805e82cb09fc14080150e210516877808c80bf286c50c805f1371029e1bc80a7028a2402053c37902ca23e405383df11f505960b283790c8e15bc0b58b9d11e216642da875f0e6619ec46c416b86f218e20b2c379118a0dcc47b8379085a029c0b288ef1c1e196c319416586f210b4323826f0e561c3435d8b6b02ca0a640eb8287180d059632384550e5e1d6c47890c5048617e48eb414586f2029c1f288fa814f0de40a280a7120505160a285e702c905160a28379014f029c31c414586f2236432b85430a3223dc70788ef172a240c84d84810e5a0cc42ea83eb089a0ccc47e84130a7a051418b8355169105961bc89031202165c0b2873302d505963af8f58814f36941bc851b11de146447b80a702ca231425c8b9d05d623b447888f303f6224c369822c82cb36941e8811506f2236428a85170cb6002c48288f90af60bac21f83eb02c90d0609382a707010cde0fa8d0c864738ec61a81f51b4d0bbe15581dc85cf32345f781f5198d08fe27b823e85c7012c2ca42038b6e033c056820282ab05542f542d587d62bf420e42c99462396214dc2ab05dd02ae05584c6852f3dec16a4255808e08461f5810483f3191c12a410f8002084424d81f9021d098673d825b99960d6c72d4257808e080212ac64b156908de4178255060100f601e8237024d08fe2798ae6843301940464075854a01d2107c6dd023e01d603a80ee841718ac1918ffe838714bc63441bd87b61b6a0c5c3cf001216ec281804d0a02062c31084d507b2263a0d4c493091639e20acc04706f23e920a1c219041502467d0808880f312cc82c405986f21342023c3ef008e072402c80790616011c1f6837921c228040488a1d142a26e450d8a1f0ad24362048c30b00023be42c483a880f301641f690e1123a0fb4023805921c2032c0d4800107ce280477c8bc900d2085c282406984ae107202cc047039201e4023813900b20bfc0d4806905820de406583ed216a0f9c1ba82f7012227ca03cc0470272016417f8055035201a41608379019604fc1f690b507ce0dd403c80918b2a08fc575830e80f300040a282ff00f627cc03c8091088a113420281590caa1dd481982e681230bfc216809080f329544e082270c8e366a02cc379008e032c09c83ed2216015402c807b00f201940ae86431e21024657e82b7178501660238139027e442c02a81a907ce0de406583ed0592050c15580590386111202cc2c9000202442c482b700b206f45e189fd0387056417641bd80021074105860703860d5c6da4143800227cc20e8257056e10b48a98bc2812300041308afd054627cc20e4079828a0bb412d815913f9011e1f783e7008e16dc0d480cf041e43840a180ad17460fb40488297037a47ac03c847308d611ec1718336812316dc0d48143019e02bc0548ba307da0de4281804d22d60c2c7c6829b0122111482c429796c20bda023c1a9019e02b414b80a9215e04fc057906d07ce08f402342978352033c5d183ed052e1dbc3a181cb001211ac23683e71f1625c40488337888a03a214bc13f0352033c05780a906f20f9c023800116c23cac8b59058808f06a406780ad01560fb419b8aa1052e27cc02381de866f06a41f682c1036627cc17b429785360b24550867d0119091e1238e991be20a246c6406d80da3d6a12dc2970c8e096a17bca151372287450b819b0bb90bc63178610808f11a402342e79ed213742c585f508d212dc349407580ea0b9c38882e085df2bac09342d796560b5c76784931d990b5e245848d1da10b5673b8c6f03d6384a029c053005219c203bc40900ed0aee1e183551d7d0ad62cd8728853b19dc15d41b385fe2e8c79c81b285370de4438429786122a5a12fc43507e9096e7cc825a82a32a145468151152508f6000852d16c108663368ad4841b0d5c1a68d7683f327bc89941e598f6332c1468cb883c70a6c26540d18712103a01fc03f0b8e00fc1f780d0836328442528a1e830f0ec41d28e6e81a300fc0c3876f01a20fac2e081b105223cac0f182d50839078e16389f30546041407b41b18ca20b0c084876f020a06c40f184df05aa15b408641e385d6041408489f301ee0c440f141b18ede0cdc222804d06f601941b681e50119061e28180d1807e002c29f8109036204241b9803f07ca0fac068410985fe199a068c5c11dda1dbc29f86570b5a049c0c382c703f230bc17784430bc60e6406880ed20924164000829d02120d0c38541f9858e0d240938eed0ede44bc17784430bc60e641a080d1209241620c3c6570b8214fc093912d0586061c16185c10cae14fc09385cd225a1dbc27181dd13e609d40fc8001020a02320fcc2b5143d06c627c84fb0a4e18820c3cc2d19a23f5c12f823c82df027c053890c82bf1aa473a40f98d662a9201fc093007d034616280d10002023433e844e81a34534547403f81a203e4148803f02be0fb409f876f1e56182c57e91e10d2a1074303820b097a) (ReplayFast.packedGroup 6 0x14c5e783a3076e0eb47738edd0aa606f425140539d7e0d5c76f80dd1af21254733800100a603cc02d405398c602dc02980451da903765e7803704820c7c06dc0dd01b64502120c037179e023a099d10b0265088631882e280d30de4034420f834e1b0c023866e83d326040f4420792ae011c476400d801a16c20f0c57f0b6107660ba8974832300fc2a1403d973a06446d28277007a27cc0e481d8807b00f40e481911b4a076632d851907aa1d0c00380d3003900f60d584b903220f9c1928139210a196c70782ff06f20fb401e82f701262d820c8c27f064905b62dc805b010a23b20a2c047058d01a60a281911e7201a400080650a060c14023843d02da003c0ec91b70bb61d748708aa082db140c0a2843d03223ce4056806900ca0904000805b03c243840b68a1083c3051403283050b2a18820c8c145015a01a403282410a0609cc06680ab08ce0782034c4d70a0606440348145046a0dd42ad860f20b101a63b7814503223ce4139804713e61a3c03482d108a501a61f583e5020a01a20c8c503028a02b41828273008e1c5c0668f97009a02ac2338a010322078434789f30212081c1f28221088a0bac16a420787e2083c141808c83c30c14056823503c21c5c2ed8119019a011c08483f10c0a0afa0a2c50309ae081c023869704e6410417584d720da05740a242b580020e1a072d113080611ec31f839f15da0392137cc0f1aea362c1378d8d1ae60ad46a48369805214bc54e85a506a509be1c0836d1a3e352400082b5181e140c1b480b705220bac137438186da347c6a481f1181d0db62508d73056a3e5c643834f0a0213546be43699b1610a46ba42b5981e0ad46c68d4906d2321c6c586811ae90da61b48d7d056a36341a68d7286d30da468f803906f23daa15acd49056a303c0fb8d8a856b362c6a48001181e14a41b682b51a3d0db61b68f97190d0db660785291b16352405e8d730be635d21b4cc0f1b1614a46a4800105690d4e24781f71862458a15ac2b51ae90cee26a84031602261c00a839f067611b43018541221d0d0e21a805a837b154c0de434186ae179219cc3c910dd0c7e1e481028607000427f8cc5043a39ca10dce351a760a3472d418b87be461a030c0610c1e0dd418583790436442c250919303162c0a10dc4e321c212c409ec309008e0de409e895c80c30fac02383a302120b34181876f0c0a17ec1bc80b706ea0b4418882eb1e72178455189f30682017c030410987d6086c02381091f2e0e8c1bc80b705a20c4417580cb009a080485a82e1063e27cc030431f808e0b442ca84e90119086e7cb83df21c20c7c17583eb008e086c00089571422016c50e8427142d086e30783391af6086a19ccf9707510c7e18582ec859f011c1558595026e0b3c85a8f3885df03cc8ec413d948e28fc0d08116826f18a4311817905dd023e023813d026e023a18bc3b708a10c3624f8b9b175616fc6a042a19c7e0a841868cd3017a312a186c2a1016e024a150cc4b0542370c71f80011d2e10a474542b5892207d42f642a19d120a8466980391f2e3a641a68ff11d1d0a8603d8e8906b60d642bc8e991d26128489e413b8126183c0a74135880634b2099d049027604d409942878caa194c14842818a0609fe1bc803e84df000450d8a0f11da016c0a5864b12e9095673b8c41056a3982106c127045241c423e41d79f5e3f120e9cc67041a35b41a88d6882c30e9c0c384c481b7036c02a402d805a009c5f740a381ae009425586610e2a1ac434e9163071e0ce405183688257196c707410f88da11a42c7915c815f3cec878909280af0c7c02b405b937202bc4a3804711b60e844e9810f00b62772087c0af0972251a080c1770d1903b602890c8815f03b408089dd134226e432381a108462e1425e8051015d04061f580ed937203b408089dd11b601444ea81a107ca275c08786870e5e2b32087c1150342198c095410181da236c02886470cc62dc2076c37913b6192c0d0845d0e6e1bc407689d31372099c18640ed93aa03b44ee866306f2276c3258b7f139e044c87940ed93720de448d89da81c3192c7f283c681a312f404440c18e62250202dc04700b603844ef405b80b6276c02388db01da250202dc04711b606944dc84bd01a2277c02d842d13aa108c1f189d680b7191c02388db034a116439887491372030402d84ad01da276a060c04701da14c202dc647008e236c0d284590182276c25e805b084615bc4eb83e313a9030632381a508b20bac4e880ed128e474c4e789b9034a116439885070e561c8c397868700a243245c2817713ae031c06085a900ca0d5412e901113b103b639586d90e5e1b4417589d1173a26e44e78893211a166487e89d713b21b1c0e881d30bb227544e68441072234a420840e18c8e236c0d284331c010346219864111b6069422c872d0e7e13bc06891850ad62772068c4ef0866190406888db034a1164396873f230a15cc1f589d481a319042198379008e06b44ed8947137213bc0d084590e5e1cc43688749062a273c0898f810c32186c150853903da2bda057c9db06f2236a02fc10f008e02bc070805f22b60f9416640af808e040202fc1ad04de033c05480af1746075c076837901c20954068838902c2017c000904a84df011c0eb80ed00f6445c08280dd01c209bc1088161808e0de4116816112ca)))) (q (q (q (ReplayFast.packedGroup 6 0xacc3bc90ed052e01f419e810b00ca18941248424802b016430686010c16019c074801500ca0c342ce4015801215540e2860d01d60a1400a83750711019e306860b0311002630580930c1a1674305800905da024c02c860d0c02019a004c60b0126016430686010aaa0bac8768bd7002a002415382f701d100262aa90ed0012073c008801505d6182c04980590c02158c7a6819302fe02bc1e0844b15fe2d843bc81de815f0164158833d01ce28da033c33b061901662aa8283221a2e7c02c815301250166057857f0aaa0a0c886801505d60b6c79d81c50c1a182c03380470596016478040af8aaa0a0c004910d039e005430680af173e1abc0e286010c1617dc0df81af00aa12bc02385af041a074a0d7c555050600543068f3b038a182c049806780ce0d1c88682eb012618341a4821707da06ba1a4c36f01d10d1e2aa8283002a18340578093037e183430085f701d208361a3898708d608320efca1d078a285a0bcc17903bd0cf630085f7024d0cee0328188865f34ec69f834d1a8d0c961cd910107310ba604682a307510b3e000818885731dbc1ea423781aa000411b41d5918e068408982b9059e1cbc174891900b603cc09686830d9a0bac0ea864c85d3426c02d42cf8c8e068419e42b98c8e068419e890b03421bac46642a180ca0a44143819084570a84115423b87ca2a42115c22b000210c411d8379008e25e415c8b7f12f60ba44ab42b9808e00041bc897912de099c103423b918e0b0411d422b8746000411582b908620b3c463823b000200f425c8915122e0ba625e8262859f00041bc804712f20ba427082670e5a25bc2ea8f390b5e01ec0b442b9800208ac07a81950002241421881730226115c483872d06f2175453f816304ce094403d8a791e722992150c19501ea2414218817320f108ee871890a8457081c55d8a0c8433450c1a24087810e016a0f5c705064a1a9c0438b10806f00dc1e49156838714fc2dd410783923ce4102410385120a3c15040198932006411280aa8113187404440aba29a01d2052cc6b038630f2051c1270bb20b7203ac047020a01d451481ef008e028c05290e1059a0a8c5628379158612f4231800114d9029603a8a29040a07ba051c075014628a40d680a500f60c540d981ee814b01d4023874b13ca03cc08280a3145206b418a80a5036631ec5f481eb18ed029603a80470e9627940798105145207245368001099101d605181ad008e1d2c05680ab00ea02940d680ad019e19641058315201246c4025c04b05a502960d680ad019e19640e4820b062a02ac1bc800505a61db411d903300ca01a41758103014a0bba081cc011a8e3d4c0aa40ab808e041c01b80ce80eb028c023874b020602ac2c480ad035a011c0678219059a072415c876d0476019403a822a857306b405680cf0392011c15185af000208aa10cc1ad015a033c0e490e105dd02ae10c8563008e16bc00082eb061602b40d680cf015640cc5008475039208aa10cc0470b5e0de431382eb015a06b40678a010392086402385af00020e34177421989e600043058b0f0571040e05681ad019e0dd4081830b0caa0bac819821904de41c48a2860b1e9e074a10cc0ad019e072450080ab0416158c16784750432049a081c3790b1209bc197850320a60004081432f8d462bba051ca8f06f22b6c27980470e96068400083750d5900960d081150b2e191462383d7206e1cbc39580450eb61c3408a859703420f5c1978645218e108c09290370a8e12ec01280a323990c968b180451635039688580e4863f442c19d4107a216041a106d10b041901d688580748407442c101429ba2160a6a186d10b0cfd09b6885826c8303442c0c042bfa2160afa182d10b07f10bfe88585e085ef442c2ab42e3a2160ed2170d10b09b10b76885840a80ab442c02a42d5a21617a2169d10b0e8106ee88581ba8097442c0254229a21608a215dd10b0691088e885822283ff442c0ff42b7a2161f2214bd10b056d055e8858156824f442c09340efa21603ba13bc26504ce24641bc8ab684e743a46054241a2160c32109c3e7073907be4f980a503de084c3b7835b052d084e052821303ee07ac7064213814a316c0f68c2a83df07bc05289f3042607b40e48bec842727cc0e48bf683df02944f981c9194502964f981ef014a072466340a583de02944f98f770ede0d6c73b41ef814a27cc0f782130392327a109c0a513e63ddc0f7835b0ede37f20f4c553077902960f480a5188107a63b789f2814b30fc4f981e9007202941ad8c3883d31d0c4f941bd821e3c0a086c9c70106286a081c4f31a8d039e28d900681bb043407e894481b70de40238962814f029c47f408f80724372031c3eb0889014e175805b141e03cc21a91e68043014c1a6835519ce0374029834d011e002401080371ade442c24b828f05123b3c7428ea30aaa2c3c40a81c505b60a9471680550426018a047c053069a442c0de80dd092e023c767810301b635bc01882891d0a3a8c86e85551c5a018c06680cb05c20b7407340638aaa07048a08b0f22ba0b4c0f4806281b7036c1e641038002395a047c053069a0374047828f1add023e88581bd01b60f24885808f020506f6029834d06a23b1a06ec053069a374c029834d06aa0724673405380a633cc27182ba80a7024c75f83571dbe03746bc80cd0196) (ReplayFast.packedGroup 6 0x2f40fb85f31ab501ee037806502763592032c593180a358c03286f70cca34e43dc8d5a80df01bc63f8d6106b23562037cd611ab201bc6ac8d6101260d2c1ba91211ab901be1ab8d6480cb12541938065074609bc6ac835b069a0d5c63f8d5d1ac201bc2038b690452356c6028d6309c634e4297836906a6004c1b3821880cb158c1d18d591412169c1ad834d18fe03946ae405d820a09ba029c05d00a612e4000801112ae019450c80ab0c96016c079841f1f4d0196055864b0002017402980110972255c03285a3141a01d6533805a80cb000402e8053002219640328f3d04ba283c50f800108b6016a029c07500ba000403d8a0f1e46000405580530a52039c241407b8156014c000807511da14a4241864500b6052c4ba4075800202ac134805300ea231c2948483097a016c13183ed01f101d6055852900a6120c0008269097a191402e8065024606840ea890700ea246432a805b01e60e5c48885a9024e09742ed8913097e242203ac053015614a424184bd0ad6075a029c0ab00ba00040238053061601d481c807b04a229cc8d98a7480f70174029830b0002287c50e8047015601d48d9903880eb014c02e80b700023ce403d81c921c2287410380bb1f89014e02380ab00ba0c1c0328001017240e4029825114e6068425e81d7084615bc53783df00e9014e032805d062602e40298137024e074402380ab2072000450e86d5141a02ac0008a0b0a220bf40239039143a14a411685cd00ba06b40328fc50e5e1cac396875b0e721cfc2cb8a1706ea0afc08080cb0161014e02380ab00ca017405c9039000207bc50e8001015614a402e8fc50e5e1cb43ad85d50e7e014c080ca1f02aa465205dc72d0baa1cbc3438001124a016a05cc76d008e3ffc0568233059902ae00080ab00ba286c01e89570176283408981010172287c4aa8fde8173000402d80ab00ba286c01e895701e602ec506811306f223b417580b9141d0406055800100ba286c01e8957017628341bc88ed0202287c02d896b0bbd040600080ab143a039e3b3805a8177000402d80010156017450d80bb143e0c0403281811b4902ee2f3805d000202ac50d865b00ca02ec18a81b5058605f409082f281770004055805d143600f44ab80f30bce0de4476819d0cb6019450e863d0ad610ac8928a19142e16a42e840ab80ba004400080ab01762ad402d82eb025102ee02e82eb0cb60ae4032854305024382055c00100b602ac02e8011000202ec01e80e712f6231c4b6814b16b9039e05d8373015632ac02e819b00220194000891715162a7c02880a102960be40738113022a2a0455685a9174e04bc55c868504ba17540cf8ab0817702ac0008a89017625e402e81ab000224540cb80110906191c22e872f0da21d6c0808f4d050e04a63b38ab682030174008848300020b0453f824303da43f205dc0010156245402e801100a202ea073c66b235902ee24180010c8e2e1482d9158815700041bc805d00222ad432380ab00f600041bc804712f206548c040ab80020de4055804712f201740088ab50c8e2a240a582f9035a033c04c80bb01ce2aac8ad81ef040a14d4079816b02fd03de8848202815700041bc804712f2017400880650eda3ce47ff80ad0392039c11990e080bb000402e83790252452c02e837901ee0574112810107d602aa080c1010252000420c805a8203192c000805b01ee04a40798125047503de02e800102b20004550800100ba04a4080804704ce03dc0d084bd08462a4402d80b7028e08ac07a90e11e4a3df46b1414780ba0de40ae822507be02aa094c05d008e0de4000896f12ae099c4bc410180ba0de42b881d10002039c07b86d5233903de000907e81cf000450d8a7f02522ad202ec05d05220a1c03285430542019402e829109f244bc1b9855b06d6183c13c405d80ba0ad41f580e680bb017432781a708ba1cdc37880f70002287c02e80e707de42cc4ab40f780ba039c07b80010c9e069c22e82650e5e1b440f7814703a2040487583e51221051e03282910cae06d42e6842f0a86138c2b982ac80bb039c000890b1532190450882910cae01942a18eed07de25bc0288b851522168402e40e78002051c54b8a9901ce242c0d2819312de15a41e2827c832700040a38a9701ce2cdc54c414781ce00040a38a1f000223b40d190d1175d051e07b90c301cd04060008a0d04ca241a073c0e707da0ad207bc00104ee2a62073c00105220dcc1688aa1023e438407b81f705b2039c30b8bf081ef3ad446885ff0041017614880650322150c896823700020aec23b84a121c206c2025c1ef00e2438432c8311009601c42e3801109720172025c275028e012a02ec2110119004632c805d035a12e40e282c303de06cc0a981bf0022445c26985c701ed017632c8101038a0b0c02e81bf09720fac0c940f9800203e20c9cf6f0325017602e8e0f03ba07ba0e2d0e1037f07bc837804300e106be2fe8c18832714840bfc4c104e5054e169820b03b50406080811f8ede4382080c2c304fe119c03281ef03ba040401f410b9cb20734728410180d23ffa075c0df22e9039e6268c5305b214ca071c08512950336177894501fa257a057c64916d901f601389ec80b300042d9401584d2191c0288101216d002600480590aaa0714306860b002a18b402a80cd0196047c15780e3054a)) (q (ReplayFast.packedGroup 6 0x25c406b408383de041c870405f835a0c540258be300be19641ba81ad062a17041f2808307d60134023804f00a60cba06bc0530039035601f811e817b105c03c40b5800213cc2c340b386ea2a32056cdaf03ea30ea04fce71187a397c2148db0812f04ec8724083808e0b7417083450166055a03bc053026100c60188d1080ab0dec03b80548033147419e401180320c1c25c874b002e0f9400889fb022a09c4397868701da2702008c4b9060e1d2c00c83e5020a03cc00b864b060e1d2c092801114a1006625c80190586025a00cc097013e23e2008c0110b85005e00b808323c1005e4ff8019126a2bc400b805c810727fc00c8093015a105c041814b05d62b3a041c019126a017404189f0815b0174000801902ce24d200cc9ff00ba022c21a8047134e065422b8199024d00460088018813f012c1634099853a181a04bc1050a9e0192042c4ab197d01e62068341021501a60298c01186a0a341448c4320de3052024c06912c601e452989c701ea012447f810500a604340498c7a80d3271c02488ff00d2021451d814b045a25d2042c069024201e4529856f01fa021452c804911fe065c218874f21c61cbc523871907720bac1be837f1b26296a034c06900f2294c0428a59013229841bb809714b60df46c9409980d201e452982eb148e0f4c50d406980f2294c2188a3b01fa01a425c8a46810b02141f48120812f426c14f8420810b01e452980fd0862012447f81970e9e1cb42ea808502d1005e21b801680f30fac03c83ed12c501e603c83df14b101e6091822d0eae0492024c05d138e0124530880901b501264e380db00f2291c079809700ba0bac51d8049145607ec0298655035a422c07b805f1a5d012617580530caa02b48458f3900be072485a903303a216540a9804901f1025e06d81a100f2291c52989c708620bac0b88a3a80f3271c06d864f004a209a034cfb30bae382a01fc04d007d01861f68212809b0dd402983790a0601343b790e109c61814845813c809b01840d6814f00a6183c02680cf06ea01e2026c14f00c20de402680970ede014c500825721da0232030c14f012e01a40848ba300c101a60238105029e183c2fd806905a20b1c176824d07ca09641cd8097008e0b1c3b7805313fa0b140978614812f182c1bc824080df011c1bc899901e627e2002c1bd000a1a2202ec05b086a0174555806f12f204540798aa880df016c023891500a601bc04c8ab680df011c48a819707da2a9421884570e5a17548a88f6507b901765ff805b07be2a9420c8a95024602f403783df0246016c552810501e6014c55a81f904c615bc82d805d143641bc19b406f8586012c50d404f85de0372024c22501aa13f419e404182aa392a012c581082e10d4124842d044e176404b89450082078402789c7009204844a287d30fae009426140498342013c4e38c470e5e1d6c0f081210092158c02d8f090c3a1052027c1e102421f54797824b0ac60cf42c880ff1f89010602083790ca613ec029816d0126070c0c88cba8083251402089c709c606841ba89bf00a6045a020c9c70c96138c4a281a111b2014c0b6805b0d2204444df89bb0a4a02d41ef89c3022a11e434d861d0e5a1cc41eb87090a0e1d24061853706e2013c8b1806f06621984244804106c1025e1f68226809318447978655138e10e44de404380a6105c0218f991421010e021805b0336014c20b804911da035c220816d142a03f409480c520ce05d404f8a131032282c29286470c9609740908a1b0b3e025c6d241298336411a06bc04911da016c0298a1f013319040ec90648093016c0248a1f06f2286c094805a8093105c1bc8a1b09c21cb42ea80b7040e34042ef404380b6066c20b8a19029a010c476820706f2286c23882528087111405b844900b628640cd841702da035c309864f0c8e192c5088121143615fc02184651e91010e0a6805306620ccc509804300920cb404c809f1e32282a06bc0b71432066c400880500a6105c22c87310a0e031406190670132027404f809b0dfe284c505852501ae0cc41b9856681af066c22c872d0e121cac391814d0eaa0e8c1fe835f06c6035c24a82fa82772abc0fb81f3184104b619f8bf5075e31aa058c221025901f62bf80b0806b00d403e41378002020c0cb8f4a825f08e487040618c160182096c18f05fd01ee0f182b100f5048650e81210cf2298c4e4812d14be0de448080178372426c0ba80170e5904b60908a63139204a6029876a824328744e48435024204a41168a5f1392066c096873708b104b6378863705d62922090ca3d1392052c094822d025a2404023843502420c82096c129045a25d44e4412986f2240450e89c9086a020c029819b0252411c0624129939205d44f841278e5e1cb434385d5025a05cc0b1412192ca03cc4e44113a2c6395a080c51b0a2e146417280d280bb16bc02e40ff9f4216d207cc2e90d150326064870e81cf19743944087810a021a072c1050d32019205ec1050b5e019205dc00901fd02860d180a10b0a2db205cc0350cbd00c601980311d6d02c6328843e815705e40f7407b824e0b7c11140578956015a037c50106f613545f040659ab2358c69c80ab00ca3594602807b18fe01bc05e81f7069e357426a860901622eec0228d5a816301bc0328d6507460c7c50440ab80f631fc60285291a72) (ReplayFast.packedGroup 6 0xd9c01a8053001a010400983a300da013c19a846f064e435c02c86f50cc2458c25a802d1b59023600782c30096055201ac0530069015e1e48188806b0034020801f809e3c02006c053003e0034064804f16ee062200fc0c9009e014c780800d07d6007c1a183ed006a028c043824e806b003c02e805b01e6174a00fc053007a0324009804f001a007c00e8d2d0236011c200831706b61bd46618ca900ae32fa00fc03f00260eec1df800d031607941ae815e801b014c00f83bf0019007e2ec844121e21044176817b0caa3d3401f843e801b1104006801f019210fc32a80e1011d007e046917700690036064801f08820f3c18e821b07220324243800d0311007e1d18441087e195417690f1072a0e4c00f8f3b0532025c1ab8012812f391c8ae8e71187a37e40738e54811f0fac1f682d10a8901ce69d805f86b631ea01ec03d1c99010e047825a807b00fc0098e5b06b6013c665402f801e018a016c03f0162009e0138cbb228e0622013c02705160704780813f005a07bc19182a3058e012c166402d805a004a013c02704c23dc400981c121c200b659486a10cc2004c1ad80251871009e013802d0026125c0e08bef05ce331c0e38cbd0a5632fa013c1c100260874013843b1ee232ea013c013043a32ec2b181c10026435c02c821d043e451c181801304f612bc23080eb197a05940c38043193d009600780631c9e0d9c089401b80260d6c00e80311985004e620801b001e36d401380971cee004c66480631cc20d9c0f591628027025c0098037004a39ca009ce77188200bc00786a10cc2004c031402f80363964017804f003600745b09177057900be6da849d00522afc0e3401b801e006c72c83a3009e00740c4806306de00bc2f782d5020900be6a38a31075a39b40f48e4a8037003c72c825506ce018a009c36722c63982007c00f06d600bc06b400f86e6003c00d80e5066207440098053142608bc50580b91541004e0c690e1001f00bc789805301ca0cc42948013007a0b4416386570b460b841a2800f00e63f5c02f80a7142602cc0508a10807b004c07280cf0202034c34b81ef00b6014c1b580b301f6255a009c3ef007a00bc02980e50a52004c28d810103de029c50580b31422048405680ae8027004c17a40e581ca0dac0178b6103961d0c235800706e60d12072c3731e25037e7538ce106b63ae205ec28f00c901de06f8c53017a01da06fc04f01bd038610481ca81bf138c2e240dd80a21e4206dc54b060a365c07740918c3e311c30e8090819b10e400b4039808e046c1db81408017002c2e390e1007215fc1f780cd00c900e62bf83ef0209002e2be8f030b7a183401c860b0016001c19e80d301d1033e0178da4819709a42564077809e01da064c76f007e014c064804f016632ea064c03f21c102f60178f2a817300bc09540358aba0322018c4031abe11ec2a58b010a260b5419c4019817200d4018400b80160062006c00d0bfd02de006832a8023003400840b3801a05b2053c00d014d02c60068132815b00340b740ab801a23b2054c00d121d0296006891881470034463409f801a242a04cc00d122d024e0068906811700344844083801a24e203dc00d125d01e6006890280eb0034473406f801a230a035c00d1195018e006837a80170034005405f805e2e54055404f801a024a009c02f002501360008e3d1972085470c40478002060a021c29901cd0106281802f8ede00fc02985410a7e006c017803f0a8214fc00d81ff0376453c1f590aa805f0ea40fe80df00f50086017832e801b45340238021001a25bc1bc899912960fdc28783751321003602f804f008600340d08041009a176408c850908290136021806300821944010804d008e0bc42bf85c701c9017e0d0802106f2017c57189f9033e107c816405f86f20134021804100fa005c00681a1004227e42188a6a80870034010837900862b947e2872f0e5a1a1c2ea89f901162492021c00d0042011c1688042809f0034010804706f2013c165805f0087014c021405f95ca474c565404f804205140278021008e0392027c00d008215fc3288053004201340238e4b05e23f0403284f300dd0036010837900ba192c006807514f100361bc805d0342014c0108c470e561aec0068a69142207bc0e88c07016500361bc805d0342311c3958723009e168c02086510c96014c010804d06ea003408c80a30bb2176c05e8150801b20bc315851f0a46003420b83e507d62a446138574809f0de402e81a100a6008454b8375151a03845084043809a1632020c2f5004301341bc8021008201240298025014a3104279804280830084026804706f202dc04c820100a6010404181551cb239dc0c28e6080830084012805306f2012404c83750392011c100804d016e19541758a0100820b8c04682bd0c1a13cc04f404181322804175865500a6011c020805f059a0dd40d68201019600840268379041640cc14d80b11e2201ac0ad8b6900f20cbc220804e80830c2c010804d06f2014c0204099835a033c05485b717460adc010804d00a600740c48345008611ac0e5823c81070e8c010805f009a0de42c4805302aa0b2202ac029064d008606d81ef0106011c02f82cd05520dd4026837900a6072455f8143069a00841ab805501310086056802081b707bc0d6804d1746033c79c826d08e6))) (q (q (ReplayFast.packedGroup 6 0xfc0298013005a017a012c1c100a60c7200cc0250192070400c81af03e20ea200cc0070382006424e81c70d4a1bec032831701bd009605e8ea6804707042b0402183de006e010802301e6006a011c04f0166014c0018c7a8043001c4ab401b800e016a00bc0b71f8a1cbc4f0875b01110006028800080174534005400f806a036a001c053009e02b41e4800f0e0e013c0648013003a02540178031036e0d9c26780210292005c61c8cbd004a394c72780230e0a1c042a680d909560114001869f00fe02042728074802f0324009800f009e00840a483c90e0e02540db801b06b615345f78cbf0956011418d84e5099a005c65483ab1f9e010a010ce5706b6331a007c0c9002600dc01380cf1b55002e003809f001e083c0298029001600ac20d84570e62141c06380c507de0082015c00b07e6003c107802902ea05dc12f84570e5e1cb434385d521f203b41f7894a801700ac007820f00a60324014803907de002c03680dd132d002e00585d90b62105c22b87310a0e031c01080c48073003c015820f019200a41f7817702ea002c01c85d90b62105c22b872f0e5a1a1c2ea90f901da252a01cc06d132e192c028903680430144071400f8042003c003809e801f00a401c84bd04d2003a01cc03907da00e4046864700f600a40318051170a0f7c02c4039811e005c046802900f625043978687034a15bc13583c500c60f9c02c402b8082014c0038057002500a60038a108003005401d8087009e00a400084ef09da13cc4be805b12ee03c421a84e112d21cb42ea8709005625ec023833106be01341ef803912e50136017836701920fc41d1844119da04b467e859b00a900ae02d80c900fa16bc0b44001805200ec0278087005e0444000805b12d210d401584e0800300ec118802f0192253c0268417217610b42ec894d03c2254c674803b005e013421680c919de030400081a50c96141c3a480c5018614dc06586ff0976173a026c03b022225247e9802b8e5a1c241b1833117c100a601d8087034a192c20d84a90e561cb439887230e12141c3a4804d00b61eb43d7800109e602d41fd8295018a0d9424780290c36143428581750136027401583fe809b00ec254872d0baa021c253404797c200ba01dc007014500e601c856f010a01bc02d80010a7612f44a2403981fa10c487183a30b5a15bc082826f0b12066c1e5872d0baa1cc42838f650076011c25e803905d6256a023c09705d6018a01dc56f01fa10c41d185ad020a09bc2c4860d1b0500e64b7813700d500ce2cc80d080570e2c37a8327070a0e0c3344021800e2a5a00ac00700b9004602e897b097a003e0d28090800f00440338041009e003c003801100ce00541d180210b1210ea010c0110002004c2b18038802b001c0108329002200040098067001e3f1c00a4021800e0cd45b080010026008401d917700390086003800106b60a24646401187da013c00880070042032401580cd087500ae1f785890192001c027801106520084306830307660cd2010c00101920282008c04f0192001c09f84da800f3f44019802100ce00040278041000e011c070821a800f000401080670066013c02080071a8a39e4200828d0021001e0008033009e0084039802b01aa07bc00380651c9a018405f400780e21d0c00382050042013c01980050556003c1688001007a01e408d828d009901e611a830e80e7000423f8039007e004a015c48f0002013c015802100ce0c9c37b86650082004c1ad84f3226a32fa030c28d01c238ca019c0c90042019c316800f1ed20b3a010c021019218b4019800122a60622019c0011e01005600a80728043000401e83e700f20fb4064800100c2156401083ef0436048c0008033062e0edc14686fd002e30d471b8675223a07bc25e807105821a52010c001002606a46008d3b04de34dc69e81b70a9212ac041877500420c92041c319002e01542738f1a80c300041f680c9002601843ba807280f3000406480651c9a0a34719804f015d00460708e3a801f003c837800f0b8e002c000801321c2012427883eb00f2295c4e582451ff5003e00783ef00cd003e00784b90002004c1f580390021003e000801307de0fac01c801709e2020c0078ade8077000405840398002138c01c80d3000200ec05c40d389c6000419a8027019f0d6c646403995fa1dd401c81350039033619483b7066902e61d18fc1220a0582058cda7043a32e2050c01300e713cc00b4067819201cc033800d014200042798012815f038405f4067809e0004033407381620194057804f000200fc0398012815f3dc405740b19e3a02be0068104815b062401f8130814f13bc009400f801e0332008c00f0021005e00780168093003c024405d801e0172050c00f0331025e007898c80f7003c03d4075801e01d2047c00f13f102360078ae4810b003c4a8406d801e2b8a031c00f133101660078ae0806b003c0f38062805b0a3c01e4015801e0034020803500a6004c016805d00b213bc0078013011a26c402e80a502aa00541f6897c80b3010402980130612015e0078d4e805b003c006804100a6004c0168309047d00b6027800d0082014c0168059008e038402b821a80b3003c18c803500a600340208013011a0b5c4d883a300ae00f4015856b0aca0c9c37a84f309d60d6c45e869d010a331a016c00f00c6) (ReplayFast.packedGroup 3 0x16029801e8003006c008800100a600647e8805300d2006400281ee8023001c00e801b00a6004403b401d8016006c32c804b0586168c2e5906f003900a62b1800c804f00540648053014d009602e8ab9004a287a008c051002100960198a82803b438400d400f8312003c00e400980120a4a011c0091b6500860048d0c8033002460a4013890a0172004c0c90006070400990e10092002400c80230a5e047200cc009088d004e02980030026454c02780ac802700fc027800902060704123826f0aa20a2c1ad8c7c8013000c00980190b8e02ec0048583021e008200cc0130012070487085830035004e02780250032)) (q (ReplayFast.packedGroup 2 0xb040498003014a0bac02d808b04c6002401480a8800b0324002400d802a001c000803b003a026402980ab097a005a001c56b007a41bc0114001802a001c00580c90002014c0d584b9000a04e416082710e5e1d6c013802500b6000c0e4906f001a003a001c00b000e000c25c80530042008c07e83ed0025) (ReplayFast.packedGroup 0 0x80070016005400680530972026405584bd000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27878 : (runProg 6 (evenMask 217) (s27878,get4 s27878 0) p27878).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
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
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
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
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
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
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h28 h38 h48 h78 h84 h86 h88 h90 h94 h100 h102 h104 h108
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s27878 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4189 u84 84) u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1063,(R Z5180 u78 78),Z1063,Z1063⟩,⟨(R Z2319 u47 47),(R (R Z6734 u68 68) u88 88),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u94 Z3216 94),(R Z7329 u116 116),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u38 Z256 38),Z4494,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R Z1283 u90 90),(R Z5350 u86 86),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u113 Z2537 113),(R Z6891 u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3420,(R (R Z7588 u98 98) u99 99),Z3420,Z3420⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z4782 u84 84),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5980 u68 68),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2802 u86 86) u102 102),Z7033,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3644⟩,⟨⟨(R u79 Z745 79),Z4959,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2086,Z6344,Z2086,Z2086⟩,⟨Z3005,Z7162,Z3005,Z3005⟩,(R Z3978 u78 78)⟩⟩,⟨⟨⟨Z35,(R Z4248 u84 84),Z35,Z35⟩,⟨(R Z1101 u30 30),(R Z5209 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u38 Z2353 38),(R Z6762 u68 68),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3248 127),(R (R Z7408 u88 88) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4640,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1366 u28 28),(R Z5397 u86 86),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u113 Z2574 113),(R Z6920 u28 28),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3488,(R (R Z7648 u28 28) u98 98),Z3488,Z3488⟩⟩,⟨⟨Z562,Z4806,Z562,Z562⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6056 u28 28),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2849 127),(R Z7054 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3724⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z5035,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z2135,Z6444,Z2135,Z2135⟩,⟨(R u127 Z3050 127),(R Z7199 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4030⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4301 u86 86),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1180 u88 88),(R Z5261 u84 84),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2380,(R (R Z6804 u68 68) u88 88),Z2380,Z2380⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R (R Z7502 u28 28) u88 88) u98 98),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R Z375 u40 40),Z4732,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1426,Z5462,Z1426,Z1426⟩,⟨(R Z2670 u36 36),(R Z6951 u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3542,(R Z7746 u98 98),Z3542,Z3542⟩⟩,⟨⟨(R u108 Z610 108),Z4902,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1918 u102 102),Z6140,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u104 Z2899 104),(R Z7089 u88 88),(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3793⟩,⟨⟨Z864,(R (R Z5066 u78 78) u84 84),Z864,Z864⟩,⟨Z2168,(R Z6568 u98 98),Z2168,Z2168⟩,⟨(R u108 Z3107 108),Z7225,(R u108 Z3107 108),(R u108 Z3107 108)⟩,Z4072⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4362,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1197,(R Z5311 u84 84),Z1197,Z1197⟩,⟨(R u49 Z2515 49),(R Z6859 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3318,(R (R Z7537 u88 88) u99 99),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z441 65),(R Z4757 u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 Z1481 94),Z5740,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2745 113),(R Z6981 u28 28),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3595,Z7813,Z3595,Z3595⟩⟩,⟨⟨(R Z692 u30 30),(R Z4932 u84 84),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R (R u38 Z1947 38) u40 40),Z6228,(R (R u38 Z1947 38) u40 40),(R (R u38 Z1947 38) u40 40)⟩,⟨Z2961,(R Z7114 u28 28),Z2961,Z2961⟩,Z3864⟩,⟨⟨(R Z967 u84 84),(R Z5090 u78 78),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u108 Z2271 108),Z6700,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3165 127),Z7270,(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4132 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4193 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1074 u86 86),(R Z5191 u78 78),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2330,(R Z6742 u68 68),Z2330,Z2330⟩,⟨Z3220,(R Z7341 u28 28),Z3220,Z3220⟩⟩,⟨⟨(R u38 Z266 38),Z4510,(R u38 Z266 38),(R u38 Z266 38)⟩,⟨(R u26 Z1296 26),(R Z5360 u86 86),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2541,Z6901,Z2541,Z2541⟩,⟨Z3436,(R Z7596 u98 98),Z3436,Z3436⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4787 u86 86),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z6000 u68 68),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨Z2806,Z7037,Z2806,Z2806⟩,Z3672⟩,⟨⟨(R u79 Z750 79),Z4984,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2099,(R (R Z6364 u88 88) u98 98),Z2099,Z2099⟩,⟨(R Z3014 u90 90),(R Z7170 u116 116),(R Z3014 u90 90),(R Z3014 u90 90)⟩,(R Z3983 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4262 u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1141,(R Z5215 u84 84),Z1141,Z1141⟩,⟨(R u38 Z2357 38),(R (R Z6767 u28 28) u68 68),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3253 127),(R (R Z7424 u28 28) u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4668,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1375,(R Z5402 u86 86),Z1375,Z1375⟩,⟨(R u49 Z2596 49),(R Z6932 u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3498,(R (R Z7658 u28 28) u99 99),Z3498,Z3498⟩⟩,⟨⟨(R Z586 u28 28),Z4835,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨Z1782,Z6080,Z1782,Z1782⟩,⟨Z2859,(R Z7065 u116 116),Z2859,Z2859⟩,Z3756⟩,⟨⟨(R u79 Z789 79),Z5040,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2143,(R Z6464 u28 28),Z2143,Z2143⟩,⟨(R u127 Z3063 127),(R (R Z7203 u28 28) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4046⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4308 u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1185,(R Z5266 u84 84),Z1185,Z1185⟩,⟨(R (R (R Z2398 u78 78) u102 102) u112 112),(R Z6816 u68 68),(R (R (R Z2398 u78 78) u102 102) u112 112),(R (R (R Z2398 u78 78) u102 102) u112 112)⟩,⟨(R u63 Z3271 63),(R (R (R Z7509 u28 28) u88 88) u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z379 u40 40),Z4736,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5507,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2700,(R Z6957 u88 88),Z2700,Z2700⟩,⟨Z3564,(R Z7764 u98 98),Z3564,Z3564⟩⟩,⟨⟨(R u15 Z620 15),(R Z4906 u78 78),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1923,Z6164,Z1923,Z1923⟩,⟨(R u49 Z2921 49),(R Z7094 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3823⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R (R Z5071 u78 78) u84 84),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R u108 Z2175 108),(R Z6596 u99 99),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u108 Z3116 108),(R Z7236 u28 28),(R u108 Z3116 108),(R u108 Z3116 108)⟩,Z4100⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4424,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1201,(R Z5316 u86 86),Z1201,Z1201⟩,⟨(R u113 Z2525 113),(R (R Z6878 u68 68) u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3325,(R Z7544 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z450 65),(R Z4766 u78 78),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1499,Z5841,Z1499,Z1499⟩,⟨Z2762,(R Z6999 u98 98),Z2762,Z2762⟩,⟨Z3615,Z7817,Z3615,Z3615⟩⟩,⟨⟨(R Z696 u30 30),(R Z4937 u86 86),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z6248 u28 28),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨Z2977,(R Z7129 u98 98),Z2977,Z2977⟩,Z3874⟩,⟨⟨Z974,(R Z5099 u78 78),Z974,Z974⟩,⟨(R u108 Z2278 108),(R Z6713 u68 68),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3198,Z7288,Z3198,Z3198⟩,(R Z4146 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4202 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1082,(R (R Z5197 u84 84) u86 86),Z1082,Z1082⟩,⟨Z2344,(R Z6748 u68 68),Z2344,Z2344⟩,⟨Z3224,Z7387,Z3224,Z3224⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4532,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R (R (R u26 Z1309 26) u28 28) u30 30),(R Z5367 u86 86),(R (R (R u26 Z1309 26) u28 28) u30 30),(R (R (R u26 Z1309 26) u28 28) u30 30)⟩,⟨(R u49 Z2545 49),(R Z6905 u28 28),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3454,Z7622,Z3454,Z3454⟩⟩,⟨⟨(R u15 Z517 15),(R Z4793 u86 86),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u94 Z1644 94),(R Z6024 u68 68),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u63 Z2815 63),(R Z7043 u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3684⟩,⟨⟨(R u79 Z757 79),Z5004,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2110,(R Z6388 u88 88),Z2110,Z2110⟩,⟨Z3018,Z7175,Z3018,Z3018⟩,Z3992⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4272 u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1155,(R Z5236 u84 84),Z1155,Z1155⟩,⟨(R u48 Z2361 48),(R Z6778 u68 68),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u127 Z3259 127),Z7488,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4692,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1382,(R Z5410 u86 86),Z1382,Z1382⟩,⟨(R u49 Z2610 49),Z6942,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3517,(R Z7683 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4857,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨Z1871,Z6100,Z1871,Z1871⟩,⟨Z2877,Z7069,Z2877,Z2877⟩,Z3761⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5050,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2153,(R Z6488 u28 28),Z2153,Z2153⟩,⟨(R Z3092 u44 44),(R Z7211 u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩,(R Z4052 u78 78)⟩⟩,⟨⟨⟨Z158,Z4320,Z158,Z158⟩,⟨Z1189,(R Z5292 u84 84),Z1189,Z1189⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z6826 u28 28) u68 68) u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3291 127),(R (R Z7523 u88 88) u98 98),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z406,Z4746,Z406,Z406⟩,⟨(R (R Z1446 u84 84) u90 90),Z5705,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u113 Z2727 113),Z6969,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3575,(R Z7768 u98 98),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z634 15),(R Z4918 u78 78),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u38 Z1932 38),Z6184,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2943 113),Z7101,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3831⟩,⟨⟨Z917,(R (R Z5076 u78 78) u86 86),Z917,Z917⟩,⟨Z2189,(R Z6620 u116 116),Z2189,Z2189⟩,⟨(R u63 Z3128 63),(R Z7253 u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4120⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4460,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1207,(R Z5324 u86 86),Z1207,Z1207⟩,⟨(R u113 Z2529 113),(R (R Z6882 u68 68) u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3352,(R (R Z7561 u88 88) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u26 Z465 26),(R Z4771 u84 84),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u94 (R (R Z1550 u78 78) u86 86) 94),Z5851,(R u94 (R (R Z1550 u78 78) u86 86) 94),(R u94 (R (R Z1550 u78 78) u86 86) 94)⟩,⟨Z2768,Z7012,Z2768,Z2768⟩,⟨Z3619,Z7851,Z3619,Z3619⟩⟩,⟨⟨(R u15 Z728 15),(R Z4944 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z2029 u99 99),Z6280,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R u26 Z2983 26),(R Z7135 u98 98),(R u26 Z2983 26),(R u26 Z2983 26)⟩,Z3879⟩,⟨⟨Z982,(R Z5122 u78 78),Z982,Z982⟩,⟨(R (R u108 Z2291 108) u112 112),(R (R Z6719 u28 28) u68 68),(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,⟨(R Z3203 u30 30),Z7292,(R Z3203 u30 30),(R Z3203 u30 30)⟩,(R Z4164 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4212 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1089,(R (R Z5203 u84 84) u86 86),Z1089,Z1089⟩,⟨(R u48 Z2349 48),(R (R Z6752 u28 28) u68 68),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u63 Z3237 63),(R Z7398 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z300,Z4548,Z300,Z300⟩,⟨Z1341,(R Z5372 u86 86),Z1341,Z1341⟩,⟨(R u49 Z2549 49),(R Z6914 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3460,Z7632,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z543 79),(R Z4798 u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6040,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2840 127),Z7049,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3710⟩,⟨⟨(R u15 Z761 15),Z5009,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2130,(R Z6412 u98 98),Z2130,Z2130⟩,⟨(R u63 Z3025 63),(R Z7188 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4008⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4288 u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1174,(R Z5246 u84 84),Z1174,Z1174⟩,⟨(R u38 Z2365 38),(R (R (R Z6796 u68 68) u88 88) u98 98),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3263 127),(R Z7497 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z356,Z4708,Z356,Z356⟩,⟨Z1389,(R Z5417 u86 86),Z1389,Z1389⟩,⟨Z2656,(R Z6946 u88 88),Z2656,Z2656⟩,⟨Z3534,(R Z7687 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u108 Z601 108),Z4888,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1885,Z6120,Z1885,Z1885⟩,⟨(R Z2883 u40 40),(R (R Z7083 u28 28) u88 88),(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3765⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z5057 u78 78) u84 84) u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z2159 u44 44),(R Z6548 u98 98),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R Z3096 u28 28) u44 44),(R Z7215 u28 28),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩,Z4061⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4328,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1193,(R Z5300 u84 84),Z1193,Z1193⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),(R (R Z6844 u68 68) u98 98),(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,⟨(R u127 Z3297 127),(R (R Z7529 u88 88) u98 98),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4751 u78 78) u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1471 u30 30),Z5733,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2738 113),(R Z6974 u28 28),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3589,(R Z7793 u99 99),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z660 79),(R Z4922 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u38 Z1942 38),Z6204,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2953 113),(R (R Z7108 u28 28) u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3859⟩,⟨⟨Z960,(R (R Z5083 u78 78) u86 86),Z960,Z960⟩,⟨(R u108 Z2218 108),Z6668,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3153 127),(R Z7263 u99 99),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R (R Z4124 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4482,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1261,(R Z5341 u86 86),Z1261,Z1261⟩,⟨(R u113 Z2533 113),Z6886,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3393,(R (R Z7565 u88 88) u116 116),Z3393,Z3393⟩⟩,⟨⟨(R u26 Z475 26),(R Z4777 u84 84),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5956 u68 68),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2781,Z7023,Z2781,Z2781⟩,Z3637⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4949 u86 86),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z6312 u98 98),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨Z2994,(R Z7149 u116 116),Z2994,Z2994⟩,Z3883⟩,⟨⟨Z1023,(R Z5145 u78 78),Z1023,Z1023⟩,⟨Z2313,(R Z6729 u68 68),Z2313,Z2313⟩,⟨Z3211,(R Z7316 u88 88),Z3211,Z3211⟩,(R Z4180 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4190 u84 84) u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1070 u86 86),(R Z5184 u78 78),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2326,(R Z6735 u68 68),Z2326,Z2326⟩,⟨Z3217,Z7330,Z3217,Z3217⟩⟩,⟨⟨Z261,Z4496,Z261,Z261⟩,⟨(R Z1285 u90 90),(R Z5351 u86 86),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u113 Z2538 113),(R Z6898 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3432,(R Z7591 u98 98),Z3432,Z3432⟩⟩,⟨⟨(R Z507 u78 78),(R Z4783 u84 84),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5984 u28 28) u68 68),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z7034 u116 116),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3649⟩,⟨⟨(R u79 Z746 79),Z4963,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2089,Z6348,Z2089,Z2089⟩,⟨Z3008,(R Z7167 u116 116),Z3008,Z3008⟩,(R Z3980 u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4252 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1102 u30 30),(R Z5210 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2354,(R Z6763 u68 68),Z2354,Z2354⟩,⟨(R u127 Z3249 127),(R Z7409 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4644,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1369,(R Z5398 u86 86),Z1369,Z1369⟩,⟨(R u113 Z2576 113),(R Z6929 u116 116),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3489,(R (R (R Z7649 u28 28) u98 98) u116 116),Z3489,Z3489⟩⟩,⟨⟨Z565,Z4810,Z565,Z565⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6064 u98 98),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2850 127),Z7055,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3733⟩,⟨⟨(R u15 Z766 15),Z5036,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2136,Z6448,Z2136,Z2136⟩,⟨(R u127 Z3051 127),Z7200,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4032⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4302 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1181,(R Z5262 u84 84),Z1181,Z1181⟩,⟨(R (R Z2395 u102 102) u112 112),(R (R Z6805 u68 68) u88 88),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u63 Z3268 63),(R (R (R Z7503 u28 28) u88 88) u99 99),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z376 u40 40),(R Z4733 u78 78),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1427,Z5491,Z1427,Z1427⟩,⟨(R Z2671 u36 36),(R Z6953 u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3550,(R Z7755 u98 98),Z3550,Z3550⟩⟩,⟨⟨(R Z612 u68 68),Z4903,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R Z1919 u102 102),Z6148,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z7091 u88 88),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z3794⟩,⟨⟨(R u26 Z875 26),(R (R Z5067 u78 78) u84 84),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z2169,(R Z6572 u99 99),Z2169,Z2169⟩,⟨(R u108 Z3109 108),Z7226,(R u108 Z3109 108),(R u108 Z3109 108)⟩,Z4092⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4364,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1198,(R Z5312 u84 84),Z1198,Z1198⟩,⟨(R u49 Z2516 49),(R (R Z6860 u68 68) u116 116),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3319,(R (R Z7538 u88 88) u99 99),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z446 65),(R Z4761 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 Z1482 94),Z5744,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2753,(R Z6993 u98 98),Z2753,Z2753⟩,⟨Z3596,Z7814,Z3596,Z3596⟩⟩,⟨⟨Z693,(R Z4934 u84 84),Z693,Z693⟩,⟨(R (R u38 Z1948 38) u40 40),Z6232,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨Z2965,(R (R Z7115 u28 28) u116 116),Z2965,Z2965⟩,Z3866⟩,⟨⟨Z969,(R Z5091 u78 78),Z969,Z969⟩,⟨(R u108 Z2272 108),(R Z6704 u116 116),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u127 Z3166 127),Z7279,(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4140 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4194 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1077,(R (R Z5193 u84 84) u86 86),Z1077,Z1077⟩,⟨Z2340,(R (R Z6745 u68 68) u116 116),Z2340,Z2340⟩,⟨(R u94 Z3221 94),(R Z7356 u98 98),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u38 Z267 38),Z4512,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u26 Z1297 26),(R Z5361 u86 86),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u49 Z2542 49),Z6902,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3437,(R Z7604 u99 99),Z3437,Z3437⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R Z4788 u86 86),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R (R Z1629 u28 28) u30 30),(R Z6008 u68 68),(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R u63 Z2808 63),Z7038,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3675⟩,⟨⟨(R u79 Z751 79),Z4995,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2102,(R (R Z6368 u88 88) u99 99),Z2102,Z2102⟩,⟨(R Z3015 u90 90),(R Z7171 u116 116),(R Z3015 u90 90),(R Z3015 u90 90)⟩,(R Z3984 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4264 u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1151,(R Z5219 u84 84),Z1151,Z1151⟩,⟨Z2358,(R (R Z6769 u68 68) u98 98),Z2358,Z2358⟩,⟨(R u127 Z3254 127),(R Z7433 u28 28),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4672,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1376,(R Z5405 u86 86),Z1376,Z1376⟩,⟨(R u49 Z2597 49),Z6933,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3500,(R Z7663 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R Z587 u44 44),Z4837,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1783,Z6088,Z1783,Z1783⟩,⟨Z2860,Z7066,Z2860,Z2860⟩,Z3758⟩,⟨⟨(R u79 Z790 79),Z5041,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2144,(R Z6472 u28 28),Z2144,Z2144⟩,⟨Z3068,(R (R Z7205 u88 88) u98 98),Z3068,Z3068⟩,Z4048⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4310 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1186,(R Z5267 u84 84),Z1186,Z1186⟩,⟨(R (R Z2399 u78 78) u102 102),(R Z6817 u68 68),(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R Z7510 u28 28) u88 88),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u104 Z383 104),Z4740,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R Z1443 u90 90),Z5605,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u49 Z2706 49),(R Z6958 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3566,(R Z7765 u98 98),Z3566,Z3566⟩⟩,⟨⟨(R u15 Z621 15),(R Z4910 u78 78),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u38 Z1929 38),Z6168,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u49 Z2929 49),(R Z7095 u28 28),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3827⟩,⟨⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R (R Z5072 u78 78) u84 84),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨(R u108 Z2178 108),(R Z6600 u99 99),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3119 u116 116),(R Z7237 u28 28),(R Z3119 u116 116),(R Z3119 u116 116)⟩,Z4104⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4428,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1202,(R Z5319 u86 86),Z1202,Z1202⟩,⟨(R u113 Z2526 113),(R Z6879 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3327,(R Z7553 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z452 65),(R Z4767 u78 78),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u94 Z1530 94),Z5844,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u38 Z2763 38),(R Z7000 u98 98),(R u38 Z2763 38),(R u38 Z2763 38)⟩,⟨Z3616,(R Z7837 u116 116),Z3616,Z3616⟩⟩,⟨⟨(R Z697 u30 30),(R Z4939 u86 86),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z6256 u98 98),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u26 Z2978 26),(R Z7131 u98 98),(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z3875⟩,⟨⟨Z976,(R Z5115 u78 78),Z976,Z976⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z6714 u68 68),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R Z3199 u30 30),Z7289,(R Z3199 u30 30),(R Z3199 u30 30)⟩,(R Z4148 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4204 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1083,(R (R Z5200 u84 84) u86 86),Z1083,Z1083⟩,⟨Z2345,(R Z6749 u68 68),Z2345,Z2345⟩,⟨(R u63 Z3232 63),(R Z7395 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R (R Z297 u78 78) u86 86) u102 102),Z4534,(R (R (R Z297 u78 78) u86 86) u102 102),(R (R (R Z297 u78 78) u86 86) u102 102)⟩,⟨(R (R (R u26 Z1310 26) u28 28) u30 30),(R Z5368 u86 86),(R (R (R u26 Z1310 26) u28 28) u30 30),(R (R (R u26 Z1310 26) u28 28) u30 30)⟩,⟨(R u49 Z2546 49),(R Z6907 u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3455,Z7629,Z3455,Z3455⟩⟩,⟨⟨(R u15 Z518 15),(R Z4794 u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u94 Z1645 94),(R Z6028 u68 68),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u63 Z2826 63),(R Z7044 u99 99),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3686⟩,⟨⟨Z758,Z5005,Z758,Z758⟩,⟨Z2115,(R (R Z6392 u88 88) u116 116),Z2115,Z2115⟩,⟨(R u63 Z3019 63),(R Z7176 u28 28),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z4002⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4282 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1167,(R Z5240 u84 84),Z1167,Z1167⟩,⟨(R u48 (R u38 Z2362 38) 48),(R Z6791 u68 68),(R u48 (R u38 Z2362 38) 48),(R u48 (R u38 Z2362 38) 48)⟩,⟨(R u127 Z3260 127),(R (R Z7489 u28 28) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4700,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1383,(R Z5411 u86 86),Z1383,Z1383⟩,⟨(R u113 Z2633 113),(R Z6943 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3524,(R Z7684 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4858,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R u38 Z1873 38),Z6104,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2880 u40 40),Z7080,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3762⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5054,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2154,(R Z6492 u28 28),Z2154,Z2154⟩,⟨(R Z3093 u28 28),(R (R Z7212 u88 88) u116 116),(R Z3093 u28 28),(R Z3093 u28 28)⟩,(R Z4056 u84 84)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4322,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1190,(R Z5295 u84 84),Z1190,Z1190⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6827 u28 28) u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3292 127),(R (R Z7525 u88 88) u98 98),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4748,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1447,Z5725,Z1447,Z1447⟩,⟨(R u113 Z2731 113),Z6970,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3577,(R Z7772 u99 99),Z3577,Z3577⟩⟩,⟨⟨(R u79 Z656 79),(R Z4919 u78 78),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u38 Z1933 38),(R Z6188 u28 28),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2946 113),(R Z7104 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3832⟩,⟨⟨Z922,(R (R Z5077 u78 78) u86 86),Z922,Z922⟩,⟨Z2203,Z6624,Z2203,Z2203⟩,⟨(R u63 Z3140 63),(R (R Z7254 u98 98) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R Z4121 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4468,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1235,(R Z5325 u86 86),Z1235,Z1235⟩,⟨(R u113 Z2530 113),(R Z6883 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3357,(R Z7562 u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u26 Z471 26),(R Z4772 u84 84),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u94 (R (R (R Z1551 u78 78) u86 86) u90 90) 94),Z5872,(R u94 (R (R (R Z1551 u78 78) u86 86) u90 90) 94),(R u94 (R (R (R Z1551 u78 78) u86 86) u90 90) 94)⟩,⟨(R u38 Z2769 38),(R Z7013 u116 116),(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3620,(R Z7852 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z731 15),(R Z4945 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6288,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u26 Z2984 26),(R Z7136 u98 98),(R u26 Z2984 26),(R u26 Z2984 26)⟩,Z3880⟩,⟨⟨Z983,(R Z5126 u78 78),Z983,Z983⟩,⟨Z2295,(R (R Z6721 u68 68) u98 98),Z2295,Z2295⟩,⟨Z3208,(R (R Z7308 u28 28) u88 88),Z3208,Z3208⟩,(R Z4168 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4228 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1092,(R (R Z5205 u84 84) u86 86),Z1092,Z1092⟩,⟨(R u48 (R u38 Z2350 38) 48),(R (R Z6754 u68 68) u98 98),(R u48 (R u38 Z2350 38) 48),(R u48 (R u38 Z2350 38) 48)⟩,⟨(R u63 Z3238 63),(R (R Z7399 u28 28) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z302 15),Z4550,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1362 u28 28),(R Z5390 u86 86),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u49 Z2550 49),Z6915,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3463,(R (R (R Z7643 u28 28) u98 98) u99 99),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z544 79),Z4800,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6044,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2841 127),(R Z7050 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3716⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z5010,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z2131,(R Z6416 u99 99),Z2131,Z2131⟩,⟨(R u63 Z3037 63),Z7189,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4018⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4292 u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1176 u88 88),(R Z5255 u84 84),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u38 Z2366 38),(R (R Z6798 u68 68) u88 88),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3264,(R (R Z7498 u88 88) u116 116),Z3264,Z3264⟩⟩,⟨⟨Z359,Z4724,Z359,Z359⟩,⟨Z1390,Z5440,Z1390,Z1390⟩,⟨Z2658,(R (R Z6947 u28 28) u88 88),Z2658,Z2658⟩,⟨Z3536,(R (R Z7737 u98 98) u99 99),Z3536,Z3536⟩⟩,⟨⟨Z603,Z4891,Z603,Z603⟩,⟨Z1886,(R Z6124 u28 28),Z1886,Z1886⟩,⟨(R Z2884 u40 40),(R (R Z7085 u88 88) u98 98),(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3767⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5058 u78 78) u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u108 Z2163 108),(R Z6556 u98 98),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R (R Z3097 u28 28) u44 44),(R Z7217 u98 98),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩,Z4062⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4346,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1194,(R Z5304 u84 84),Z1194,Z1194⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),(R (R (R Z6845 u68 68) u98 98) u116 116),(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨(R u127 Z3299 127),(R (R Z7530 u88 88) u98 98),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4752 u78 78) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 Z1478 94),Z5735,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2739 113),(R Z6978 u28 28),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3591,Z7804,Z3591,Z3591⟩⟩,⟨⟨(R Z669 u78 78),(R Z4925 u84 84),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R u38 Z1943 38),Z6212,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2955 113),(R (R Z7109 u28 28) u99 99),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3860⟩,⟨⟨(R Z964 u84 84),(R (R Z5085 u78 78) u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u108 Z2219 108),Z6672,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3154 127),(R Z7264 u99 99),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R (R Z4126 u78 78) u86 86)⟩⟩,⟨⟨⟨Z247,Z4486,Z247,Z247⟩,⟨Z1273,(R Z5345 u86 86),Z1273,Z1273⟩,⟨(R u113 Z2534 113),(R Z6887 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3395,(R Z7566 u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u26 Z476 26),(R Z4778 u84 84),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5964 u68 68),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2790,Z7026,Z2790,Z2790⟩,Z3639⟩,⟨⟨(R u79 Z742 79),(R Z4950 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R Z6316 u99 99),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨Z2997,Z7150,Z2997,Z2997⟩,Z3895⟩,⟨⟨Z1025,(R Z5172 u78 78),Z1025,Z1025⟩,⟨Z2314,(R Z6730 u68 68),Z2314,Z2314⟩,⟨(R u94 Z3212 94),(R (R Z7317 u88 88) u116 116),(R u94 Z3212 94),(R u94 Z3212 94)⟩,(R Z4184 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4191 u84 84) u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1071 u86 86),(R Z5186 u78 78),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2328,(R (R Z6736 u28 28) u68 68),Z2328,Z2328⟩,⟨(R u94 Z3218 94),(R (R Z7333 u28 28) u98 98),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u38 Z262 38),Z4504,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R Z1286 u90 90),(R Z5352 u86 86),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u113 Z2539 113),Z6899,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3433,(R (R Z7594 u98 98) u116 116),Z3433,Z3433⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z4784 u86 86),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5992 u68 68) u98 98),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z7035 u116 116),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3651⟩,⟨⟨(R u79 Z748 79),Z4964,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2090,(R Z6352 u88 88),Z2090,Z2090⟩,⟨Z3012,Z7168,Z3012,Z3012⟩,(R Z3981 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4254 u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1129,(R Z5211 u84 84),Z1129,Z1129⟩,⟨Z2355,(R (R Z6765 u68 68) u88 88),Z2355,Z2355⟩,⟨(R u127 Z3250 127),(R Z7410 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4656,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1370,(R Z5400 u86 86),Z1370,Z1370⟩,⟨(R (R Z2593 u98 98) u116 116),Z6930,(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3495,(R (R Z7650 u28 28) u98 98),Z3495,Z3495⟩⟩,⟨⟨Z567,Z4811,Z567,Z567⟩,⟨(R u38 Z1730 38),(R Z6068 u99 99),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u127 Z2852 127),(R Z7058 u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3735⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z5037,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z2141,(R (R Z6456 u28 28) u98 98),Z2141,Z2141⟩,⟨(R u127 Z3057 127),Z7201,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4040⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4304 u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1183,(R Z5263 u84 84),Z1183,Z1183⟩,⟨(R (R (R Z2396 u78 78) u102 102) u112 112),(R (R Z6808 u68 68) u98 98),(R (R (R Z2396 u78 78) u102 102) u112 112),(R (R (R Z2396 u78 78) u102 102) u112 112)⟩,⟨(R u63 Z3269 63),(R (R Z7504 u28 28) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z377 u40 40),(R Z4734 u84 84),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1439,Z5492,Z1439,Z1439⟩,⟨(R Z2672 u36 36),(R Z6955 u88 88),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3559,(R Z7758 u98 98),Z3559,Z3559⟩⟩,⟨⟨Z618,(R (R Z4904 u78 78) u84 84),Z618,Z618⟩,⟨(R Z1920 u102 102),Z6156,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2912,(R (R Z7092 u88 88) u116 116),Z2912,Z2912⟩,Z3799⟩,⟨⟨(R u26 Z881 26),(R (R Z5068 u78 78) u84 84),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z2172,(R Z6580 u99 99),Z2172,Z2172⟩,⟨Z3110,(R (R Z7229 u28 28) u99 99),Z3110,Z3110⟩,Z4096⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4366,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1199,(R Z5314 u86 86),Z1199,Z1199⟩,⟨(R u49 Z2517 49),(R Z6870 u68 68),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3320,(R Z7542 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z447 65),(R Z4762 u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 Z1483 94),Z5750,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u38 Z2756 38),(R Z6997 u98 98),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3613,(R Z7815 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R Z694 u30 30),(R Z4935 u84 84),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R (R u38 Z1950 38) u40 40),Z6236,(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u26 Z2969 26),(R Z7116 u28 28),(R u26 Z2969 26),(R u26 Z2969 26)⟩,Z3868⟩,⟨⟨Z971,(R Z5095 u78 78),Z971,Z971⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z6708 u116 116),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3175,Z7282,Z3175,Z3175⟩,(R Z4142 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4195 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1079,(R (R Z5195 u84 84) u86 86),Z1079,Z1079⟩,⟨Z2342,(R Z6746 u68 68),Z2342,Z2342⟩,⟨(R u94 Z3222 94),(R (R Z7359 u98 98) u116 116),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4524,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u26 Z1298 26),(R Z5365 u86 86),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u49 Z2543 49),(R Z6903 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3451,Z7610,Z3451,Z3451⟩⟩,⟨⟨Z512,(R Z4791 u86 86),Z512,Z512⟩,⟨(R Z1630 u30 30),(R Z6016 u68 68),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u63 Z2811 63),(R Z7039 u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3680⟩,⟨⟨(R u79 Z753 79),Z4999,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2107,(R Z6372 u88 88),Z2107,Z2107⟩,⟨(R Z3016 u90 90),Z7172,(R Z3016 u90 90),(R Z3016 u90 90)⟩,(R Z3986 u86 86)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4266 u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1153,(R Z5220 u84 84),Z1153,Z1153⟩,⟨(R u48 (R u38 Z2359 38) 48),(R (R Z6776 u68 68) u116 116),(R u48 (R u38 Z2359 38) 48),(R u48 (R u38 Z2359 38) 48)⟩,⟨(R u127 Z3255 127),(R (R Z7450 u98 98) u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4676,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1377,(R Z5406 u86 86),Z1377,Z1377⟩,⟨(R u49 Z2598 49),(R Z6934 u28 28),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3505,(R Z7665 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4852,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R Z1788 u36 36),(R Z6092 u116 116),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2870,Z7067,Z2870,Z2870⟩,Z3759⟩,⟨⟨(R u79 Z792 79),Z5048,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2145,(R Z6480 u28 28),Z2145,Z2145⟩,⟨Z3071,(R (R Z7206 u88 88) u99 99),Z3071,Z3071⟩,(R Z4049 u78 78)⟩⟩,⟨⟨⟨Z149,(R Z4312 u86 86),Z149,Z149⟩,⟨Z1187,(R Z5289 u84 84),Z1187,Z1187⟩,⟨(R (R (R Z2400 u78 78) u102 102) u112 112),(R (R (R Z6819 u28 28) u68 68) u98 98),(R (R (R Z2400 u78 78) u102 102) u112 112),(R (R (R Z2400 u78 78) u102 102) u112 112)⟩,⟨(R u63 Z3273 63),(R (R Z7511 u28 28) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u104 Z394 104),Z4743,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5660,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u49 Z2707 49),Z6967,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3572,(R (R Z7766 u98 98) u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z622 15),(R Z4914 u78 78),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u38 Z1930 38),Z6172,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u49 Z2932 49),(R Z7097 u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3829⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5073 u78 78) u86 86),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2181,Z6616,Z2181,Z2181⟩,⟨Z3124,(R Z7249 u98 98),Z3124,Z3124⟩,Z4112⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4440,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1203,(R Z5320 u86 86),Z1203,Z1203⟩,⟨(R u113 Z2527 113),(R Z6880 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3328,(R Z7555 u88 88),Z3328,Z3328⟩⟩,⟨⟨Z459,(R (R Z4768 u84 84) u86 86),Z459,Z459⟩,⟨(R u94 (R (R (R Z1547 u78 78) u86 86) u90 90) 94),Z5845,(R u94 (R (R (R Z1547 u78 78) u86 86) u90 90) 94),(R u94 (R (R (R Z1547 u78 78) u86 86) u90 90) 94)⟩,⟨(R u38 Z2765 38),(R Z7005 u99 99),(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3617,Z7839,Z3617,Z3617⟩⟩,⟨⟨(R u15 Z726 15),(R Z4940 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 Z2006 104),Z6264,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u26 Z2980 26),(R Z7133 u98 98),(R u26 Z2980 26),(R u26 Z2980 26)⟩,Z3877⟩,⟨⟨Z977,(R Z5119 u78 78),Z977,Z977⟩,⟨(R u108 (R u100 Z2283 100) 108),(R Z6715 u68 68),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R Z3200 u30 30),(R Z7290 u116 116),(R Z3200 u30 30),(R Z3200 u30 30)⟩,(R Z4158 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4209 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1086,(R (R Z5201 u84 84) u86 86),Z1086,Z1086⟩,⟨Z2347,(R (R Z6750 u68 68) u88 88),Z2347,Z2347⟩,⟨(R u63 Z3233 63),(R Z7396 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),Z4536,(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨(R (R (R u26 Z1311 26) u28 28) u30 30),(R Z5370 u86 86),(R (R (R u26 Z1311 26) u28 28) u30 30),(R (R (R u26 Z1311 26) u28 28) u30 30)⟩,⟨(R u49 Z2547 49),Z6909,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3456,(R Z7630 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z519 15),(R Z4796 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1657 u88 88),Z6032,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u127 Z2834 127),Z7045,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3697⟩,⟨⟨(R u15 Z759 15),Z5006,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2116,(R Z6396 u88 88),Z2116,Z2116⟩,⟨(R u63 Z3023 63),(R Z7178 u98 98),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z4004⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4284 u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1168,(R Z5241 u84 84),Z1168,Z1168⟩,⟨(R u48 (R u38 Z2363 38) 48),(R (R Z6793 u68 68) u88 88),(R u48 (R u38 Z2363 38) 48),(R u48 (R u38 Z2363 38) 48)⟩,⟨(R u127 Z3261 127),(R (R Z7491 u88 88) u98 98),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4704,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1387,(R Z5415 u86 86),Z1387,Z1387⟩,⟨(R u113 Z2635 113),Z6944,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3528,(R (R Z7685 u28 28) u116 116),Z3528,Z3528⟩⟩,⟨⟨Z594,Z4886,Z594,Z594⟩,⟨(R u38 Z1874 38),Z6112,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2881,Z7081,Z2881,Z2881⟩,Z3763⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5055,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2155,(R (R Z6536 u98 98) u99 99),Z2155,Z2155⟩,⟨(R (R Z3094 u28 28) u44 44),(R Z7213 u88 88),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩,(R Z4058 u86 86)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4324,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1191,(R Z5296 u84 84),Z1191,Z1191⟩,⟨(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),(R (R Z6828 u28 28) u68 68),(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48)⟩,⟨(R u127 Z3294 127),(R (R Z7527 u88 88) u98 98),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4749,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1468 u30 30),Z5729,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2732 113),(R (R Z6972 u28 28) u98 98),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3578,(R (R Z7773 u99 99) u116 116),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z657 79),(R Z4920 u78 78),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u38 Z1934 38),(R Z6196 u98 98),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2947 113),Z7105,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3847⟩,⟨⟨Z940,(R (R Z5081 u78 78) u86 86),Z940,Z940⟩,⟨(R (R Z2212 u44 44) u47 47),Z6628,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u127 Z3151 127),(R Z7255 u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R (R Z4122 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4470,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1236 26),(R Z5326 u86 86),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u113 Z2531 113),Z6884,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3359,(R Z7563 u88 88),Z3359,Z3359⟩⟩,⟨⟨Z472,(R Z4773 u84 84),Z472,Z472⟩,⟨(R u94 (R (R (R Z1552 u78 78) u86 86) u90 90) 94),Z5886,(R u94 (R (R (R Z1552 u78 78) u86 86) u90 90) 94),(R u94 (R (R (R Z1552 u78 78) u86 86) u90 90) 94)⟩,⟨Z2771,Z7014,Z2771,Z2771⟩,Z3632⟩,⟨⟨(R u15 Z732 15),(R Z4946 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 (R u100 Z2063 100) 104),Z6292,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨Z2986,(R Z7144 u99 99),Z2986,Z2986⟩,Z3881⟩,⟨⟨Z986,(R Z5141 u78 78),Z986,Z986⟩,⟨Z2300,(R Z6727 u68 68),Z2300,Z2300⟩,⟨Z3209,(R (R Z7310 u88 88) u98 98),Z3209,Z3209⟩,(R Z4170 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4232 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1095,(R (R Z5206 u84 84) u86 86),Z1095,Z1095⟩,⟨(R u48 Z2351 48),(R Z6760 u68 68),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u63 Z3241 63),(R (R Z7401 u88 88) u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z305 15),Z4552,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1363 u28 28),(R Z5394 u86 86),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u49 Z2551 49),Z6916,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3465,(R (R Z7644 u28 28) u98 98),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z555 79),Z4801,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6048 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2846 127),Z7051,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3719⟩,⟨⟨(R u15 Z763 15),Z5029,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2133,Z6436,Z2133,Z2133⟩,⟨(R u127 Z3045 127),(R Z7190 u28 28),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4024⟩⟩,⟨⟨⟨Z88,(R Z4294 u86 86),Z88,Z88⟩,⟨(R Z1177 u88 88),(R Z5256 u84 84),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2367,(R (R Z6802 u68 68) u88 88),Z2367,Z2367⟩,⟨(R u63 Z3265 63),(R Z7499 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z365,Z4725,Z365,Z365⟩,⟨Z1392,Z5457,Z1392,Z1392⟩,⟨Z2665,(R (R Z6949 u88 88) u98 98),Z2665,Z2665⟩,⟨Z3538,(R Z7744 u98 98),Z3538,Z3538⟩⟩,⟨⟨(R u108 Z604 108),Z4895,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1891,(R Z6132 u98 98),Z1891,Z1891⟩,⟨(R Z2885 u40 40),(R (R Z7086 u88 88) u99 99),(R Z2885 u40 40),(R Z2885 u40 40)⟩,Z3771⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5062 u78 78) u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u108 Z2165 108),(R (R Z6560 u98 98) u116 116),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u108 Z3100 108),(R Z7218 u99 99),(R u108 Z3100 108),(R u108 Z3100 108)⟩,Z4063⟩⟩,⟨⟨⟨Z194,Z4348,Z194,Z194⟩,⟨Z1195,(R Z5306 u84 84),Z1195,Z1195⟩,⟨(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R (R Z6846 u68 68) u98 98),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48)⟩,⟨(R Z3316 u112 112),(R (R Z7533 u88 88) u99 99),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4753 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 Z1479 94),Z5736,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2743 113),(R (R Z6979 u28 28) u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3593,(R Z7805 u116 116),Z3593,Z3593⟩⟩,⟨⟨Z680,(R Z4926 u84 84),Z680,Z680⟩,⟨(R u38 Z1944 38),Z6220,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u113 Z2956 113),(R Z7110 u28 28),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3861⟩,⟨⟨(R Z965 u84 84),(R (R Z5086 u78 78) u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2241 u99 99),(R Z6692 u116 116),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u127 Z3162 127),Z7268,(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R (R Z4128 u78 78) u86 86)⟩⟩,⟨⟨⟨Z250,Z4488,Z250,Z250⟩,⟨Z1274,(R Z5346 u86 86),Z1274,Z1274⟩,⟨(R u113 Z2535 113),Z6888,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3397,(R (R Z7575 u28 28) u116 116),Z3397,Z3397⟩⟩,⟨⟨(R u26 Z478 26),(R Z4779 u84 84),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5968 u68 68),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2800 u102 102),(R Z7031 u116 116),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3641⟩,⟨⟨(R u79 Z743 79),(R Z4951 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2083,Z6320,Z2083,Z2083⟩,⟨Z3002,Z7151,Z3002,Z3002⟩,(R Z3911 u86 86)⟩,⟨⟨Z1046,(R Z5173 u78 78),Z1046,Z1046⟩,⟨(R Z2317 u47 47),(R Z6731 u68 68),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u94 Z3213 94),(R Z7318 u88 88),(R u94 Z3213 94),(R u94 Z3213 94)⟩,(R Z4186 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4192 u84 84) u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1072 u86 86),(R Z5190 u78 78),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2329,(R (R Z6738 u68 68) u98 98),Z2329,Z2329⟩,⟨(R u94 Z3219 94),(R (R Z7340 u28 28) u116 116),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u38 Z263 38),Z4508,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1287,(R Z5356 u86 86),Z1287,Z1287⟩,⟨(R u113 Z2540 113),Z6900,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3434,(R Z7595 u98 98),Z3434,Z3434⟩⟩,⟨⟨(R Z509 u90 90),(R Z4786 u86 86),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1606,(R (R Z5996 u68 68) u99 99),Z1606,Z1606⟩,⟨(R (R Z2805 u86 86) u102 102),Z7036,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3671⟩,⟨⟨(R u79 Z749 79),Z4980,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2095,(R (R Z6356 u28 28) u88 88),Z2095,Z2095⟩,⟨(R Z3013 u90 90),Z7169,(R Z3013 u90 90),(R Z3013 u90 90)⟩,(R Z3982 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4256 u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1130,(R Z5214 u84 84),Z1130,Z1130⟩,⟨(R u38 Z2356 38),(R Z6766 u68 68),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3251 127),Z7421,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4664,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1371,(R Z5401 u86 86),Z1371,Z1371⟩,⟨(R u49 Z2595 49),Z6931,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3496,(R (R Z7651 u28 28) u98 98),Z3496,Z3496⟩⟩,⟨⟨Z576,Z4812,Z576,Z576⟩,⟨(R Z1736 u36 36),Z6072,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2855,Z7062,Z2855,Z2855⟩,Z3739⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z5039,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z2142,(R (R Z6460 u28 28) u99 99),Z2142,Z2142⟩,⟨(R u127 Z3062 127),(R Z7202 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4044⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4306 u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1184,(R Z5265 u84 84),Z1184,Z1184⟩,⟨(R (R Z2397 u78 78) u112 112),(R (R Z6815 u68 68) u116 116),(R (R Z2397 u78 78) u112 112),(R (R Z2397 u78 78) u112 112)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R Z7508 u28 28) u88 88),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R Z378 u40 40),(R Z4735 u86 86),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5506,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R Z2673 u36 36),(R (R Z6956 u88 88) u116 116),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3563,(R (R Z7763 u98 98) u116 116),Z3563,Z3563⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4905 u78 78) u86 86),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1922 u102 102),(R Z6160 u116 116),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2920 49),(R Z7093 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3800⟩,⟨⟨Z887,(R (R Z5070 u78 78) u84 84),Z887,Z887⟩,⟨(R u108 Z2174 108),(R Z6588 u99 99),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u108 Z3113 108),(R (R Z7235 u28 28) u116 116),(R u108 Z3113 108),(R u108 Z3113 108)⟩,Z4098⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4368,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1200,(R Z5315 u86 86),Z1200,Z1200⟩,⟨(R u49 Z2524 49),(R Z6873 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3324,(R (R Z7543 u88 88) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z449 65),(R Z4765 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1490,Z5751,Z1490,Z1490⟩,⟨Z2757,(R (R Z6998 u98 98) u116 116),Z2757,Z2757⟩,⟨Z3614,(R Z7816 u116 116),Z3614,Z3614⟩⟩,⟨⟨(R Z695 u30 30),(R Z4936 u84 84),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1977,Z6244,Z1977,Z1977⟩,⟨(R u26 Z2972 26),(R Z7117 u28 28),(R u26 Z2972 26),(R u26 Z2972 26)⟩,Z3873⟩,⟨⟨Z973,(R Z5096 u78 78),Z973,Z973⟩,⟨(R u108 (R u100 Z2277 100) 108),Z6712,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨Z3177,(R Z7287 u116 116),Z3177,Z3177⟩,(R Z4144 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4196 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1080,(R (R Z5196 u84 84) u86 86),Z1080,Z1080⟩,⟨Z2343,(R Z6747 u68 68),Z2343,Z2343⟩,⟨(R u94 Z3223 94),(R Z7361 u98 98),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4528,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u26 Z1308 26),(R Z5366 u86 86),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u49 Z2544 49),Z6904,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3452,Z7611,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z513 15),(R Z4792 u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1631 u28 28),(R (R Z6020 u68 68) u116 116),(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R u63 Z2814 63),Z7040,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3682⟩,⟨⟨(R u79 Z755 79),Z5000,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2108,(R Z6380 u88 88),Z2108,Z2108⟩,⟨(R Z3017 u90 90),(R Z7174 u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩,(R Z3988 u86 86)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4270 u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1154,(R Z5221 u84 84),Z1154,Z1154⟩,⟨(R u48 Z2360 48),(R Z6777 u68 68),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u127 Z3257 127),(R Z7486 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4684,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1381,(R Z5409 u86 86),Z1381,Z1381⟩,⟨(R u49 Z2608 49),(R Z6936 u98 98),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3506,(R Z7677 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4856,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R Z1789 u36 36),Z6096,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2872,(R Z7068 u88 88),Z2872,Z2872⟩,Z3760⟩,⟨⟨(R (R Z810 u78 78) u112 112),Z5049,(R (R Z810 u78 78) u112 112),(R (R Z810 u78 78) u112 112)⟩,⟨Z2146,(R (R Z6484 u28 28) u116 116),Z2146,Z2146⟩,⟨Z3082,(R Z7207 u88 88),Z3082,Z3082⟩,(R Z4051 u78 78)⟩⟩,⟨⟨⟨Z152,Z4318,Z152,Z152⟩,⟨Z1188,(R Z5291 u84 84),Z1188,Z1188⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6821 u28 28) u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R (R Z7522 u88 88) u98 98) u99 99),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z4744,(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R Z1445 u84 84),Z5690,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u49 Z2719 49),(R Z6968 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3574,(R (R Z7767 u98 98) u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u15 Z633 15),(R Z4916 u78 78),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u38 Z1931 38),(R Z6180 u88 88),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2940 113),(R Z7098 u99 99),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3830⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R Z5075 u78 78) u86 86),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R Z2187 u98 98),(R Z6618 u116 116),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u63 Z3127 63),(R Z7251 u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4116⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4458,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1206,(R Z5321 u86 86),Z1206,Z1206⟩,⟨(R u113 Z2528 113),(R (R Z6881 u68 68) u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3351,(R Z7556 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u26 Z462 26),(R Z4769 u84 84),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),Z5850,(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R u38 Z2767 38),(R Z7007 u99 99),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3618,(R Z7850 u116 116),Z3618,Z3618⟩⟩,⟨⟨(R u15 Z727 15),(R Z4941 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 Z2007 104),Z6272,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u26 Z2981 26),(R (R Z7134 u98 98) u116 116),(R u26 Z2981 26),(R u26 Z2981 26)⟩,Z3878⟩,⟨⟨Z980,(R Z5120 u78 78),Z980,Z980⟩,⟨(R u108 (R u100 Z2288 100) 108),(R (R Z6717 u68 68) u88 88),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R Z3201 u30 30),(R Z7291 u116 116),(R Z3201 u30 30),(R Z3201 u30 30)⟩,(R Z4160 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4211 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1088,(R (R Z5202 u84 84) u86 86),Z1088,Z1088⟩,⟨Z2348,(R Z6751 u68 68),Z2348,Z2348⟩,⟨(R u63 Z3234 63),Z7397,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R (R Z299 u78 78) u86 86) u102 102),Z4544,(R (R (R Z299 u78 78) u86 86) u102 102),(R (R (R Z299 u78 78) u86 86) u102 102)⟩,⟨(R (R (R u26 Z1314 26) u28 28) u30 30),(R Z5371 u86 86),(R (R (R u26 Z1314 26) u28 28) u30 30),(R (R (R u26 Z1314 26) u28 28) u30 30)⟩,⟨(R u49 Z2548 49),Z6913,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3458,(R Z7631 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z531 15),(R Z4797 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1659,Z6036,Z1659,Z1659⟩,⟨(R u127 Z2837 127),Z7047,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3708⟩,⟨⟨(R u15 Z760 15),Z5007,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2121,(R Z6404 u28 28),Z2121,Z2121⟩,⟨(R u63 Z3024 63),(R Z7185 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4286 u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1171,(R Z5244 u84 84),Z1171,Z1171⟩,⟨(R u48 Z2364 48),(R (R (R Z6794 u28 28) u68 68) u88 88),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3262 127),(R (R Z7492 u88 88) u99 99),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z353,Z4706,Z353,Z353⟩,⟨Z1388,(R Z5416 u86 86),Z1388,Z1388⟩,⟨Z2652,Z6945,Z2652,Z2652⟩,⟨Z3531,(R (R Z7686 u28 28) u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u108 Z595 108),Z4887,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u38 Z1875 38),(R Z6116 u88 88),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R Z2882 u40 40),(R Z7082 u88 88),(R Z2882 u40 40),(R Z2882 u40 40)⟩,Z3764⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5056,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2156,(R Z6540 u98 98),Z2156,Z2156⟩,⟨(R (R Z3095 u28 28) u44 44),(R Z7214 u88 88),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩,(R Z4060 u86 86)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4326,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1192,(R Z5297 u84 84),Z1192,Z1192⟩,⟨(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R (R Z6842 u68 68) u98 98),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48)⟩,⟨(R u127 Z3295 127),(R (R (R Z7528 u88 88) u98 98) u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4750,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1470 u30 30),Z5732,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2733 113),(R (R Z6973 u28 28) u99 99),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3579,(R Z7783 u99 99),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4921 u84 84) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u38 Z1941 38),(R Z6200 u99 99),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u113 Z2952 113),Z7106,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3858⟩,⟨⟨Z941,(R (R Z5082 u78 78) u86 86),Z941,Z941⟩,⟨(R (R Z2214 u44 44) u47 47),Z6660,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u127 Z3152 127),(R Z7256 u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R (R Z4123 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4472,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u26 Z1245 26),(R Z5340 u86 86),(R u26 Z1245 26),(R u26 Z1245 26)⟩,⟨(R u113 Z2532 113),Z6885,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3392,(R (R Z7564 u88 88) u116 116),Z3392,Z3392⟩⟩,⟨⟨(R u26 Z473 26),(R Z4776 u84 84),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5918 u99 99),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u38 Z2773 38),Z7015,(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3633⟩,⟨⟨(R u15 Z735 15),(R Z4947 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 Z2066 104),(R Z6296 u88 88),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2992,Z7148,Z2992,Z2992⟩,Z3882⟩,⟨⟨Z989,(R Z5143 u78 78),Z989,Z989⟩,⟨Z2302,(R (R Z6728 u68 68) u116 116),Z2302,Z2302⟩,⟨(R u94 Z3210 94),(R (R Z7311 u88 88) u99 99),(R u94 Z3210 94),(R u94 Z3210 94)⟩,(R Z4172 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4244 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1098 u30 30),(R (R Z5207 u84 84) u86 86),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u48 Z2352 48),(R (R Z6761 u68 68) u116 116),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7407 u88 88),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4628,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1364 u28 28),(R Z5395 u86 86),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u113 Z2572 113),(R Z6918 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3467,(R (R Z7646 u28 28) u98 98),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z557 79),Z4802,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6052,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2847 127),Z7052,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3722⟩,⟨⟨(R u15 Z764 15),Z5034,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2134,(R Z6440 u116 116),Z2134,Z2134⟩,⟨(R u127 Z3049 127),(R Z7192 u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4028⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4296 u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1179 u88 88),(R Z5260 u84 84),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u38 Z2368 38),(R (R (R Z6803 u68 68) u88 88) u116 116),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3266 63),(R Z7500 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z370,Z4728,Z370,Z370⟩,⟨Z1393,Z5461,Z1393,Z1393⟩,⟨(R Z2668 u36 36),(R (R Z6950 u88 88) u99 99),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3540,(R (R Z7745 u98 98) u116 116),Z3540,Z3540⟩⟩,⟨⟨(R u108 Z607 108),Z4901,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1911,(R Z6136 u99 99),Z1911,Z1911⟩,⟨(R u104 Z2888 104),(R Z7087 u88 88),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3773⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5065 u78 78) u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u108 Z2166 108),(R Z6564 u98 98),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3101,(R Z7224 u116 116),Z3101,Z3101⟩,Z4064⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4360,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1196,(R Z5310 u84 84),Z1196,Z1196⟩,⟨(R u49 Z2509 49),(R (R Z6847 u68 68) u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3317,(R (R Z7535 u88 88) u99 99),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z440 65),(R Z4755 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 Z1480 94),Z5737,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2744 113),(R Z6980 u28 28),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3594,(R Z7812 u116 116),Z3594,Z3594⟩⟩,⟨⟨Z689,(R Z4930 u84 84),Z689,Z689⟩,⟨(R (R u38 Z1946 38) u40 40),(R Z6224 u116 116),(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨(R u113 Z2958 113),(R Z7112 u28 28),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3863⟩,⟨⟨(R Z966 u84 84),(R (R Z5087 u78 78) u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u108 (R u100 Z2270 100) 108),Z6696,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u127 Z3164 127),(R Z7269 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4130 u78 78)⟩⟩,⟨⟨⟨(R u38 Z251 38),Z4492,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R Z1282 u90 90),(R Z5349 u86 86),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u113 Z2536 113),(R Z6889 u28 28),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3399,(R Z7576 u28 28),Z3399,Z3399⟩⟩,⟨⟨Z481,(R Z4781 u84 84),Z481,Z481⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5976 u68 68) u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2801 u86 86),Z7032,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3642⟩,⟨⟨(R u79 Z744 79),Z4958,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2084,Z6336,Z2084,Z2084⟩,⟨Z3003,Z7159,Z3003,Z3003⟩,Z3976⟩,⟨⟨Z1048,(R Z5175 u78 78),Z1048,Z1048⟩,⟨(R Z2318 u47 47),(R Z6732 u68 68),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3214,(R Z7319 u88 88),Z3214,Z3214⟩,(R Z4188 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27878 ok27878)
