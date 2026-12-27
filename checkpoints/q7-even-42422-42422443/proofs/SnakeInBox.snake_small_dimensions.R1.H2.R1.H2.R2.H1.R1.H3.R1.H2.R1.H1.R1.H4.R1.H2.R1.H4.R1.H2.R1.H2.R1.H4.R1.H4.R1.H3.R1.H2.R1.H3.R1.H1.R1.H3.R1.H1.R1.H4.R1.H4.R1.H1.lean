import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1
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
private def s33615 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 89619861536784) (lf 8117450199120411656248) (lf 57349)) (node (lf 1826977) (lf 927827290380009496) (lf 1826977) (lf 1826977)) (node (lf 120410416455883) (lf 112163071852608) (lf 120410416455883) (lf 120410416455883)) (node (lf 7986798647) (lf 115457848393736) (lf 7986798647) (lf 7986798647))) (node (node (lf 22541666230281) (lf 89620667564060) (lf 8707809066472044118084) (lf 22541666230281)) (node (lf 1333096278779002888) (lf 1135020364117164056) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 6241804309) (lf 1004421473286946824) (lf 6241804309) (lf 6241804309)) (node (lf 1007711) (lf 7969732111551181389844) (lf 1007711) (lf 1007711))) (node (node (lf 44531361898505) (lf 107214598438966) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339638579237) (lf 819754091852234792) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510321693) (lf 1099000915631702052) (lf 6510321693) (lf 6510321693)) (node (lf 3490077) (lf 8117315080136474017828) (lf 3490077) (lf 3490077))) (node (node (lf 48929945329673) (lf 79172353589264) (lf 48929945329673) (lf 48929945329673)) (node (lf 1531963) (lf 7896026217641687826484) (lf 1531963) (lf 1531963)) (node (lf 16846266603) (lf 990900776048754758) (lf 16846266603) (lf 16846266603)) (node (lf 3342667) (lf 120957419880486) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597575) (lf 981874338628845584) (lf 8707809059874974351416) (lf 1597575)) (node (lf 2214797329) (lf 138546786926616) (lf 2214797329) (lf 2214797329)) (node (lf 130305886871749) (lf 1135012667536048192) (lf 130305886871749) (lf 130305886871749)) (node (lf 16443449529) (lf 7969939270536971042824) (lf 16443449529) (lf 16443449529))) (node (node (lf 10403029131) (lf 113260637044776) (lf 8117540281008563880010) (lf 10403029131)) (node (lf 15906201741) (lf 981870486713860124) (lf 15906201741) (lf 15906201741)) (node (lf 48934106587207) (lf 945832893937762316) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445859000902036996286) (lf 9002812830075578630164) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 3422724115) (lf 927848738507571264) (lf 3422724115) (lf 3422724115)) (node (lf 134702322573461) (lf 1135007169977434152) (lf 134702322573461) (lf 134702322573461)) (node (lf 9298167940976811278492) (lf 12348547128) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 3375401) (lf 7748461263454904713252) (lf 3375401) (lf 3375401))) (node (node (lf 6107127819) (lf 1008885487810969616) (lf 6107127819) (lf 6107127819)) (node (lf 516143) (lf 963882482523619380) (lf 516143) (lf 516143)) (node (lf 15906726093) (lf 1062972121699680338) (lf 15906726093) (lf 15906726093)) (node (lf 3539291) (lf 9003074048749571244070) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4630814725) (lf 107215269134360) (lf 111063962566726) (lf 4630814725)) (node (lf 352291) (lf 98963563118616) (lf 352291) (lf 352291)) (node (lf 100949364644900102929432590) (lf 9298140911126400680014) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846315739) (lf 9002758782482003574796) (lf 16846315739) (lf 16846315739))) (node (node (lf 112709673787531) (lf 864786796906020910) (lf 112709673787531) (lf 112709673787531)) (node (lf 11745419407) (lf 9297969746852769595420) (lf 11745419407) (lf 11745419407)) (node (lf 53332287348761) (lf 882786897200971796) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195139) (lf 134150351650836) (lf 3195139) (lf 3195139))) (node (node (lf 15944596496403) (lf 138552156643452) (lf 15944596496403) (lf 15944596496403)) (node (lf 93694038668630720082395158) (lf 123158993305640) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 106389051217826615441096736) (lf 1099000916973879352) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3424565) (lf 8117450188125295378468) (lf 3424565) (lf 3424565))) (node (node (lf 10477894764999764770828) (lf 7084369458605781860368) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 680003) (lf 1135006070466281524) (lf 680003) (lf 680003)) (node (lf 13577380161132323242064) (lf 7969660047360073564168) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3309933) (lf 972870983906623530) (lf 3309933) (lf 3309933)))) (node (node (node (lf 4765048839) (lf 878297595318222876) (lf 134154512400466) (lf 4765048839)) (node (lf 25841275035655) (lf 927847081589604376) (lf 25841275035655) (lf 25841275035655)) (node (lf 102158438020456222074355730) (lf 860277697908342792) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 139105067180253) (lf 8707745985290935238668) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 5301739535) (lf 1008905279020367907) (lf 5301739535) (lf 5301739535)) (node (lf 102816619602099) (lf 1008918477186793500) (lf 102816619602099) (lf 102816619602099)) (node (lf 138003407855819) (lf 1098983322371915796) (lf 138003407855819) (lf 138003407855819)) (node (lf 3375377) (lf 7969939277134040809492) (lf 3375377) (lf 3375377))) (node (node (lf 1237015) (lf 123156241973344) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 6715425586424339398702) (lf 1515577) (lf 1515577)) (node (lf 1990851) (lf 16376389748) (lf 1990851) (lf 1990851)) (node (lf 3547567) (lf 9003001990056021557284) (lf 3547567) (lf 3547567))) (node (node (lf 990879889489084556) (lf 1008918476381487120) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 963883583311200390) (lf 8265105215404137693238) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16309182643) (lf 7969741112153366380552) (lf 16309182643) (lf 16309182643)) (node (lf 3391869) (lf 9002956961756329164850) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 155655) (lf 89619861667856) (lf 7969885253729721565240) (lf 155655)) (node (lf 1826971) (lf 1134992876326060056) (lf 1826971) (lf 1826971)) (node (lf 120410282221707) (lf 8265069192104676802624) (lf 120410282221707) (lf 120410282221707)) (node (lf 2023607) (lf 134149546344456) (lf 2023607) (lf 2023607))) (node (node (lf 9740061028098951421958) (lf 95668450738216) (lf 9002983993249698086980) (lf 9740061028098951421958)) (node (lf 10994736874783047434250) (lf 1135024762163740696) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6241853509) (lf 1062972116733624328) (lf 6241853509) (lf 6241853509)) (node (lf 2105591) (lf 7231871355800711905300) (lf 2105591) (lf 2105591))) (node (node (lf 10035389073414974177288) (lf 878307492936286266) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 64324987412517) (lf 927840484519739432) (lf 64324987412517) (lf 64324987412517)) (node (lf 139103322218715) (lf 1004421475300212774) (lf 139103322218715) (lf 139103322218715)) (node (lf 3440927) (lf 7969759141945038684196) (lf 3440927) (lf 3440927))) (node (node (lf 84628054144109948558278664) (lf 6715317483540607893520) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 11585104751532957909018) (lf 9297978767246163886132) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16040943787) (lf 972888576562495562) (lf 16040943787) (lf 16040943787)) (node (lf 3539279) (lf 7748515307749944885286) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1335443) (lf 89619862257680) (lf 9002983986652628320312) (lf 1335443)) (node (lf 6509830161) (lf 112161863352344) (lf 6509830161) (lf 6509830161)) (node (lf 130306960629957) (lf 1135020369486250062) (lf 130306960629957) (lf 130306960629957)) (node (lf 1153056760913395896) (lf 9002983960264349253640) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 11476885643) (lf 123156241842216) (lf 1098993765584617552) (lf 11476885643)) (node (lf 15906152589) (lf 6641611578635998052380) (lf 15906152589) (lf 15906152589)) (node (lf 103367511432038939215052822) (lf 990868890211549196) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8658067521) (lf 7748461254658811691028) (lf 8658067521) (lf 8658067521))) (node (node (lf 5570453523) (lf 1008911880586788928) (lf 5570453523) (lf 5570453523)) (node (lf 134702322458773) (lf 1008908577555300392) (lf 134702322458773) (lf 134702322458773)) (node (lf 794719) (lf 1004410481391730744) (lf 794719) (lf 794719)) (node (lf 3162411) (lf 107763145932836) (lf 3162411) (lf 3162411))) (node (node (lf 12550643867) (lf 7084333429808762830864) (lf 12550643867) (lf 12550643867)) (node (lf 1564847) (lf 1135019268364009524) (lf 1564847) (lf 1564847)) (node (lf 7584211047) (lf 1062972122102333528) (lf 7584211047) (lf 7584211047)) (node (lf 3440993) (lf 7231952432688632627242) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221568645) (lf 117660831105048) (lf 134153707094086) (lf 13221568645)) (node (lf 1400995) (lf 112162400288792) (lf 1400995) (lf 1400995)) (node (lf 1071978770998051014) (lf 8265123247394833252438) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846119099) (lf 828739302619283468) (lf 16846119099) (lf 16846119099))) (node (node (lf 9731940485) (lf 981880387217866798) (lf 9731940485) (lf 9731940485)) (node (lf 1581231) (lf 819740901605031964) (lf 1581231) (lf 1581231)) (node (lf 1777879) (lf 909808494965243924) (lf 1777879) (lf 1777879)) (node (lf 3285391) (lf 8117450179329202356244) (lf 3285391) (lf 3285391))) (node (node (lf 1946361877) (lf 1008919579315667022) (lf 1946361877) (lf 1946361877)) (node (lf 101717107957911) (lf 1008919572671741992) (lf 101717107957911) (lf 101717107957911)) (node (lf 1153045214564942040) (lf 14966898758) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3359035) (lf 7969885242734605287460) (lf 3359035) (lf 3359035))) (node (node (lf 10478164980977407000588) (lf 918836588229115920) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1728707) (lf 837769593765707830) (lf 1728707) (lf 1728707)) (node (lf 7852679251) (lf 6567779555349635563528) (lf 7852679251) (lf 7852679251)) (node (lf 3408241) (lf 7231952437086679138354) (lf 3408241) (lf 3408241)))) (node (node (node (lf 13355786375) (lf 819744752848519196) (lf 129757136912476) (lf 13355786375)) (node (lf 88859811120682653817520134) (lf 105560632983576) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 133605361344659) (lf 1004403881100640264) (lf 133605361344659) (lf 133605361344659)) (node (lf 9445872513900345131228) (lf 1098955282677628940) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 9731956875) (lf 107214464221236) (lf 9731956875) (lf 9731956875)) (node (lf 133603213615283) (lf 8265069172313467502620) (lf 133603213615283) (lf 133603213615283)) (node (lf 8191345281055680184474) (lf 860288694903832612) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3490065) (lf 8117540251321749930004) (lf 3490065) (lf 3490065))) (node (node (lf 5838675991) (lf 138551552344176) (lf 5838675991) (lf 5838675991)) (node (lf 35737953558569) (lf 9297969756748374245422) (lf 35737953558569) (lf 35737953558569)) (node (lf 7315693637) (lf 945863686705791044) (lf 7315693637) (lf 7315693637)) (node (lf 3293509) (lf 97867675353126) (lf 3293509) (lf 3293509))) (node (node (lf 270359) (lf 9298086833846011674640) (lf 270359) (lf 270359)) (node (lf 14564253833) (lf 9298167919530025418806) (lf 14564253833) (lf 14564253833)) (node (lf 8389566565) (lf 9002812823478508863496) (lf 8389566565) (lf 8389566565)) (node (lf 3359103) (lf 111063023042616) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1106053) (lf 878300893047848976) (lf 8117477220718175928376) (lf 1106053)) (node (lf 1564815) (lf 102258474024984) (lf 1564815) (lf 1564815)) (node (lf 129206509461643) (lf 8265105220901695832128) (lf 129206509461643) (lf 129206509461643)) (node (lf 2023669) (lf 8117450172732132589576) (lf 2023669) (lf 2023669))) (node (node (lf 79174032212100) (lf 102265520603176) (lf 1062958370958999622) (lf 79174032212100)) (node (lf 15772016811) (lf 1135030259721961496) (lf 15772016811) (lf 15772016811)) (node (lf 5973254165) (lf 1004392886252634124) (lf 5973254165) (lf 5973254165)) (node (lf 2056439) (lf 9002758786880050085908) (lf 2056439) (lf 2056439))) (node (node (lf 9731956877) (lf 1008908582051905594) (lf 9731956877) (lf 9731956877)) (node (lf 64325255864341) (lf 98963563118632) (lf 64325255864341) (lf 64325255864341)) (node (lf 139103053766813) (lf 1004418177033715754) (lf 139103053766813) (lf 139103053766813)) (node (lf 3195173) (lf 7231925407792333471780) (lf 3195173) (lf 3195173))) (node (node (lf 1269787) (lf 8264843985735028801552) (lf 1269787) (lf 1269787)) (node (lf 855786745484361882) (lf 918839889179967540) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9224444023324234301610) (lf 122609640030288) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359063) (lf 9002893904764476096550) (lf 3359063) (lf 3359063)))) (node (node (node (lf 872488965) (lf 107212852920344) (lf 108864805060676) (lf 872488965)) (node (lf 15100813469) (lf 95665028186136) (lf 15100813469) (lf 15100813469)) (node (lf 990904631520952460) (lf 1135024767532761174) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8389615707) (lf 8707529812508821061644) (lf 8389615707) (lf 8389615707))) (node (node (lf 1155085) (lf 7516741672) (lf 1098999263142838352) (lf 1155085)) (node (lf 61026049810471) (lf 6715425576528734748700) (lf 61026049810471) (lf 61026049810471)) (node (lf 9076798002144061571270) (lf 1004392886789505044) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105597) (lf 107762072190996) (lf 2105597) (lf 2105597))) (node (node (lf 14161191059) (lf 1135012670153392192) (lf 14161191059) (lf 14161191059)) (node (lf 9002839869819446395028) (lf 963875879145439272) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1843423) (lf 1004413779926663224) (lf 1843423) (lf 1843423)) (node (lf 3326251) (lf 115459727441956) (lf 3326251) (lf 3326251))) (node (node (lf 12550627467) (lf 7084360451406527102992) (lf 12550627467) (lf 12550627467)) (node (lf 11806492703664705568800) (lf 9298086853637220974644) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7449731119) (lf 630578719991365640) (lf 7449731119) (lf 7449731119)) (node (lf 3539297) (lf 107763548586026) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11074183301) (lf 7516479512) (lf 134153975529546) (lf 11074183301)) (node (lf 10773132748219717271556) (lf 100063074762776) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 8781650092016033906830) (lf 1008926170815397978) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727329366109) (lf 107761535320076) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537246853) (lf 107214061568046) (lf 10537246853) (lf 10537246853)) (node (lf 12886327440) (lf 7896071240443822080028) (lf 12886327440) (lf 12886327440)) (node (lf 104576584825608357357961290) (lf 945837291984273428) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3227913) (lf 8707754996888236507156) (lf 3227913) (lf 3227913))) (node (node (lf 99516339626131) (lf 1008923977362178134) (lf 99516339626131) (lf 99516339626131)) (node (lf 100617327796375) (lf 1008923970718318632) (lf 100617327796375) (lf 100617327796375)) (node (lf 1153045214564909216) (lf 14966997074) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3522875) (lf 972867685371740196) (lf 3522875) (lf 3522875))) (node (node (lf 121506572230797) (lf 7896071233846752313360) (lf 121506572230797) (lf 121506572230797)) (node (lf 112163408068740) (lf 864791191529979958) (lf 112163408068740) (lf 112163408068740)) (node (lf 16577896691) (lf 738665111048454152) (lf 16577896691) (lf 16577896691)) (node (lf 3506545) (lf 11946033202) (lf 3506545) (lf 3506545)))) (node (node (node (lf 13355901063) (lf 878307490923020316) (lf 7969903274725300846660) (lf 13355901063)) (node (lf 95668720124038) (lf 119860458373144) (lf 95668720124038) (lf 95668720124038)) (node (lf 1089990970752647314) (lf 891817738707189768) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1139548161054703836) (lf 9002983962463372509196) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 11745222795) (lf 864791194952532022) (lf 11745222795) (lf 11745222795)) (node (lf 133602945163411) (lf 8265123215508996046876) (lf 133602945163411) (lf 133602945163411)) (node (lf 1810525) (lf 1004410480049553444) (lf 1810525) (lf 1810525)) (node (lf 3424537) (lf 9003001981259928535060) (lf 3424537) (lf 3424537))) (node (node (lf 12282159239) (lf 810727101253746704) (lf 12282159239) (lf 12282159239)) (node (lf 35737953542169) (lf 1008918478394753070) (lf 35737953542169) (lf 35737953542169)) (node (lf 6778560549) (lf 1004421477313478724) (lf 6778560549) (lf 6778560549)) (node (lf 3227975) (lf 7969822193439333613606) (lf 3227975) (lf 3227975))) (node (node (lf 221199) (lf 9298167898639304491024) (lf 221199) (lf 221199)) (node (lf 1613961) (lf 8265006138411358617658) (lf 1613961) (lf 1613961)) (node (lf 16980549875) (lf 7748461248061741924360) (lf 16980549875) (lf 16980549875)) (node (lf 3539327) (lf 120958627840056) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1597573) (lf 864780748316999696) (lf 1062950674377605176) (lf 1597573)) (node (lf 2214830105) (lf 117653515862040) (lf 2214830105) (lf 2214830105)) (node (lf 8634004080183119200394) (lf 981890279399964736) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2023609) (lf 972852292208951304) (lf 2023609) (lf 2023609))) (node (node (lf 5033271307) (lf 105557613084712) (lf 972888576092667978) (lf 5033271307)) (node (lf 8633913991695749628042) (lf 864776894657396764) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7852498965) (lf 882810539720867852) (lf 7852498965) (lf 7852498965)) (node (lf 2023647) (lf 7231925398996240449556) (lf 2023647) (lf 2023647))) (node (node (lf 10805715081) (lf 112163072270400) (lf 10805715081) (lf 10805715081)) (node (lf 101716973740197) (lf 112162400288808) (lf 101716973740197) (lf 101716973740197)) (node (lf 139103053652125) (lf 882803389875388466) (lf 139103053652125) (lf 139103053652125)) (node (lf 3326245) (lf 7231952429390097743908) (lf 3326245) (lf 3326245))) (node (node (lf 6107144219) (lf 864770297587630096) (lf 6107144219) (lf 6107144219)) (node (lf 9224227823600260169882) (lf 8265006135112823734324) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1639371844329750628) (lf 972892974609006674) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3391835) (lf 1062940778772955174) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1409392645) (lf 107214061027352) (lf 118760409858116) (lf 1409392645)) (node (lf 1008911880453062800) (lf 927840484519739416) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1062970472097415308) (lf 1135030265090900064) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16980599027) (lf 7969732107153134878732) (lf 16980599027) (lf 16980599027))) (node (node (lf 1206980094371930122) (lf 819750800632234030) (lf 9002984000946279481426) (lf 1206980094371930122)) (node (lf 11142328850567594819598) (lf 7896017197248293535772) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9076798001593970114710) (lf 828743701672427540) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105537) (lf 115458653700116) (lf 2105537) (lf 2105537))) (node (node (lf 14161240211) (lf 119860459233370) (lf 14161240211) (lf 14161240211)) (node (lf 31339772796967) (lf 1135012667535654952) (lf 31339772796967) (lf 31339772796967)) (node (lf 1843297) (lf 972882535221231672) (lf 1843297) (lf 1843297)) (node (lf 3522863) (lf 134151425392676) (lf 3522863) (lf 3522863))) (node (node (lf 1286173) (lf 8043591143241168617488) (lf 1286173) (lf 1286173)) (node (lf 1153027620231119008) (lf 981883682330198068) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 131407344681134) (lf 81372987424776) (lf 131407344681134) (lf 131407344681134)) (node (lf 3342691) (lf 118758665027626) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1105927) (lf 138549404860440) (lf 15838576720) (lf 1105927)) (node (lf 12148056197) (lf 927843783054671896) (lf 12148056197) (lf 12148056197)) (node (lf 62128917192721) (lf 120959097626716) (lf 62128917192721) (lf 62128917192721)) (node (lf 14020102025499227553884) (lf 120955675049996) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1171471) (lf 864790095440904244) (lf 1171471) (lf 1171471)) (node (lf 32439284424723) (lf 9298023790048298139676) (lf 32439284424723) (lf 32439284424723)) (node (lf 121510733439179) (lf 972858889748545556) (lf 121510733439179) (lf 121510733439179)) (node (lf 3195149) (lf 972858889278717972) (lf 3195149) (lf 3195149))) (node (node (lf 98966516703378) (lf 1008926176385433690) (lf 98966516703378) (lf 98966516703378)) (node (lf 9076653869361651925158) (lf 1135026961187029032) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 106994141370981130044981282) (lf 14967079004) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440961) (lf 8117513238520078680100) (lf 3440961) (lf 3440961))) (node (node (lf 121506572181645) (lf 9298023783451228373008) (lf 121506572181645) (lf 121506572181645)) (node (lf 12027736550504384708614) (lf 1008918478931623990) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577880275) (lf 9002749773083725561864) (lf 16577880275) (lf 16577880275)) (node (lf 3449251) (lf 134152364916786) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13745036271623) (lf 981874339434151964) (lf 1062957271447371844) (lf 13745036271623)) (node (lf 31338833174537) (lf 963883575726948376) (lf 31338833174537) (lf 31338833174537)) (node (lf 7852466259) (lf 122604673957896) (lf 7852466259) (lf 7852466259)) (node (lf 1056879) (lf 90169885884436) (lf 1056879) (lf 1056879))) (node (node (lf 13892968591) (lf 981884785264377910) (lf 13892968591) (lf 13892968591)) (node (lf 8929043885775664726162) (lf 810743593928343592) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8389369947) (lf 122606553006116) (lf 8389369947) (lf 8389369947)) (node (lf 3375389) (lf 7231871364596804927524) (lf 3375389) (lf 3375389))) (node (node (lf 13745439023113) (lf 927820693310210064) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416639157) (lf 8265123225404600696878) (lf 12416639157) (lf 12416639157)) (node (lf 7315742795) (lf 1099000917779185732) (lf 7315742795) (lf 7315742795)) (node (lf 3162443) (lf 108862791794726) (lf 3162443) (lf 3162443))) (node (node (lf 1319067) (lf 810733698323546136) (lf 1319067) (lf 1319067)) (node (lf 12175328519692063694914) (lf 1008908578629353530) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 138554908754100) (lf 107761266884616) (lf 138554908754100) (lf 138554908754100)) (node (lf 102265520676922) (lf 7453367412465659838520) (lf 102265520676922) (lf 102265520676922)))))) (node (node (node (node (node (lf 90117) (lf 107212047581200) (lf 8707746009480191049784) (lf 90117)) (node (lf 1269911) (lf 981870486713761816) (lf 1269911) (lf 1269911)) (node (lf 129206509478091) (lf 1135019269169315904) (lf 129206509478091) (lf 129206509478091)) (node (lf 7986667575) (lf 118756383326216) (lf 7986667575) (lf 7986667575))) (node (node (lf 9739988966106397196292) (lf 107212853608476) (lf 9002956971651933814852) (lf 9739988966106397196292)) (node (lf 1400875) (lf 981902372551442456) (lf 1400875) (lf 1400875)) (node (lf 7852417093) (lf 990896930509520904) (lf 7852417093) (lf 7852417093)) (node (lf 974959) (lf 8117306064141126238228) (lf 974959) (lf 974959))) (node (node (lf 18143082815497) (lf 1135007172595253302) (lf 18143082815497) (lf 18143082815497)) (node (lf 31339638579221) (lf 837768490630152232) (lf 31339638579221) (lf 31339638579221)) (node (lf 68725987057693) (lf 12819152934) (lf 68725987057693) (lf 68725987057693)) (node (lf 3522845) (lf 9002758795676143108132) (lf 3522845) (lf 3522845))) (node (node (lf 48932092846101) (lf 1134986279256260624) (lf 48932092846101) (lf 48932092846101)) (node (lf 32439015923739) (lf 8043600170231632674868) (lf 32439015923739) (lf 32439015923739)) (node (lf 15906726091) (lf 1099000917913403462) (lf 15906726091) (lf 15906726091)) (node (lf 3359055) (lf 129753513033766) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1204363) (lf 981891930814890000) (lf 9002956965054864048184) (lf 1204363)) (node (lf 4362346521) (lf 810743593928343576) (lf 4362346521) (lf 4362346521)) (node (lf 112713566560397) (lf 981897982155374670) (lf 112713566560397) (lf 112713566560397)) (node (lf 2105561) (lf 8117513223126915891208) (lf 2105561) (lf 2105561))) (node (node (lf 11476770955) (lf 117660831105064) (lf 9002983996548232970314) (lf 11476770955)) (node (lf 1351821) (lf 1008892084880736284) (lf 1351821) (lf 1351821)) (node (lf 103367511432038939215151174) (lf 1004418175020449804) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2105473) (lf 101165002326036) (lf 2105473) (lf 2105473))) (node (node (lf 5570207763) (lf 963877535526600768) (lf 5570207763) (lf 5570207763)) (node (lf 101716973625493) (lf 864793387331960872) (lf 101716973625493) (lf 101716973625493)) (node (lf 1135028616763637916) (lf 12819300408) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3424553) (lf 7969822192339821985828) (lf 3424553) (lf 3424553))) (node (node (lf 6107389979) (lf 79172353720336) (lf 6107389979) (lf 6107389979)) (node (lf 1581247) (lf 981896881033134132) (lf 1581247) (lf 1581247)) (node (lf 16980484301) (lf 1098993770618060882) (lf 16980484301) (lf 16980484301)) (node (lf 3318163) (lf 97867943788586) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9463472261) (lf 13691543576) (lf 13288210502) (lf 9463472261)) (node (lf 417827) (lf 1135006070465789976) (lf 417827) (lf 417827)) (node (lf 131405532717255) (lf 1008919573745631310) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315707) (lf 9002776796880513089548) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537246859) (lf 878307492130979886) (lf 10537246859) (lf 10537246859)) (node (lf 16040452263) (lf 7084369465202851627036) (lf 16040452263) (lf 16040452263)) (node (lf 6510288921) (lf 1004410478975811604) (lf 6510288921) (lf 6510288921)) (node (lf 3219847) (lf 882786896194338836) (lf 3219847) (lf 3219847))) (node (node (lf 1677893651) (lf 1008919572671741987) (lf 1677893651) (lf 1677893651)) (node (lf 93696104730989123407855638) (lf 13691125800) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 106390194929471084095537184) (lf 13154902084) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3359031) (lf 8707745998485074772004) (lf 3359031) (lf 3359031))) (node (node (lf 85837127537679366701088780) (lf 918834389205827600) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1614019) (lf 7084387493895012302902) (lf 1614019) (lf 1614019)) (node (lf 1657395039200723024) (lf 8117233999950018412552) (lf 1657395039200723024) (lf 1657395039200723024)) (node (lf 3342701) (lf 990885382684540970) (lf 3342701) (lf 3342701)))) (node (node (node (lf 9597689991) (lf 810733698323603484) (lf 120960775323736) (lf 9597689991)) (node (lf 56628003282983) (lf 963875879145439256) (lf 56628003282983) (lf 56628003282983)) (node (lf 133605361377491) (lf 1004392885984198664) (lf 133605361377491) (lf 133605361377491)) (node (lf 141304224719069) (lf 9002893890470824935436) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 3154239499) (lf 1008905279020490804) (lf 3154239499) (lf 3154239499)) (node (lf 100617462112403) (lf 112160655933468) (lf 100617462112403) (lf 100617462112403)) (node (lf 120410684874907) (lf 1099000914557960212) (lf 120410684874907) (lf 120410684874907)) (node (lf 3408145) (lf 8117513229723985657876) (lf 3408145) (lf 3408145))) (node (node (lf 1677910035) (lf 123158389456992) (lf 1677910035) (lf 1677910035)) (node (lf 35737953558581) (lf 918833291707449390) (lf 35737953558581) (lf 35737953558581)) (node (lf 1990819) (lf 891820484734795844) (lf 1990819) (lf 1990819)) (node (lf 3178821) (lf 9003074047650059616292) (lf 3178821) (lf 3178821))) (node (node (lf 990878240020267148) (lf 112159850627088) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14564253893) (lf 963870383332311094) (lf 14564253893) (lf 14564253893)) (node (lf 9224480056519836713138) (lf 8117315064743311228936) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3416479) (lf 9002983983354093436978) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 155659) (lf 107212047712272) (lf 8117459206319666413624) (lf 155659)) (node (lf 1237135) (lf 95660598951960) (lf 1237135) (lf 1237135)) (node (lf 129206375243915) (lf 927847083871420480) (lf 129206375243915) (lf 129206375243915)) (node (lf 16577880279) (lf 882780299124572168) (lf 16577880279) (lf 16577880279))) (node (node (lf 9740061028098951421956) (lf 107214061027368) (lf 9003002007648207601732) (lf 9740061028098951421956)) (node (lf 10994736881380117200906) (lf 1008926169741606936) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7852499033) (lf 1099000913752653832) (lf 7852499033) (lf 7852499033)) (node (lf 2105583) (lf 747678907372978196) (lf 2105583) (lf 2105583))) (node (node (lf 10035389081661512728588) (lf 112162669617210) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 64324987412501) (lf 963869282075574312) (lf 64324987412501) (lf 64324987412501)) (node (lf 123709890977949) (lf 860288695306485802) (lf 123709890977949) (lf 123709890977949)) (node (lf 3490079) (lf 9002776810074652622884) (lf 3490079) (lf 3490079))) (node (node (lf 84628054252200188107210772) (lf 7084252365015470014480) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11585104751532957843482) (lf 7084387492795500675124) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16846250187) (lf 1004421477716131914) (lf 16846250187) (lf 16846250187)) (node (lf 3178833) (lf 7969876236634862157862) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597587) (lf 107212048302096) (lf 8707854095871248138296) (lf 1597587)) (node (lf 6510092321) (lf 927837185984806936) (lf 6510092321) (lf 6510092321)) (node (lf 121509793800333) (lf 981902380201885782) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056315) (lf 9003001974662858768392) (lf 2056315) (lf 2056315))) (node (node (lf 13624369291) (lf 123158389325864) (lf 990910671452045392) (lf 13624369291)) (node (lf 129753781928076) (lf 6715398554930970476572) (lf 129753781928076) (lf 129753781928076)) (node (lf 119311441748167) (lf 1098983321835044876) (lf 119311441748167) (lf 119311441748167)) (node (lf 8657969249) (lf 7969822183543728963604) (lf 8657969249) (lf 8657969249))) (node (node (lf 10134659219) (lf 1008913531800387648) (lf 10134659219) (lf 10134659219)) (node (lf 828761849185206420) (lf 102262098051112) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 778331) (lf 891817741928415288) (lf 778331) (lf 778331)) (node (lf 3195179) (lf 108862657576996) (lf 3195179) (lf 3195179))) (node (node (lf 14698127515) (lf 918829991159250960) (lf 14698127515) (lf 14698127515)) (node (lf 1581121) (lf 8043708256622689763380) (lf 1581121) (lf 1581121)) (node (lf 7584211023) (lf 1098999268176199772) (lf 7584211023) (lf 7584211023)) (node (lf 3473761) (lf 7748461266753439596586) (lf 3473761) (lf 3473761)))) (node (node (node (lf 10000375941) (lf 119857706909720) (lf 13556645962) (lf 10000375941)) (node (lf 1466531) (lf 927841584031383576) (lf 1466531) (lf 1466531)) (node (lf 999912930287337614) (lf 9298140915524447191126) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 9298289549712696230074) (lf 7748461250260765179916) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537279629) (lf 1008901984982138926) (lf 10537279629) (lf 10537279629)) (node (lf 1433745) (lf 9297978754052024352796) (lf 1433745) (lf 1433745)) (node (lf 1843417) (lf 1004413777510744084) (lf 1843417) (lf 1843417)) (node (lf 3293443) (lf 8707745989688981749780) (lf 3293443) (lf 3293443))) (node (node (lf 3556974613) (lf 113260637323342) (lf 3556974613) (lf 3556974613)) (node (lf 135802102669491) (lf 113257214492712) (lf 135802102669491) (lf 135802102669491)) (node (lf 1013431976714764448) (lf 655423) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3391803) (lf 909817290051633188) (lf 3391803) (lf 3391803))) (node (node (lf 10478164982626875768844) (lf 8264979093723850162192) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1613893) (lf 918839889314185270) (lf 1613893) (lf 1613893)) (node (lf 7852679219) (lf 6789140484234552836104) (lf 7852679219) (lf 7852679219)) (node (lf 3441009) (lf 828760193340211250) (lf 3441009) (lf 3441009)))) (node (node (node (lf 11208351879) (lf 878301993364799516) (lf 134155183489116) (lf 11208351879)) (node (lf 100617059360903) (lf 1135012667535654936) (lf 100617059360903) (lf 100617059360903)) (node (lf 1089990970954113218) (lf 12818907144) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1153060609606975724) (lf 7969939272735994298380) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 9731956871) (lf 1135014320561684532) (lf 9731956871) (lf 9731956871)) (node (lf 133602810945683) (lf 927827292662120476) (lf 133602810945683) (lf 133602810945683)) (node (lf 9224371956933029675162) (lf 1004403882979688484) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3522833) (lf 8707836061681529323540) (lf 3522833) (lf 3522833))) (node (node (lf 5838921751) (lf 702640708586242064) (lf 5838921751) (lf 5838921751)) (node (lf 35737953558553) (lf 8265006131814288850990) (lf 35737953558553) (lf 35737953558553)) (node (lf 7315693605) (lf 945863680263340100) (lf 7315693605) (lf 7315693605)) (node (lf 3342661) (lf 101166210285606) (lf 3342661) (lf 3342661))) (node (node (lf 270351) (lf 8265105194513416765456) (lf 270351) (lf 270351)) (node (lf 1630345) (lf 1135007169977909302) (lf 1630345) (lf 1630345)) (node (lf 68727329300533) (lf 101164197019656) (lf 68727329300533) (lf 68727329300533)) (node (lf 3383707) (lf 12348686392) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138821) (lf 819744752043212816) (lf 945857082321141816) (lf 1138821)) (node (lf 1826959) (lf 105557411561496) (lf 1826959) (lf 1826959)) (node (lf 129207314768011) (lf 963875880890449984) (lf 129207314768011) (lf 129207314768011)) (node (lf 16577896665) (lf 9002893888271801679880) (lf 16577896665) (lf 16577896665))) (node (node (lf 1138699) (lf 107214866432040) (lf 1098987168514834502) (lf 1138699)) (node (lf 12550758539) (lf 138546787516440) (lf 12550758539) (lf 12550758539)) (node (lf 7852466197) (lf 828739303625916428) (lf 7852466197) (lf 7852466197)) (node (lf 2056431) (lf 93468420816916) (lf 2056431) (lf 2056431))) (node (node (lf 9731956873) (lf 102265521045562) (lf 9731956873) (lf 9731956873)) (node (lf 64324987297813) (lf 1135006070465789992) (lf 64324987297813) (lf 64324987297813)) (node (lf 139103322218701) (lf 1099000916034355242) (lf 139103322218701) (lf 139103322218701)) (node (lf 3227941) (lf 801730898994544676) (lf 3227941) (lf 3227941))) (node (node (lf 1946378259) (lf 702640714223419408) (lf 1946378259) (lf 1946378259)) (node (lf 1126004372998078634) (lf 7600923348458071916596) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1941613) (lf 122610042732624) (lf 1941613) (lf 1941613)) (node (lf 3408215) (lf 891803991053746214) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1409359877) (lf 2684641304) (lf 111063828348996) (lf 1409359877)) (node (lf 12953329809) (lf 819754091852234776) (lf 12953329809) (lf 12953329809)) (node (lf 1062962225558880396) (lf 1008926176989413466) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8389615675) (lf 6789140486433576091660) (lf 8389615675) (lf 8389615675))) (node (node (lf 15944059559947) (lf 13087146024) (lf 1099008059235991632) (lf 15944059559947)) (node (lf 61026049810447) (lf 7084360458003596869660) (lf 61026049810447) (lf 61026049810447)) (node (lf 8191327264458147414166) (lf 1004393986301149204) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17249050849) (lf 108861583835156) (lf 17249050849) (lf 17249050849))) (node (node (lf 12013723795) (lf 1135014321366990912) (lf 12013723795) (lf 12013723795)) (node (lf 1098977826827436180) (lf 981890277923356712) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1827035) (lf 105015709139000) (lf 1827035) (lf 1827035)) (node (lf 3359023) (lf 118758262374436) (lf 3359023) (lf 3359023))) (node (node (lf 14698111115) (lf 918833289694183440) (lf 14698111115) (lf 14698111115)) (node (lf 1441222253865320480) (lf 8043744285419708792884) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16040943823) (lf 6051198663690790535176) (lf 16040943823) (lf 16040943823)) (node (lf 3162467) (lf 111062083518506) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13221666949) (lf 10939662360) (lf 14093533264) (lf 13221666949)) (node (lf 10773348921001831055364) (lf 1135007169977434136) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 62128917192783) (lf 9298167939321234718810) (lf 62128917192783) (lf 62128917192783)) (node (lf 114852675792889672658419804) (lf 9395896332) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 13758472325) (lf 1135002774548742190) (lf 13758472325) (lf 13758472325)) (node (lf 1466419) (lf 8043645193033766928412) (lf 1466419) (lf 1466419)) (node (lf 104575551798932480008470554) (lf 1004418175557320724) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3293449) (lf 7969903248337021779988) (lf 3293449) (lf 3293449))) (node (node (lf 99516339626117) (lf 117660831318102) (lf 99516339626117) (lf 99516339626117)) (node (lf 135801968418983) (lf 117655261069352) (lf 135801968418983) (lf 135801968418983)) (node (lf 843877) (lf 14497079384) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 990882084149657636) (lf 3350935) (lf 3350935))) (node (node (lf 88521223348365) (lf 8043645186436697161744) (lf 88521223348365) (lf 88521223348365)) (node (lf 1630279) (lf 9298023804341949300790) (lf 1630279) (lf 1630279)) (node (lf 16846332147) (lf 7748371176069194350600) (lf 16846332147) (lf 16846332147)) (node (lf 3539313) (lf 118759201898546) (lf 3539313) (lf 3539313)))) (node (node (node (lf 13356032135) (lf 112161126055964) (lf 945863679390908484) (lf 13356032135)) (node (lf 100066766635142) (lf 123158993305624) (lf 100066766635142) (lf 100066766635142)) (node (lf 8929206034056095482002) (lf 909832137216704520) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153060609204256988) (lf 9003074034455920082956) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 13892706443) (lf 878307492667850806) (lf 13892706443) (lf 13892706443)) (node (lf 133603213598867) (lf 9298140883638609985564) (lf 133603213598867) (lf 133603213598867)) (node (lf 6510321755) (lf 1004411579561197604) (lf 6510321755) (lf 6510321755)) (node (lf 3473689) (lf 9003074038853966594068) (lf 3473689) (lf 3473689))) (node (node (lf 14429642887) (lf 819734300642705424) (lf 14429642887) (lf 14429642887)) (node (lf 31339638497305) (lf 112161863893038) (lf 31339638497305) (lf 31339638497305)) (node (lf 6912794663) (lf 990899682979577924) (lf 6912794663) (lf 6912794663)) (node (lf 3260743) (lf 8117396146029278461990) (lf 3260743) (lf 3260743))) (node (node (lf 778267) (lf 1134986279256981520) (lf 778267) (lf 778267)) (node (lf 1777801) (lf 864793390553235514) (lf 1777801) (lf 1777801)) (node (lf 16443662517) (lf 7969822176946659196936) (lf 16443662517) (lf 16443662517)) (node (lf 89619861889040) (lf 129754720993336) (lf 89619861889040) (lf 89619861889040))))) (node (node (node (node (lf 1138823) (lf 878307490117713936) (lf 1098979471933440056) (lf 1138823)) (node (lf 2214830097) (lf 119852807553048) (lf 2214830097) (lf 2214830097)) (node (lf 8634058123378647646346) (lf 9298140903429819285568) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2105589) (lf 990866690986868744) (lf 2105589) (lf 2105589))) (node (node (lf 2885902347) (lf 107215269134376) (lf 990902974870585418) (lf 2885902347)) (node (lf 1400997) (lf 112160655343644) (lf 1400997) (lf 1400997)) (node (lf 7852302357) (lf 882782499154460684) (lf 7852302357) (lf 7852302357)) (node (lf 2023615) (lf 801722102901522452) (lf 2023615) (lf 2023615))) (node (node (lf 720655664502898824) (lf 112163071483968) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 101716973740181) (lf 927841584031383592) (lf 101716973740181) (lf 101716973740181)) (node (lf 1135030266232520908) (lf 122607492530226) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3162407) (lf 7305739405685070168100) (lf 3162407) (lf 3162407))) (node (node (lf 3959644179) (lf 112159850037264) (lf 3959644179) (lf 3959644179)) (node (lf 532543) (lf 864790092018352180) (lf 532543) (lf 532543)) (node (lf 1639378441399517284) (lf 1004421478253002834) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3440987) (lf 1098969576328790054) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2483134469) (lf 107214463729688) (lf 120959433146436) (lf 2483134469)) (node (lf 1335331) (lf 963869282075574296) (lf 1335331) (lf 1335331)) (node (lf 1695823) (lf 138552156323952) (lf 1695823) (lf 1695823)) (node (lf 16980599019) (lf 8117306059743079727116) (lf 16980599019) (lf 16980599019))) (node (node (lf 1206980094170578948) (lf 878301994572759086) (lf 9003002015344788996178) (lf 1206980094170578948)) (node (lf 11745452199) (lf 8043591149838238384156) (lf 11745452199) (lf 11745452199)) (node (lf 1777753) (lf 1004403881905946644) (lf 1777753) (lf 1777753)) (node (lf 17248821441) (lf 118757188632596) (lf 17248821441) (lf 17248821441))) (node (node (lf 14161436819) (lf 123158993854560) (lf 14161436819) (lf 14161436819)) (node (lf 30239992635415) (lf 113263388508200) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332555800657) (lf 972878680957845560) (lf 53332555800657) (lf 53332555800657)) (node (lf 3162419) (lf 882795692287361060) (lf 3162419) (lf 3162419))) (node (node (lf 15944730714125) (lf 8264952072126085890064) (lf 15944730714125) (lf 15944730714125)) (node (lf 565315) (lf 9298140896832749518900) (lf 565315) (lf 565315)) (node (lf 62129856946257) (lf 7231790284410349322248) (lf 62129856946257) (lf 62129856946257)) (node (lf 3539303) (lf 120957688315946) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1543577607) (lf 89620666974236) (lf 16375513168) (lf 1543577607)) (node (lf 98967120789636) (lf 1008908577555300376) (lf 98967120789636) (lf 98967120789636)) (node (lf 1513262256791076880) (lf 1004379691844468744) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 14020088513050675347548) (lf 134149814779916) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1140973579) (lf 112162266964020) (lf 1140973579) (lf 1140973579)) (node (lf 63225878470707) (lf 927853683893977116) (lf 63225878470707) (lf 63225878470707)) (node (lf 121510733439131) (lf 1004421474092253204) (lf 121510733439131) (lf 121510733439131)) (node (lf 3244301) (lf 990873288056635412) (lf 3244301) (lf 3244301))) (node (node (lf 98966046916740) (lf 119857707090010) (lf 98966046916740) (lf 98966046916740)) (node (lf 9076653869361651925142) (lf 123152819290152) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990891) (lf 15839256684) (lf 1990891) (lf 1990891)) (node (lf 3473729) (lf 9002956954059747770404) (lf 3473729) (lf 3473729))) (node (node (lf 720662262378037388) (lf 927853683088670736) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14430101703) (lf 112162400763958) (lf 14430101703) (lf 14430101703)) (node (lf 16577880243) (lf 6789149491433807593480) (lf 16577880243) (lf 16577880243)) (node (lf 3187075) (lf 9002893911361545863218) (lf 3187075) (lf 3187075)))) (node (node (node (lf 22541666164743) (lf 981891931620196380) (lf 1098986069003206724) (lf 22541666164743)) (node (lf 31338833158153) (lf 981897974504865816) (lf 31338833158153) (lf 31338833158153)) (node (lf 5973368853) (lf 945830694914506760) (lf 5973368853) (lf 5973368853)) (node (lf 1056863) (lf 7231862348601457147924) (lf 1056863) (lf 1056863))) (node (node (lf 1187857) (lf 1008906383028650038) (lf 1187857) (lf 1187857)) (node (lf 8929061900174174208146) (lf 864786790262095912) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 6241869853) (lf 1004418176631062564) (lf 6241869853) (lf 6241869853)) (node (lf 3391773) (lf 747687703466000420) (lf 3391773) (lf 3391773))) (node (node (lf 31337759301641) (lf 963849490866044944) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953526455) (lf 1008901981559586862) (lf 12953526455) (lf 12953526455)) (node (lf 7315742763) (lf 945864779774967878) (lf 7315742763) (lf 7315742763)) (node (lf 3195211) (lf 111061815083046) (lf 3195211) (lf 3195211))) (node (node (lf 1319063) (lf 819740897712504856) (lf 1319063) (lf 1319063)) (node (lf 12175256455500754599946) (lf 927853686309896256) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2023543) (lf 108860778528776) (lf 2023543) (lf 2023543)) (node (lf 105564055560256) (lf 882806687403638840) (lf 105564055560256) (lf 105564055560256)))))) (node (node (node (node (node (lf 155653) (lf 734172510832263184) (lf 9002893914660080746552) (lf 155653)) (node (lf 1269903) (lf 1008892084880637976) (lf 1269903) (lf 1269903)) (node (lf 113813212455051) (lf 7896134310629814681664) (lf 113813212455051) (lf 113813212455051)) (node (lf 2023667) (lf 120955406614536) (lf 2023667) (lf 2023667))) (node (node (lf 9740061023700435124228) (lf 1134996726765027356) (lf 8117540277710028996676) (lf 9740061023700435124228)) (node (lf 32438747488267) (lf 1008923970718318616) (lf 32438747488267) (lf 32438747488267)) (node (lf 5570600981) (lf 990866691188293640) (lf 5570600981) (lf 5570600981)) (node (lf 115457138689183988937637950) (lf 9002749779680795328532) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 44531361882121) (lf 1135014320695902262) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325255864371) (lf 864790088797028392) (lf 64325255864371) (lf 64325255864371)) (node (lf 8389369885) (lf 11140849702) (lf 8389369885) (lf 8389369885)) (node (lf 3359007) (lf 6789167521225479897124) (lf 3359007) (lf 3359007))) (node (node (lf 48932092846089) (lf 702640709391581200) (lf 48932092846089) (lf 48932092846089)) (node (lf 67623924949035) (lf 8264961099116549947444) (lf 67623924949035) (lf 67623924949035)) (node (lf 15906726059) (lf 122609103142986) (lf 15906726059) (lf 15906726059)) (node (lf 3457359) (lf 134151559610406) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1335435) (lf 1008895936393117712) (lf 8117540271112959230008) (lf 1335435)) (node (lf 6509830169) (lf 819750793317302296) (lf 6509830169) (lf 6509830169)) (node (lf 130306960629963) (lf 1008919579919646798) (lf 130306960629963) (lf 130306960629963)) (node (lf 2105529) (lf 9002956938666584981512) (lf 2105529) (lf 2105529))) (node (node (lf 13624254603) (lf 119857706909736) (lf 972892974139195472) (lf 13624254603)) (node (lf 1941669) (lf 85769423487004) (lf 1941669) (lf 1941669)) (node (lf 103366625961301253300994070) (lf 972854491702034444) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8658067569) (lf 7231952420594004721684) (lf 8658067569) (lf 8658067569))) (node (node (lf 3422740499) (lf 981890282822516800) (lf 3422740499) (lf 3422740499)) (node (lf 134702591025317) (lf 112162668757032) (lf 134702591025317) (lf 134702591025317)) (node (lf 1135030266232406172) (lf 14966784056) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3457321) (lf 8117396144929766834212) (lf 3457321) (lf 3457321))) (node (node (lf 10537361555) (lf 1134986279256391696) (lf 10537361555) (lf 10537361555)) (node (lf 1564859) (lf 1008918478797406260) (lf 1564859) (lf 1564859)) (node (lf 138554371817676) (lf 1099000918718709842) (lf 138554371817676) (lf 138554371817676)) (node (lf 3375457) (lf 801734197529428010) (lf 3375457) (lf 3375457)))) (node (node (node (lf 10000343173) (lf 113262784528408) (lf 118760544075846) (lf 10000343173)) (node (lf 1351843) (lf 837769590141796376) (lf 1351843) (lf 1351843)) (node (lf 113813078204559) (lf 9298167932724164952142) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846250203) (lf 101164465455116) (lf 16846250203) (lf 16846250203))) (node (node (lf 112710479093899) (lf 112161864310830) (lf 112710479093899) (lf 112710479093899)) (node (lf 16040452239) (lf 918834390011133980) (lf 16040452239) (lf 16040452239)) (node (lf 15101272279) (lf 891794096455729172) (lf 15101272279) (lf 15101272279)) (node (lf 3227907) (lf 7748515297854340235284) (lf 3227907) (lf 3227907))) (node (node (lf 15944596496389) (lf 1008919577168183374) (lf 15944596496389) (lf 15944596496389)) (node (lf 93696104730989123407757334) (lf 138552156323880) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 106390194929471084095471648) (lf 13154115652) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3424567) (lf 9002893903664964468772) (lf 3424567) (lf 3424567))) (node (node (lf 10478164982626875818004) (lf 7600878292670588829712) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1630403) (lf 7600896327959819272246) (lf 1630403) (lf 1630403)) (node (lf 1657395039200706640) (lf 8707529810309797806088) (lf 1657395039200706640) (lf 1657395039200706640)) (node (lf 3285391) (lf 8117540263416377835562) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10134560903) (lf 810733699330375708) (lf 129756868477016) (lf 10134560903)) (node (lf 56628540203047) (lf 981890277923356696) (lf 56628540203047) (lf 56628540203047)) (node (lf 120410953375891) (lf 747672311309844488) (lf 120410953375891) (lf 120410953375891)) (node (lf 141304224653533) (lf 9002902897670079692812) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 3154239495) (lf 1008913530995081268) (lf 3154239495) (lf 3154239495)) (node (lf 133602945179827) (lf 1135019266753396764) (lf 133602945179827) (lf 133602945179827)) (node (lf 138003407790235) (lf 1004393987374891044) (lf 138003407790235) (lf 138003407790235)) (node (lf 3440913) (lf 8707809040083765051412) (lf 3440913) (lf 3440913))) (node (node (lf 1677910023) (lf 1135030262339436640) (lf 1677910023) (lf 1677910023)) (node (lf 31339772813353) (lf 8264952088618760306734) (lf 31339772813353) (lf 31339772813353)) (node (lf 133056612024482) (lf 909834883244310596) (lf 133056612024482) (lf 133056612024482)) (node (lf 3195205) (lf 93469628776486) (lf 3195205) (lf 3195205))) (node (node (lf 990879889489035404) (lf 1135019265948090384) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1630405) (lf 8265123229802647207990) (lf 1630405) (lf 1630405)) (node (lf 2007157) (lf 93467615510536) (lf 2007157) (lf 2007157)) (node (lf 3506557) (lf 107764488110136) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 548883) (lf 783715955024183312) (lf 909828285167910968) (lf 548883)) (node (lf 1564823) (lf 98959536488472) (lf 1564823) (lf 1564823)) (node (lf 129207314800843) (lf 9298086860234290741312) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577880247) (lf 7748515291257270468616) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731907719) (lf 107214463729704) (lf 9003074065242245660740) (lf 9731907719)) (node (lf 12550791339) (lf 1135026961187029016) (lf 12550791339) (lf 12550791339)) (node (lf 6241853461) (lf 666609717040283660) (lf 6241853461) (lf 6241853461)) (node (lf 2105567) (lf 7748380189865518874644) (lf 2105567) (lf 2105567))) (node (node (lf 10035389081661512728584) (lf 927843788759089210) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 31339638464533) (lf 981883680853491752) (lf 31339638464533) (lf 31339638464533)) (node (lf 139103053766861) (lf 12819185706) (lf 139103053766861) (lf 139103053766861)) (node (lf 3522847) (lf 6789203550022498926628) (lf 3522847) (lf 3522847))) (node (node (lf 84628054252196339615170568) (lf 918820095554453520) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 102816351084699) (lf 8264979113515059462196) (lf 102816351084699) (lf 102816351084699)) (node (lf 16846250155) (lf 990902975072010314) (lf 16846250155) (lf 16846250155)) (node (lf 3277139) (lf 8117450189224807006246) (lf 3277139) (lf 3277139)))) (node (node (node (lf 7158066364012550996100) (lf 1134996725959720976) (lf 9003002001051137835064) (lf 7158066364012550996100)) (node (lf 10805813393) (lf 963865983540641816) (lf 10805813393) (lf 10805813393)) (node (lf 130305886822541) (lf 1008923977966157910) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389615731) (lf 81373255860236) (lf 8389615731) (lf 8389615731))) (node (node (lf 13624500363) (lf 7516520483) (lf 1098997064119550032) (lf 13624500363)) (node (lf 1433647) (lf 7084333436405832597532) (lf 1433647) (lf 1433647)) (node (lf 135804116164807) (lf 1099000914021089292) (lf 135804116164807) (lf 135804116164807)) (node (lf 8657969217) (lf 8117396136133673811988) (lf 8657969217) (lf 8657969217))) (node (node (lf 10403094675) (lf 105564055928896) (lf 10403094675) (lf 10403094675)) (node (lf 1098979476296319140) (lf 112163071459368) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 778327) (lf 909832140437930040) (lf 778327) (lf 778327)) (node (lf 3244331) (lf 111061680865316) (lf 3244331) (lf 3244331))) (node (node (lf 12550627475) (lf 6715425569931664982032) (lf 12550627475) (lf 12550627475)) (node (lf 1441187619047669792) (lf 8265069185507607035956) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7584210991) (lf 1099008066416705644) (lf 7584210991) (lf 7584210991)) (node (lf 3490145) (lf 7969822195638356869162) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11074117765) (lf 123156241842200) (lf 118760812511306) (lf 11074117765)) (node (lf 1351717) (lf 963870381587218456) (lf 1351717) (lf 1351717)) (node (lf 1071978770998050958) (lf 1008923971792142422) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2072701) (lf 7969822179145682452492) (lf 2072701) (lf 2072701))) (node (node (lf 112710479126669) (lf 1008913530592428078) (lf 112710479126669) (lf 112710479126669)) (node (lf 12953444497) (lf 918839887569354780) (lf 12953444497) (lf 12953444497)) (node (lf 1794139) (lf 122605479264276) (lf 1794139) (lf 1794139)) (node (lf 3318163) (lf 9002893894868871446548) (lf 3318163) (lf 3318163))) (node (node (lf 29139004465157) (lf 1135020366734786638) (lf 29139004465157) (lf 29139004465157)) (node (lf 101717107859607) (lf 1135020364117164072) (lf 101717107859607) (lf 101717107859607)) (node (lf 9445746397716005191840) (lf 778320) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3440955) (lf 7969903257133114802212) (lf 3440955) (lf 3440955))) (node (node (lf 86322065875085) (lf 918839886764048400) (lf 86322065875085) (lf 86322065875085)) (node (lf 1459221259480481796) (lf 7600923349557583544374) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7986896947) (lf 90169080578056) (lf 7986896947) (lf 7986896947)) (node (lf 3457393) (lf 7969822200036403380274) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13355835527) (lf 837759151358033948) (lf 8707755023276515573828) (lf 13355835527)) (node (lf 819750800901554310) (lf 113263388508184) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 981902380672499858) (lf 882780300131205128) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1153060609606975708) (lf 9002956940865608237068) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 11745239183) (lf 837769597188259894) (lf 11745239183) (lf 11745239183)) (node (lf 102816619585683) (lf 8043744272225569259548) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956933029609626) (lf 12819136548) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3375385) (lf 9002983966861419020308) (lf 3375385) (lf 3375385))) (node (node (lf 12282159251) (lf 79167521751056) (lf 12282159251) (lf 12282159251)) (node (lf 31339772715033) (lf 9298023799943902789678) (lf 31339772715033) (lf 31339772715033)) (node (lf 7852564549) (lf 1004418178778546244) (lf 7852564549) (lf 7852564549)) (node (lf 3162439) (lf 7231952430489609371686) (lf 3162439) (lf 3162439))) (node (node (lf 778273) (lf 8265123208911926280208) (lf 778273) (lf 778273)) (node (lf 1777861) (lf 918839889582620730) (lf 1777861) (lf 1777861)) (node (lf 8389566517) (lf 7231952413996934955016) (lf 8389566517) (lf 8389566517)) (node (lf 3473791) (lf 115461069619256) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1204357) (lf 878301992559493136) (lf 972878680488017976) (lf 1204357)) (node (lf 8191210140627507527822) (lf 13690535960) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8634058124478226456770) (lf 9298122889031309770816) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16577896633) (lf 909801896888844296) (lf 16577896633) (lf 16577896633))) (node (node (lf 1812045835) (lf 105557411561507) (lf 8117540278809540624454) (lf 1812045835)) (node (lf 15772115115) (lf 810733698323644444) (lf 15772115115) (lf 15772115115)) (node (lf 7852499013) (lf 1004403881369075724) (lf 7852499013) (lf 7852499013)) (node (lf 2056415) (lf 6789203541226405904404) (lf 2056415) (lf 2056415))) (node (node (lf 9731940489) (lf 1135009371618508858) (lf 9731940489) (lf 9731940489)) (node (lf 11363716797751741530132) (lf 837769590141796392) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 123709890863261) (lf 12819251250) (lf 123709890863261) (lf 123709890863261)) (node (lf 3260709) (lf 7969795170742057713700) (lf 3260709) (lf 3260709))) (node (node (lf 1946378251) (lf 810727101253877776) (lf 1946378251) (lf 1946378251)) (node (lf 1126004372998078618) (lf 7896071253637961613364) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 68727060930661) (lf 134155384815696) (lf 68727060930661) (lf 68727060930661)) (node (lf 3424599) (lf 945847186716491814) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2483101701) (lf 13086556184) (lf 13153992772) (lf 2483101701)) (node (lf 15100813457) (lf 864790088797028376) (lf 15100813457) (lf 15100813457)) (node (lf 1062970472097464460) (lf 1135026966556016730) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8255332411) (lf 90169349013516) (lf 8255332411) (lf 8255332411))) (node (node (lf 9887580933094851559428) (lf 138549404860456) (lf 8117540285406610391122) (lf 9887580933094851559428)) (node (lf 11142328850567594852390) (lf 918833290499489820) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 9076798002144061571222) (lf 1004396185324437524) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17249050817) (lf 111060607123476) (lf 17249050817) (lf 17249050817))) (node (node (lf 14161207443) (lf 113263389204558) (lf 14161207443) (lf 14161207443)) (node (lf 1098979476296204436) (lf 1008911876090232872) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1827031) (lf 122607895183416) (lf 1827031) (lf 1827031)) (node (lf 3457327) (lf 120957285662756) (lf 3457327) (lf 3457327))) (node (node (lf 14698373275) (lf 7600869285471334072336) (lf 14698373275) (lf 14698373275)) (node (lf 12953526433) (lf 8265105214304626065460) (lf 12953526433) (lf 12953526433)) (node (lf 16040943791) (lf 6567707497755597504520) (lf 16040943791) (lf 16040943791)) (node (lf 3228003) (lf 11409162282) (lf 3228003) (lf 3228003)))) (node (node (node (lf 13221798021) (lf 7516741656) (lf 14496235600) (lf 13221798021)) (node (lf 88255274414891845003001860) (lf 864793387331960856) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 53331750412305) (lf 1135030259722092640) (lf 53331750412305) (lf 53331750412305)) (node (lf 14020102025499227619436) (lf 115458116829196) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 13758603405) (lf 878301994975412276) (lf 13758603405) (lf 13758603405)) (node (lf 32439284441139) (lf 8265006121918684200988) (lf 32439284441139) (lf 32439284441139)) (node (lf 104576584825608357357961242) (lf 972858889278578708) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326217) (lf 8707773011286746021908) (lf 3326217) (lf 3326217))) (node (node (lf 810733704834072708) (lf 1135024764781297750) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135801968320663) (lf 1008926169741606952) (lf 135801968320663) (lf 135801968320663)) (node (lf 876645) (lf 14967046232) (lf 876645) (lf 876645)) (node (lf 3375425) (lf 1098968476817162276) (lf 3375425) (lf 3375425))) (node (node (lf 121506840682645) (lf 8265006115321614434320) (lf 121506840682645) (lf 121506840682645)) (node (lf 12027664488512300269574) (lf 927853685638807606) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16443662547) (lf 7969732104954111623176) (lf 16443662547) (lf 16443662547)) (node (lf 3277173) (lf 120958225186866) (lf 3277173) (lf 3277173)))) (node (node (node (lf 7305658333200028598407) (lf 927831143905607708) (lf 972885277557784644) (lf 7305658333200028598407)) (node (lf 31338833174565) (lf 13691125784) (lf 31338833174565) (lf 31338833174565)) (node (lf 6241853523) (lf 1004413776705437704) (lf 6241853523) (lf 6241853523)) (node (lf 1056891) (lf 6567779561946705330196) (lf 1056891) (lf 1056891))) (node (node (lf 11745222791) (lf 112162401181750) (lf 11745222791) (lf 11745222791)) (node (lf 6863008549520194945170) (lf 1008892085954936860) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 68725987057755) (lf 1004413778584485924) (lf 68725987057755) (lf 68725987057755)) (node (lf 3490073) (lf 6789149506826970382372) (lf 3490073) (lf 3490073))) (node (node (lf 14429905047) (lf 864770297587499024) (lf 14429905047) (lf 14429905047)) (node (lf 35737953443865) (lf 8265069182209072152622) (lf 35737953443865) (lf 35737953443865)) (node (lf 13208400242012120989734) (lf 990899676537126980) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3293511) (lf 9002839861568947552294) (lf 3293511) (lf 3293511))) (node (node (lf 188431) (lf 85764591550488) (lf 188431) (lf 188431)) (node (lf 118760544960648) (lf 1008918479200059450) (lf 118760544960648) (lf 118760544960648)) (node (lf 139104664576181) (lf 8117396129536604045320) (lf 139104664576181) (lf 139104664576181)) (node (lf 89620667195420) (lf 134152767569976) (lf 89620667195420) (lf 89620667195420))))) (node (node (node (node (lf 1204359) (lf 112161125957648) (lf 7969939296925250109496) (lf 1204359)) (node (lf 4362346525) (lf 123151745089560) (lf 4362346525) (lf 4362346525)) (node (lf 8634058124478159274122) (lf 1008911877164236864) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007257) (lf 1062924286098538504) (lf 2007257) (lf 2007257))) (node (node (lf 5033517067) (lf 13691543592) (lf 1098989367538090058) (lf 5033517067)) (node (lf 1400973) (lf 927827290380107804) (lf 1400973) (lf 1400973)) (node (lf 12544308438262711205908) (lf 1004410478438940684) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 1958111) (lf 7748434233061047418900) (lf 1958111) (lf 1958111))) (node (node (lf 1204243) (lf 112163273834560) (lf 1204243) (lf 1204243)) (node (lf 99517816152213) (lf 1008906378532012072) (lf 99517816152213) (lf 99517816152213)) (node (lf 1008927827197264028) (lf 1004421476105519154) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3211559) (lf 7453313358275015016484) (lf 3211559) (lf 3211559))) (node (node (lf 6107127827) (lf 927820693310341136) (lf 6107127827) (lf 6107127827)) (node (lf 516155) (lf 9298023803242437673012) (lf 516155) (lf 516155)) (node (lf 139104127639757) (lf 990907379560972370) (lf 139104127639757) (lf 139104127639757)) (node (lf 3473755) (lf 9002956955159259398182) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4630618117) (lf 100066497314840) (lf 129755526299716) (lf 4630618117)) (node (lf 303139) (lf 981883680853491736) (lf 303139) (lf 303139)) (node (lf 44535523139655) (lf 8265105228598277226574) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980599003) (lf 9002749775282748817420) (lf 16980599003) (lf 16980599003))) (node (node (lf 1206980094371930116) (lf 837765199141748782) (lf 9003002018643323879512) (lf 1206980094371930116)) (node (lf 11745452175) (lf 8264952078723155656732) (lf 11745452175) (lf 11745452175)) (node (lf 6510288983) (lf 12819005460) (lf 6510288983) (lf 6510288983)) (node (lf 3162371) (lf 120956211920916) (lf 3162371) (lf 3162371))) (node (node (lf 7748434236364146507923) (lf 13691543664) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633258023) (lf 117661435084840) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332287299617) (lf 1004421476508172344) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277107) (lf 7748515306650433257508) (lf 3277107) (lf 3277107))) (node (node (lf 18143888187405) (lf 810727105280507920) (lf 18143888187405) (lf 18143888187405)) (node (lf 581699) (lf 1008905280094470196) (lf 581699) (lf 581699)) (node (lf 1657395039200723052) (lf 666607517010395144) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3178861) (lf 134151828045866) (lf 3178861) (lf 3178861)))) (node (node (node (lf 2617319431) (lf 107212853018652) (lf 118761349382226) (lf 2617319431)) (node (lf 1368103) (lf 102262098051096) (lf 1368103) (lf 1368103)) (node (lf 1728595) (lf 666607518017028104) (lf 1728595) (lf 1728595)) (node (lf 14020102025498824900700) (lf 7969876222341210996748) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 1140973575) (lf 963877534721294388) (lf 1140973575) (lf 1140973575)) (node (lf 92487031301390908245950482) (lf 963882480913006620) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 138003542139083) (lf 990873288258060308) (lf 138003542139083) (lf 138003542139083)) (node (lf 3293453) (lf 1062930883168305172) (lf 3293453) (lf 3293453))) (node (node (lf 810733704834072708) (lf 119859854573658) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653869361651826838) (lf 1135030259721961512) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925315) (lf 16376127604) (lf 1925315) (lf 1925315)) (node (lf 3506497) (lf 8117540260117842952228) (lf 3506497) (lf 3506497))) (node (node (lf 8117288054694580748428) (lf 963882480107700240) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13893165191) (lf 8265069186607118663734) (lf 13893165191) (lf 13893165191)) (node (lf 16846315731) (lf 91268592222216) (lf 16846315731) (lf 16846315731)) (node (lf 3219847) (lf 891810588123512882) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13745036271621) (lf 1008895937198424092) (lf 7969939303522319876164) (lf 13745036271621)) (node (lf 1333096278779019300) (lf 1008919572671741976) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 6241804357) (lf 1004418174752014344) (lf 6241804357) (lf 6241804357)) (node (lf 1007735) (lf 738671708118220820) (lf 1007735) (lf 1007735))) (node (node (lf 9346855575561) (lf 1008913531129298998) (lf 9346855575561) (lf 9346855575561)) (node (lf 8929061901273685835922) (lf 112161863352360) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725718605853) (lf 1004421475165995044) (lf 68725718605853) (lf 68725718605853)) (node (lf 3440925) (lf 7748380198661611896868) (lf 3440925) (lf 3440925))) (node (node (lf 48929945346057) (lf 981863889643962384) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953526453) (lf 7084369478396991160372) (lf 12953526453) (lf 12953526453)) (node (lf 7181262891) (lf 972886377539240006) (lf 7181262891) (lf 7181262891)) (node (lf 3244363) (lf 11140726822) (lf 3244363) (lf 3244363))) (node (node (lf 1319055) (lf 864776894657298456) (lf 1319055) (lf 1319055)) (node (lf 12175328513094792527882) (lf 963882483328925760) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7986896951) (lf 111059801817096) (lf 7986896951) (lf 7986896951)) (node (lf 13691543619) (lf 7748515317645549535288) (lf 13691543619) (lf 13691543619)))))) (node (node (node (node (node (lf 90119) (lf 878287698908119056) (lf 891813886658396216) (lf 90119)) (node (lf 1564827) (lf 85769423388696) (lf 1564827) (lf 1564827)) (node (lf 129207314784459) (lf 8043708263219759530048) (lf 129207314784459) (lf 129207314784459)) (node (lf 2023639) (lf 129751499767816) (lf 2023639) (lf 2023639))) (node (node (lf 9740061028098481635332) (lf 1135014318951071772) (lf 8707836088069808390212) (lf 9740061028098481635332)) (node (lf 58827831894059) (lf 117655261069336) (lf 58827831894059) (lf 58827831894059)) (node (lf 7852417045) (lf 1062954524547579912) (lf 7852417045) (lf 7852417045)) (node (lf 2105595) (lf 91269397528596) (lf 2105595) (lf 2105595))) (node (node (lf 10035172900632860393480) (lf 864793393975787578) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 29140480991253) (lf 112162266054696) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709890977997) (lf 882796792805621798) (lf 123709890977997) (lf 123709890977997)) (node (lf 3408159) (lf 93469494558756) (lf 3408159) (lf 3408159))) (node (node (lf 84626873552489231146975240) (lf 6641530507245635469328) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 67623924883483) (lf 819754095744565300) (lf 67623924883483) (lf 67623924883483)) (node (lf 16040943819) (lf 1004418179181199434) (lf 16040943819) (lf 16040943819)) (node (lf 3490127) (lf 882796791798988838) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1597579) (lf 1008913528579162128) (lf 8707836081472738623544) (lf 1597579)) (node (lf 4362346513) (lf 864786790262095896) (lf 4362346513) (lf 4362346513)) (node (lf 121509793849485) (lf 113263388786766) (lf 121509793849485) (lf 121509793849485)) (node (lf 1777849) (lf 8117540244724680163336) (lf 1777849) (lf 1777849))) (node (node (lf 11476787339) (lf 119859854393384) (lf 990907372917112912) (lf 11476787339)) (node (lf 1941645) (lf 1134992876326158364) (lf 1941645) (lf 1941645)) (node (lf 103367511432038939215151126) (lf 1004421473555382284) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8658067553) (lf 828743700665794580) (lf 8658067553) (lf 8658067553))) (node (node (lf 3422773267) (lf 981891934036115520) (lf 3422773267) (lf 3422773267)) (node (lf 134702591025301) (lf 927843783054671912) (lf 134702591025301) (lf 134702591025301)) (node (lf 1826911) (lf 882806688410271800) (lf 1826911) (lf 1826911)) (node (lf 3506473) (lf 9002839860469435924516) (lf 3506473) (lf 3506473))) (node (node (lf 10537361547) (lf 6641611572038928285712) (lf 10537361547) (lf 10537361547)) (node (lf 1564855) (lf 112162266546228) (lf 1564855) (lf 1564855)) (node (lf 1957999) (lf 990910671653404760) (lf 1957999) (lf 1957999)) (node (lf 3408225) (lf 101166478721066) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11074084997) (lf 117658683621400) (lf 120959567364166) (lf 11074084997)) (node (lf 1368227) (lf 864791188308672536) (lf 1368227) (lf 1368227)) (node (lf 131405532684431) (lf 1135020364117442638) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846250171) (lf 7231952416195958210572) (lf 16846250171) (lf 16846250171))) (node (node (lf 13758472331) (lf 927837191689322542) (lf 13758472331) (lf 13758472331)) (node (lf 8781505959233624260750) (lf 8264961085922410414108) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101272279) (lf 1004411578487455764) (lf 15101272279) (lf 15101272279)) (node (lf 3260675) (lf 7969876226739257507860) (lf 3260675) (lf 3260675))) (node (node (lf 29139004497941) (lf 1008919572671742019) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107957927) (lf 981897974504865832) (lf 101717107957927) (lf 101717107957927)) (node (lf 106390194929471083827036192) (lf 14966882372) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3522871) (lf 891802891542118436) (lf 3522871) (lf 3522871))) (node (node (lf 10478164982626875817996) (lf 8264961079325340647440) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1663171) (lf 8264979114614571089974) (lf 1663171) (lf 1663171)) (node (lf 1990771) (lf 9002677715489687502856) (lf 1990771) (lf 1990771)) (node (lf 3375473) (lf 101167015591986) (lf 3375473) (lf 3375473)))) (node (node (node (lf 11208302727) (lf 878300893853155356) (lf 134154915053656) (lf 11208302727)) (node (lf 88859811084653856798556166) (lf 1008911876090232856) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 133605092909203) (lf 860288693024784392) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104664527069) (lf 972854491232206860) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 5301985295) (lf 98966986162228) (lf 5301985295) (lf 5301985295)) (node (lf 102816485367955) (lf 8043708243428550230044) (lf 102816485367955) (lf 102816485367955)) (node (lf 9224371956933029675210) (lf 1004400584444756004) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3457297) (lf 9002956945263654748180) (lf 3457297) (lf 3457297))) (node (node (lf 3691192343) (lf 138549404860528) (lf 3691192343) (lf 3691192343)) (node (lf 31339772813337) (lf 810743597954924590) (lf 31339772813337) (lf 31339772813337)) (node (lf 7852630117) (lf 122608700489796) (lf 7852630117) (lf 7852630117)) (node (lf 3227973) (lf 7453250308979743342630) (lf 3227973) (lf 3227973))) (node (node (lf 270363) (lf 8265069165716397735952) (lf 270363) (lf 270363)) (node (lf 1777863) (lf 1008906379606097974) (lf 1777863) (lf 1777863)) (node (lf 8389566579) (lf 97865662087176) (lf 8389566579) (lf 8389566579)) (node (lf 3539325) (lf 108863999754296) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 77978150488493595035746308) (lf 810737552788455440) (lf 7969903268128231079992) (lf 77978150488493595035746308)) (node (lf 1826967) (lf 100059182333976) (lf 1826967) (lf 1826967)) (node (lf 120410416439435) (lf 8043744292016778559552) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577650871) (lf 7969876220142187741192) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731907717) (lf 107214597963816) (lf 945864778902536262) (lf 9731907717)) (node (lf 11745452171) (lf 123152819290136) (lf 11745452171) (lf 11745452171)) (node (lf 7852466245) (lf 1004384090159480844) (lf 7852466245) (lf 7852466245)) (node (lf 2105535) (lf 7969741118750436147220) (lf 2105535) (lf 2105535))) (node (node (lf 10035389081661512712200) (lf 981886984287633466) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 64325255864357) (lf 1008905279020367912) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510733389981) (lf 11409285162) (lf 121510733389981) (lf 121510733389981)) (node (lf 3178789) (lf 97867541135396) (lf 3178789) (lf 3178789))) (node (node (lf 84628054252200188107210760) (lf 7600761199080276983824) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 138001260109995) (lf 837768494254080052) (lf 138001260109995) (lf 138001260109995)) (node (lf 15772246187) (lf 1099000918181838922) (lf 15772246187) (lf 15772246187)) (node (lf 3424597) (lf 8707745999584586399782) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1089541) (lf 89620666875928) (lf 9003074058645175894072) (lf 1089541)) (node (lf 12953329821) (lf 1008901980485435416) (lf 12953329821) (lf 12953329821)) (node (lf 1062970472097464516) (lf 117661435297878) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8389615723) (lf 7969660049559096819724) (lf 8389615723) (lf 8389615723))) (node (node (lf 7453250302387237781643) (lf 10939662376) (lf 1062970465587003472) (lf 7453250302387237781643)) (node (lf 25841409253391) (lf 918829991964557340) (lf 25841409253391) (lf 25841409253391)) (node (lf 118211661586583) (lf 860277698713649172) (lf 118211661586583) (lf 118211661586583)) (node (lf 8657838145) (lf 9002839851673342902292) (lf 8657838145) (lf 8657838145))) (node (node (lf 12013707411) (lf 107215269527616) (lf 12013707411) (lf 12013707411)) (node (lf 1098979476296319124) (lf 927847081589604392) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 778319) (lf 909828286174543928) (lf 778319) (lf 778319)) (node (lf 3309867) (lf 11006509092) (lf 3309867) (lf 3309867))) (node (node (lf 14698111123) (lf 6862999522521609830416) (lf 14698111123) (lf 14698111123)) (node (lf 1441222253865320504) (lf 927840486801653812) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7449927727) (lf 76974940848136) (lf 7449927727) (lf 7449927727)) (node (lf 3514795) (lf 8117396148228301717546) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221601413) (lf 123158389325848) (lf 120959835799626) (lf 13221601413)) (node (lf 29139809902597) (lf 1008906378532012056) (lf 29139809902597) (lf 29139809902597)) (node (lf 1071978770998018190) (lf 9298167937122211463254) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68727732084845) (lf 9002839847275296391180) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 13758505101) (lf 95668451278894) (lf 13758505101) (lf 13758505101)) (node (lf 1581201) (lf 7600923335263932383260) (lf 1581201) (lf 1581201)) (node (lf 51133398278219) (lf 945860935041040404) (lf 51133398278219) (lf 51133398278219)) (node (lf 3211529) (lf 891794095449096212) (lf 3211529) (lf 3211529))) (node (node (lf 3557007381) (lf 1008923975214694486) (lf 3557007381) (lf 3557007381)) (node (lf 135802102669479) (lf 981902372551442472) (lf 135802102669479) (lf 135802102669479)) (node (lf 1153045214564941984) (lf 14094426194) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3506491) (lf 945846087204864036) (lf 3506491) (lf 3506491))) (node (node (lf 121506572230805) (lf 7600923328666862616592) (lf 121506572230805) (lf 121506572230805)) (node (lf 13758931077) (lf 8265006136212335362102) (lf 13758931077) (lf 13758931077)) (node (lf 7718199347) (lf 7231862342004387381256) (lf 7718199347) (lf 7718199347)) (node (lf 3482023) (lf 107764085456946) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208417415) (lf 864780749122306076) (lf 909834882237677636) (lf 11208417415)) (node (lf 100067236438178) (lf 117661435084824) (lf 100067236438178) (lf 100067236438178)) (node (lf 1089988771729391762) (lf 1004410478170505224) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1153060609606910172) (lf 8707836057283482812428) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 13892722831) (lf 878304194132918326) (lf 13892722831) (lf 13892722831)) (node (lf 133603213631667) (lf 8265105201110486532124) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956382669815962) (lf 14966620196) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3408153) (lf 8707854076080038838292) (lf 3408153) (lf 3408153))) (node (node (lf 14429642899) (lf 783705503086870544) (lf 14429642899) (lf 14429642899)) (node (lf 35737953542185) (lf 927853685101936686) (lf 35737953542185) (lf 35737953542185)) (node (lf 7852564517) (lf 972885278027612228) (lf 7852564517) (lf 7852564517)) (node (lf 3211591) (lf 828753596270444582) (lf 3211591) (lf 3211591))) (node (node (lf 221207) (lf 9298140877041540218896) (lf 221207) (lf 221207)) (node (lf 14564237449) (lf 7600923351756606799930) (lf 14564237449) (lf 14564237449)) (node (lf 13724936101522781798452) (lf 828737103596027912) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 3506559) (lf 118759604551736) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1335429) (lf 837759150552727568) (lf 990893079265935416) (lf 1335429)) (node (lf 1318945) (lf 113254932480024) (lf 1318945) (lf 1318945)) (node (lf 8043708269824413548682) (lf 8265123235300205346880) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023641) (lf 945830694042075144) (lf 2023641) (lf 2023641))) (node (node (lf 2885787659) (lf 105564055535656) (lf 9003074066341757288518) (lf 2885787659)) (node (lf 15771984011) (lf 819740897712603164) (lf 15771984011) (lf 15771984011)) (node (lf 6241689621) (lf 12818939916) (lf 6241689621) (lf 6241689621)) (node (lf 2023663) (lf 97866467393556) (lf 2023663) (lf 2023663))) (node (node (lf 10805715085) (lf 112163071459363) (lf 10805715085) (lf 10805715085)) (node (lf 11363716797751741415444) (lf 864791188308672552) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 139103322218653) (lf 14966734898) (lf 139103322218653) (lf 139103322218653)) (node (lf 3309861) (lf 101166076067876) (lf 3309861) (lf 3309861))) (node (node (lf 3959660571) (lf 837748699420753936) (lf 3959660571) (lf 3959660571)) (node (lf 1126004372998013082) (lf 8043645206227906461748) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 13429788193594314408036) (lf 972892981051457618) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359067) (lf 972868784883367974) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630585349) (lf 95668450738200) (lf 115461874925636) (lf 4630585349)) (node (lf 15101075617) (lf 112162266054680) (lf 15101075617) (lf 15101075617)) (node (lf 8707854107422429315212) (lf 123158993436768) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8255135803) (lf 738667310071709708) (lf 8255135803) (lf 8255135803))) (node (node (lf 1206973497100812292) (lf 810743601377476654) (lf 8707836095766389784658) (lf 1206973497100812292)) (node (lf 11142328850567594852366) (lf 7600869292068403839004) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9076798002144061472918) (lf 1004400583371014164) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2105569) (lf 9932767252) (lf 2105569) (lf 2105569))) (node (node (lf 12013756563) (lf 113263389466702) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 105560632983592) (lf 1499191) (lf 1499191)) (node (lf 1827023) (lf 1004418177973239864) (lf 1827023) (lf 1827023)) (node (lf 3506479) (lf 129753378816036) (lf 3506479) (lf 3506479))) (node (node (lf 8043618171440365453450) (lf 7896017190651223769104) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 17248559289) (lf 8265123228703135580212) (lf 17248559289) (lf 17248559289)) (node (lf 16040714415) (lf 6789068426640514777096) (lf 16040714415) (lf 16040714415)) (node (lf 3309923) (lf 115460130095146) (lf 3309923) (lf 3309923)))) (node (node (node (lf 7231862348606289805445) (lf 13087146008) (lf 14764703824) (lf 7231862348606289805445)) (node (lf 10773348927598900822020) (lf 112162668757016) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 62127843434513) (lf 105013293342740) (lf 62127843434513) (lf 62127843434513)) (node (lf 14020102025499227619420) (lf 118756651761676) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 7526974222789667537028) (lf 837768497676632116) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 32439150206995) (lf 864776897878818844) (lf 32439150206995) (lf 32439150206995)) (node (lf 104576584825608357357895706) (lf 972882532805312532) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3178765) (lf 945837291111841812) (lf 3178765) (lf 3178765))) (node (node (lf 85771907383428) (lf 1008926174237950042) (lf 85771907383428) (lf 85771907383428)) (node (lf 7010591510958326464662) (lf 119854284357672) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 876647) (lf 14765514844) (lf 876647) (lf 876647)) (node (lf 3408193) (lf 7969939285930133831716) (lf 3408193) (lf 3408193))) (node (node (lf 121506840682637) (lf 864770300809052176) (lf 121506840682637) (lf 121506840682637)) (node (lf 12027736546106338197510) (lf 963882482657837110) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16443662515) (lf 8117306057544056471560) (lf 16443662515) (lf 16443662515)) (node (lf 3252619) (lf 129754318340146) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1122313) (lf 963877533110681628) (lf 990899676335702084) (lf 1122313)) (node (lf 22542605918217) (lf 138552156323864) (lf 22542605918217) (lf 22542605918217)) (node (lf 5973368901) (lf 105012487913480) (lf 5973368901) (lf 5973368901)) (node (lf 1056887) (lf 6789140490831622602772) (lf 1056887) (lf 1056887))) (node (node (lf 13892706439) (lf 963877534855512118) (lf 13892706439) (lf 13892706439)) (node (lf 8929061901273753084066) (lf 9298167905236374257692) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 53332555816989) (lf 105014366961700) (lf 53332555816989) (lf 53332555816989)) (node (lf 3522841) (lf 91270471270436) (lf 3522841) (lf 3522841))) (node (node (lf 963870385950048390) (lf 112159849906192) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 106115288719541) (lf 8265105211006091182126) (lf 106115288719541) (lf 106115288719541)) (node (lf 1925227) (lf 1098986074036666436) (lf 1925227) (lf 1925227)) (node (lf 3342663) (lf 107763280150566) (lf 3342663) (lf 3342663))) (node (node (lf 86441664369572614215221262) (lf 783712100156669976) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1663051) (lf 8265105217603160948794) (lf 1663051) (lf 1663051)) (node (lf 16980549813) (lf 9002839845076273135624) (lf 16980549813) (lf 16980549813)) (node (lf 10939293736) (lf 7305793459875714990136) (lf 10939293736) (lf 10939293736))))) (node (node (node (node (lf 1335431) (lf 927831143100301328) (lf 8117513249515194957880) (lf 1335431)) (node (lf 6509830173) (lf 7516520472) (lf 6509830173) (lf 6509830173)) (node (lf 121509793849541) (lf 9298167925027583557696) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007225) (lf 1098953083654373384) (lf 2007225) (lf 2007225))) (node (node (lf 9597722763) (lf 13691805736) (lf 7969939306820854759498) (lf 9597722763)) (node (lf 1941675) (lf 963856087935942684) (lf 1941675) (lf 1941675)) (node (lf 1761367) (lf 945860934504169484) (lf 1761367) (lf 1761367)) (node (lf 1958079) (lf 7969795161945964691476) (lf 1958079) (lf 1958079))) (node (node (lf 1543675923) (lf 927847087293972544) (lf 1543675923) (lf 1543675923)) (node (lf 134702322573477) (lf 100063074762792) (lf 134702322573477) (lf 134702322573477)) (node (lf 1135030266232520860) (lf 1099000916571226162) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3309863) (lf 828752496758816804) (lf 3309863) (lf 3309863))) (node (node (lf 3959644171) (lf 981863889644093456) (lf 3959644171) (lf 3959644171)) (node (lf 516151) (lf 927853685504589876) (lf 516151) (lf 516151)) (node (lf 16980484331) (lf 990907373118521426) (lf 16980484331) (lf 16980484331)) (node (lf 3490139) (lf 8117540261217354580006) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2483200005) (lf 105564055535640) (lf 134153572876356) (lf 2483200005)) (node (lf 319523) (lf 1008905279020367896) (lf 319523) (lf 319523)) (node (lf 100949364644900102929465358) (lf 8265123242996786741326) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980598971) (lf 91268860657676) (lf 16980598971) (lf 16980598971))) (node (node (lf 9731940491) (lf 878304193596047406) (lf 9003074076237361938520) (lf 9731940491)) (node (lf 16040452267) (lf 810733702350274588) (lf 16040452267) (lf 16040452267)) (node (lf 5973401625) (lf 14966489108) (lf 5973401625) (lf 5973401625)) (node (lf 3187075) (lf 129752305074196) (lf 3187075) (lf 3187075))) (node (node (lf 1220629) (lf 13691805808) (lf 1220629) (lf 1220629)) (node (lf 65424633258007) (lf 119860458373160) (lf 65424633258007) (lf 65424633258007)) (node (lf 106390194929471084095537232) (lf 1062972119954849848) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3326259) (lf 7969876235535350530084) (lf 3326259) (lf 3326259))) (node (node (lf 51129237020685) (lf 9297969740255699828752) (lf 51129237020685) (lf 51129237020685)) (node (lf 614467) (lf 9298167918430513791028) (lf 614467) (lf 614467)) (node (lf 1657386792662171728) (lf 7748299118475156291592) (lf 1657386792662171728) (lf 1657386792662171728)) (node (lf 3244397) (lf 882798990822244394) (lf 3244397) (lf 3244397)))) (node (node (node (lf 4764803079) (lf 783715955829489692) (lf 129756465823826) (lf 4764803079)) (node (lf 30239724216359) (lf 112163071459352) (lf 30239724216359) (lf 30239724216359)) (node (lf 6107619411) (lf 1004384089891045384) (lf 6107619411) (lf 6107619411)) (node (lf 139105067245789) (lf 8117450174931155845132) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3154255887) (lf 981891933230809140) (lf 3154255887) (lf 3154255887)) (node (lf 92487031319406406267060242) (lf 981896879422521372) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 121510733373595) (lf 1062972117538930708) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326221) (lf 1098959680724140052) (lf 3326221) (lf 3326221))) (node (node (lf 98966516703364) (lf 1135026963804553306) (lf 98966516703364) (lf 98966516703364)) (node (lf 9076653868811560468630) (lf 138546787516456) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925283) (lf 16375513183) (lf 1925283) (lf 1925283)) (node (lf 3522881) (lf 9002983975657512042532) (lf 3522881) (lf 3522881))) (node (node (lf 990879889489084564) (lf 981896878617214992) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14430036103) (lf 9298086854736732602422) (lf 14430036103) (lf 14430036103)) (node (lf 16846315699) (lf 747672310303211528) (lf 16846315699) (lf 16846315699)) (node (lf 3375485) (lf 7969939293626715226162) (lf 3375485) (lf 3375485)))) (node (node (node (lf 22541666164741) (lf 1008913529384468508) (lf 8117513256112264724548) (lf 22541666164741)) (node (lf 1333096278779019272) (lf 113257214492696) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 7852499027) (lf 972852292678778888) (lf 7852499027) (lf 7852499027)) (node (lf 1007727) (lf 7748371182666264117268) (lf 1007727) (lf 1007727))) (node (node (lf 44531361898509) (lf 100066497790006) (lf 44531361898509) (lf 44531361898509)) (node (lf 1482805) (lf 927837185984806952) (lf 1482805) (lf 1482805)) (node (lf 8389402717) (lf 1062972118612672548) (lf 8389402717) (lf 8389402717)) (node (lf 3473693) (lf 7969741127546529169444) (lf 3473693) (lf 3473693))) (node (node (lf 31337759285257) (lf 1008885487810838544) (lf 31337759285257) (lf 31337759285257)) (node (lf 105565532897460) (lf 918834391621746740) (lf 105565532897460) (lf 105565532897460)) (node (lf 16040960235) (lf 1004421477447696454) (lf 16040960235) (lf 16040960235)) (node (lf 3293515) (lf 118758396592166) (lf 3293515) (lf 3293515))) (node (node (lf 1564833) (lf 112160655245336) (lf 1564833) (lf 1564833)) (node (lf 12175328519691862294538) (lf 1008918479602712640) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7986798679) (lf 9127460872) (lf 7986798679) (lf 7986798679)) (node (lf 123156241842243) (lf 7969876246530466807864) (lf 123156241842243) (lf 123156241842243)))))))
set_option maxRecDepth 524288 in
private def p33615 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14c42a545498a6215222a7c5310a9d47f61e291fca37b0f248de519b848a466a886c5352219079612581e4a2370e9c88d434d848e0d32905c05321e1482602291c302a9481e0c592058f521bc63ec86f0a407036408d47078e0e07da391c7d90e451d163ec87449e43120c7905201851a0e42748c1a903b53a367468e90a3ff456439051fd80e60f8231cc24b0c7e18e417e51fb81ea03c401651f9804245228fbc5290d5e150a8fac6af098614040a491e122aa47ba8f9d1f308f2124c2478ec4a3e747cc24384831d8d47ce770849b20f93e261ba836913f511be1e4846e9d133a247c5849b1d1d3a26249848f1d113a368f98e8d09363e228f9c48709063a228f8c501239d47be10e91ed832e07128f5c48720fd47a610f87b123cf0714381c7610e05473e11591cea3cb068c31b845f09a9478e31f83929cff39fc79e8e7b09023d022a3c5290a8d4786294821f0a02150a8efcc1308be30628eecdb91b5e06fc70251db80ce47660228090a3af3b34844847b21054756778908b090a42ea237c5e108dd474e0d380c303b53a467488f9d090a3e428e8cec120c2121481f446f827611ba8e7c5290d5e150c89d83b2a39b0f1c2c78564a227013c8894395874a0e52398c7530e610f4620f83d0a39701541e851c9826211c28e3c019004202428e2c04502ae470e00e8090a383470423e84751e7d47067ab84891e7946fe0338272a37b14cc29a846aa3770a341c942dd84860b728dcc3c9026211ba8dbc63f0729388e8db8e2308f6389a8dbc48d0902388273fd1b71cfe11f474151b7892e12147ac43b98d6a0ee28dac3c908dd1b4e3d186d2a3671ac48a691770aca15fc335426f848e09ba87ac0df073e16b43558459227e170c399d0f50e6546c606f82b8872f0e941cb51af874a18fc1cb51ad835207828d4d1a5235146ae2da8564a353090404b828aa34f15ec120809722f60a2c8d2d0ef0dad468e0288154a3431a9432b50ed877e15f4876919ca33f0e942e985d707254676120809d05151da63d18768a337015412d4e2b9c4638ac2418e10a333466424c84811c49466671184871c55465e0a781c4a32b0e8c35d82370771464e35d854ea3231ad4337518f88b21aac8c6c5ad23171eac8c4c7cf0f9a170a8c3c5ad0742037c15b51858fc21f8c3e451838d520ec28c0c5290d5611642a2467381aa032c061867300d600b28b6c245065245b28bfc3bb0ad20f328bec10513c145ee04b9124a2f343bc3875177a29a1ac43505175878a14dc29a83e08aa31aec2a851738c3218943505171813a0a2239dc7db0e7545be122832322db014412d45518a6208dc2a8508d81de046a77cd08d04f609e477c508d9eda09dc78c4f439e8615bc2b5908c9e873d0c2b38f44a0f345b483c856d216545b62b3856920f545ae2b285f10b4945a609d847286870e7c1a147658d9e1d92860c39b2181459e01b83cca2cb0f1403680f907c13e9612082431f4909c61238073058609c28b1c02d21ca0bc41ad5161814a105a8afc1ab034e105a8aec45908a6276a8adc75522b31fac399515783fe084408d51558f4e454e3f186faa2a3170c8a7d0f50f05453631d86390ac9452e2c385b8a293091c13850e1848e43828a3c58b0832105401286410ac945161d183b8a287066426b51418b5a170a89fc5ad04be0ae2226c53701f2113289ec529045643042a2913b8eba1eb63d787aca2730e7c1b490c0a26f18dc0d18388a26b14cc1d286490d4107962f0813b05f1078e0f181f903c9448e2ac91230b3544ce1ba836d179544c62b9806107b144be13b912d84a61f7604287118e221b3e3ee86cea2571efc38951298f221fac37651278ca2166a892c031020a02da891c7bd0fb61eca12bc23d0076095a890c57b0b31447e1e6859b223b1d9c3dfc7d70f7d445e0dc81568e53445c394511b8c1e05d41ad5119847a095a3bcc779222f1f6c3b1511583b2055a889c42b07a144462ef864905f5443e2b7831304ad443630781750969442e3bc87db0dad4426308861b0d41057e0df80bc82b3057c00a8158a20f14c42a851058c2e188c35050ff878e43fa1a6c34d00de09ca881d0fb02a944062bc859aa1ff163c0568418a1fb15942dc85d30d4143ee096812b042911362db844ca19314dc2db84508ce707340e980c3042a04ac86446718ce21a1c33950c9848e035c01681cd03a6432286bc24b0642435a87cc537089943de38f87758f461dd287ac7eb0f8d1db63ed87788d7f1afc3b650f3825e056a878c3c307a143be3ed87288f1b008c0ae477b8d861dea364c6c90f191dbe21483d08e7b1b2439e46c38d861dba876c3fd21d71b34397477f8d4a170a395c12f02b91b36366877e8e3b1c743ee872a8e371f6c38d472d8fae1cb2874c7ab0dcf1f3c37350e782de05cc01650e582e205b401650e38c7a06ac27550e180e609ca86fc7490fd61f7a1d9c39b0765437605382bd0531436e18d812f05f1436686c847509123ff286ccfff08fa407286bc12f0bae0be286ac1fb04060782869c1a70356106a868c1fd040a0782866c49508fa408a129c23d04a5432e86690caa19f3fac7e883011e5d43368668f3906023f62866c305061e3c3a49cc4cf1271432e78b8fc706123fd2864c06f0429430e02790c2a18f012c0ae50c588ee122477150c388460f42860c22b0761) (ReplayFast.packedGroup 6 0x4a62399c5ad227e1ccc2e052bb834a069c01652b983560782329c4d508f2194a95bc5d523714ad610a8351058d4ace0d491aea5631a24348866ea55f1b7c3e152ad81aa168c0f191ad03c219bc33881a70c7645b414c82aaa55746348c052a98c161a82953c5b1087d4a9632183950bb7176c35052a3807a02ea950c58d05314a7e3238396a53b1af43879118a537140c3538460a53318cc1c552978d520ecc32c92958f8a1d5a949c13f030d4a460d59252a47308ac91c5227a44e1702947c547240a063a909c6ab24264602946c3f7087d4a2e3598513245d4a2637886e4a50f1c643b55285a1d2151a941d1590dc14a061488590a4ff488c0c7527da1ca0d7293dc21d0a0649c293cc64909dd49de06480bf005949d629284eca4e7180c0b584a8a24f18cc0cb839d0a061a9c10f85290f4a1e9c3a491530f8a0e2c1c481c5038e196432b9127012e15ec2e581210b321ef4877873b0f660a2416e86010b5e1ed2938c459247148de2d59236a4df0fdc21a526d8f2e1be2935d1530e0d49a632c92678e061f9a932c1a309ad498e0339148a4c305a40c7525f8d520eca92ec1ab09d9496e2d5843ea4b3081408d5257833213f492ac63109ad494e20084eca4a315ac12b912b0b35455610f9154a49f1014057524d88021132925c2310a2a153a924c1b50c9213b2923c3db089549160a481c4a4870f6c2278697096d19e60c485c58dee1e822dfc5c50cf216fa920c21d247f1ab41d9523d8dd21d72912c517244948ee35783b2a2ab46048aa81c6a4731abc1d9913b08c148de070843ea46b1aac919c5ab244e170a918c75f0fa548be11a854ea45b011c12d522ba2a61bba914c3750759489e90e8546a44b08c42a752238dea1d72910c1990c62487e22f84d4a43b1eb43e847838f061b8290dc5b1057148660869217a2c6170a90ac63109a9484e32c92118f8a1e9a907d181240343a408651e5819a07728ebc231220d46ee3b4870a8e631cc438651b180a2096a8c9c4390866100428f518382d2062a8b8c6cb0f49459e031806504291ede0fb87b6a2c71bac3e9514787b612da3d1c6310f45450e070810ca27b1a9c28185428ea31d443d851398276178417d512f802200740ae51278cae159c32c4673809619ca88fc3a722c5443e1dd911ea1db00d489747f1a3e6475a0afc03902bd1fbe2b391268fdb0e6c89e47eb874a48023f4c52b23c91f8e04e90ec87a30f1c1e847e1874246c23edc3a923751f6629891928faf091c8a647d58736460a3e7c3bb22cd1ebe2be91708f4714ac8a1479f807e443a3b0c6af227115161e3914684a308f412842b787420ada145c24105150a26120828888c314a42a243d9877a0f621a2c39f068909a611f826884cf08fc13342b987420ae21fec3bf07f90d061cf8340856b0e8415a4255847a095216fc24305bd0ec61cd83b0875f0e6c1d743ad87360eb21e6c3bb07990f561de83d487af0ef41eb43c187821182269c52b09a5135e29584d6887f14bc21f44d18a561342384c7610e111d7e3b0875e8ea31d843a847478ec21d1a39cc7610e711bde3b086f68dd71d8437541f78f5e07da380c7af0e011e1e3d787868ea71ebc3cf46e98f5e1ba237ac7af0de91c663a987188dbf1d4c36f46d58ea61b5239fc7530e7d003e3d1800e8dbb1e8c36e47cd8f9e1f323c2c7cf0f091cd63e787348e4b1f3c392478f8fb21e3a3a0c7d90e811e563ec87948f8b1f8c3f047998fc61e623a5c7e30e951ed63f587b48d971fac36547978fd61e5a3c8c7eb0f211e0e3f587828e931fac3a447438fd61d0a3ddc7c50fa91df63eb877c8db71f5c36d47b38fb61eca35ec7db0d791a163f686848f731fc434247b78fde1a123dac7e90d0915d63dd85748ab31ed42ac47b38f661562386c7b90ab11c2e3db855883ef1c2c0fb47098e1a07da382c70903ed1b2e38281f6801f1b2c00746c78d8e003a362c6c5001d1b06360800e8d7b1af400746fb843e14a42a287a70fc61bec0cb81c50fc218cc32b87a50fd61d241858389873a0e221c5c39d0715135629584d4894714b425144a78a5a129a252c52d094912a629684a8888314bc22043fb877e0fea1ffc3bf07fd0fe61df83f88a8714a42a1453f8a5214fa2a0c5290a81431624890c48edf0f0c3b751f7845647da8f1c3a523c50ee61d183b8a37f091c8df51138786444a8e5c3c32395473612491cca36f0e948db51c9879247228c0c2292301483635790c0a33b15f48ce515f878e457a8b0c3c722c145a62f0916884af15ac12b51118496444289bc39d226d44c61de9130a1c7144487142c787520b1a12dc24504b5114629b8450a1870f1c86144e78a66139a20ec3c70839105e1e38416882b0f1c20a50db8496436a225c5370895112629b8448889f14dc2274359874e0d621aec3a706b90d7e1d3835e88d70f242354399874a0e621c9c3a507250e461d2839084e7091c13950dd8492437217ac24b05e90be612582f888e70f24239446d879211b2136c24704d912e629a84b8896f14d425b44b58a6a12d21abc3a706ad0d6e1d3835a85fb092c17e42f784960bda17dc24b05f50a66124829887c30f141f04419878e106220dc3c7083511c61e48470896314d425844b38a6a12ca2a6c5310a9913be29984ee89d714cc27544e98a6613a2276c53309d9434e1e390d28a97)) (q (ReplayFast.packedGroup 6 0x4fee2eb82faa7eb107c9fa53f98c9a147a9fbc105087a25e29fac5330a6e105c00990f0a7e7114c53a53f18a6a14cc8b44a8d8d2a1a34545c5f70cd9280e50193f11516140c54653f189ee13f454853ef8a6214d429b8a79150a114c54353ed843e4cb68c58460a1831abc86080e70b624cb29f5c6db0da14fa635685ab044e115c9f3d3dd07614f963558459231646029f1c0b727c31b6c36253df8d5a0eba9eed1890eb54f6e94a8656a7b34e7c04553d788ee4f4c65153d5868e0dfa9e9c5350a664f2a8d1c12f23454f462418ca2a79f32b465191bd8baa46f29e6c1db0a394f2e098846ca2d30f248b453c98a6614dc9e3c58308294e66353865c941319240da83969407280c5048a04a4b307e492c4dc98d6e48ba6dacdb506120c2c6d94db59b6a0c4c6e45385813215e49cc52bf8c7a139a88ac5830831368e30384b09b3b08f43cf4d97857645226bbc099016d35ce28d81ab0a4935a60d584ee9ab702642bc83fc9a9f0d1c1394d158c7e19aa25cc60f097134362b8804104a533862b880412231326610e92be992f33b464c8d43192e338414e8d0c99c332f424d8d5d0922354c6708d5b008215c468a830722321c4c3df857b0b3619346a786210655353e24d8d5d090a353c6abc5d50bf1338665e8ce1090a125c24d8d4f1aae4de46ae4ce18656187c1994cd78af6166a667c3610659327e153866a8e371c6c1334c999932350c64f849b270a12442428d970c3a368a655c0150046035a64fd385199e327c9c28ccf08ee187466b4c9f8906338264cd385074e435c0978c9f193235a40258d7708fe44546b94c9f874e435c9c28d9d193e120c6554d9da70a0e9c86b812f1b3936ae02591149b3b012c6d5804b0906125488a8d9c9b57368c23e91151b554f161d483a305a11fbe2bd87eea25744ac2cc53c3819e0b429e0c77b07f94efe1d493bd87464eee8ab82d0a77317548da5361830a4d829dbc5d50ac91dd62ad82988e171dd438547298e520f329dac12f05f94dc626c846a96034dc458053b38022056a9d8c05f010d1da60208768a75f004400e815a8ed31da412a53ad85ea007413653ab812e02da9d4c6bf0ec61f3a943d28707994e9e2c780ad05314e962bd87b29a074e6c68153a38afa0ff29d0c01121e14e7e3888252a73b14bc07381f6a7370e9c1d4826ea7331c3c38b87130eda1b743df83fd016e115c2cc53978ae201049cad1190ed31c5c3b483cca7274af40e25391830a021a9c7c099271b1c5c36e80baa71702742be83fea713026405d5387885a43c29c2c3a5074e4e0e09d85e105f91eee2c185a48e2b013c87845ef8e2a1eec2f753818e2e1b7405b537f8bae0bda9bec09701754dee36d8712a6f3175433385f8a6ef04c40ad5375802a096a9b9c5d523914dc69b8836906da28d29b8ca0d06d62c129b7c3a707460dfa9b6c1fd040a4c5a9b5c7430ea94a1e94382528bb7177c2ed53698c6619629b3cea720360c4c78f5365840613ba953c0e7254d4c6e11480e12636151a9b1c0cd045a07829b0c03504f615bc187935f810e1c4412a535d836a1924275530f8d4e4c3a9adc6b70c514d6607480eb00594d5e35b9350a5971acc965523da47a0ec29aac1970c660e223ecc2370fb14d4e35384f508c14d46118854ca69f08d4883522584521154912534d8c0605ac1a2534b8a06071a9a4c7190e194d1e872802d05c60d6a25cc17509714a3e112928e941313d45045345844a063a09ac139026a08529a1ca770a0627fa9a0c04502ad2f5e0b3816917ad468631884f923414cfe11186a906e20ec299ec3a50352085299dc1a9072d4ce60d5840709d94cde27f84c3239d4cd62db80f9089d493e079924ea66705dc10a533185fe4c54865532f80a6056a1c5c38b0e971d2c3ab532da2b60ada91dc22b247546de0d491b6a657089c8c386ad22b21d541d852ab8d4a116427f92aaa6531164355850125554c9e874810a82cb06a40b25325851a0e5a8b8c529098205a48b885468e0b1c143788186a63b4c740d782f4a6470174134531d83ca4c7417b5321828e08640e2531f8c62196297fd2ff0389444617d91110bc213aa98ec5df09d54c6e21f87858f0a1eaa98cc25d05a60d7a98bc0d503b54c4627f822526211d1e0b58746a62b04bc17a531382ea12da988c4c3261f150c908d2110cad1d1e296839d0c060b541a187470f714c361e483c709d14c2e20481b309d94c162009304a61317b40a78ef0a60f1c243c447838f060432982c6870d1613b4981c20521f14c0693381c6a5ff1c043a75269832e18cc93481c6a5fb1bc438252fba4ce195a37dc5030df54be60cc84d4a5ef081427646d98e4609fa361c6c30db14bd605b92f38dbe1daa978c00f0e5d4bb60f190d103c24bb408d52ef898647da976c045011a4aea975c04502b54ba632392e7852a0e5a952c3a525494b96022916700594b8e8338ebb093640e2970d16701214b7e9088542a5bb38147c082771e694b6e37887590761494e31e9252a5b30f7422552d79c0e3e0c13b8f36a5ab0114969d0fb02b54b460d5850b03c14b3e0b492cd88be1292965c5130a9d4b260a481c2a58f1e643d352c588be1342961c2212583020408652bf8766071c95ec7010eb94896070810a8e7b1acc91246c7890e062a0b2c28d235d058e0b2816305ba1cf43635299832e) (ReplayFast.packedGroup 6 0x55362fa82e50659552e34f869d026652b2aa4c293015d551e35683b0aa6302a4a98554585aa2f62aa1c55f0b7154ee1e2953aaa833cbc7e8830920b554fe09881568683059c1a04b8b972a2e2c3f48b96aa7b175c17c553b878e540ca9cc0ef089503ae0758074aa6f017c896c035225954d601a87dd04a154ce115821f044a27f2a98c589053154be0bf8ed8aa5b30741128a68aa573fd4751830b1f8d54a656c84f71835537ea7594deaa4f299c10c8ad4aa2715ac9ec41cbaa264af40e5552598022ffc2298bfa8ecb15a43b25523843a544c95e81c08143161c20c409f8142027c10a5521940a053c51f551f84060d6aa8ec17529d20d7aa8dc02302ad5466a748332a1bf437c9b4551780ca05daa7cc50129f15456125835ea8071a9ca015513843a0ec2a88ca090a39543e2ad85b8a9430864a5083b0aa1b052411185050faa52863ac875d0de21c04a50550b83f612d2a84c1972739541e1ad835902e24522a7fc6930d2e0bbca7f835ea9af1414a6b550582ce481aa81c55d0b71465e0cb9196aa03132c9a75403844a130c0a584ff280553fe1018398a9fb0b841ca54fb848e092c1ac54f98432150c3d487a70de2454ca50d4a1031553de34f869d039e054c9ac8214a9eb1414a79d355032e4bfaa78c2e90729481628081490a8248140c44ee59dca11dc765522f8a2a48baa77c69f0d3a43ec0ab542786e2088c0a39426a9db012c0ab54eb87920f1425854e984960f242f08564a9cf0f2c21954e585ca0d6a78ac30b1e29481e26182250292481c8f054e38d161a5c2f983790c51538631b81a309a9537e87384b6a9bb0b4c2f154bd896e52f425854db8296052455454d3844a059ca6954d98c620664a6bc65724cf499c0e252dfa5be4da2a6ac14903914976288925ca7c34f8405d522ba456061aa69d2070a815346170911aa99f05d41af54cd82d6129aa65c14902962afa8f4d1e908c1522e1128221134136d66da948aa9931a9c27f8542a98f117c25354c5845a517aa61c50323ed53062298225244d52fe2629312a97b05bc23854bb82ce4a3a367c20306bd1b0636786c0a973488c42454b78d56151aa5ac6ab0a7d52ce87d8176a9631a7c34e869706be0e3410a52278d56489a9ecc03527b152be1ed85b8a95b04dc10a5485a90a1c3aa55c1b5035a11c2a54c17506b91c6e38d870ea50f010494354a783f612daa52c21d0fa9528e3cc87569bd3051c0c34db5849a36d46e383071bd107260e481e7039552860f781c4a93f065400746fb8d4e1beaa4ec4ef0a3d2ebe5d789bd08aa2ef24cec9a3133a526e22989a0a93301bc1395497943e2cdc1b58b1ea92b44e41af5493943e130c5ad54918a1a19a2a47c0732291523602e8764a91736d46ec54899816115460e4be382d2059c5f15459828e516238ec06700ca0d7a133c71d04cd521e09782f8817b04d423940b9817a000c05c548582461af2a41c31b03b51d9601b80850eca1f3aa40c22d03b519ce1238672a2e308948b8511f8ac2447a887c569221d51ce3059472a89713cca25547f807a0f3298dc45526354d2e10f934aa6231a9c98853098a0a4c22a29c22928a551f601d8252a8f715a4880539d87424e72938c22924e1488627d9220a4530884914513f874244faa3cc57128f14ce62879338a4bf087492f52d184624b4294dc21f2535494e2869252a523143c94847af84821eba871c53321c551e602083cca8ef025c2bd8288a8eb136420d54738ac61584873802d07be12da977c4f325dd4bb611692eca8e31014079844aa627183c98952138a06484aa37c28d141151b60d584eaa8d7080c0fd81dca8d3161c20e54678afe1592036c06d0429519611680eb0429518e1bc826ea8c3176c17d545f8a6e03bc10a48498446062a423c84710921592a2ec21d044e088c4b5545ba8b6053c0a48a34a8b727f40a58ab2a8b3117c27d8ee2862b0b5418a54578b564f72a2ac5b30ac94c162838401260a153c0fc81fd09da1a4c87c545381be116499391808fdb1abc3f6444181c2115c2d584408d7708dc35d854ca8a308b4066908ca89f08bc8a2544d8b564f92a21c47b09261244a218d78a79f323c23d8493279d512e25e87e9258e1502a24c21f03894f4636b80b6993b4f4464e54478f621d7c9064d139b1e4ffc68954458b960b72673c3130616339aa21d1bd1ad950de02194368f3f08f43cf91790f5d510600e8272a87f076c28f543d8cd6147a9e6c5350a6e4f32a1dca1d097a2862a1cc325245950de033942ea86b0c6c879539fa73e021aa19c31b025e50c6025815aa85f0454048542d9a4a0c0468b535f80ba4d7aa15c31d04b550a61b89427a5b6062a876c05d21d950963b594238dbe4eaaa10c0b10555507e21e9406a5e74bcc05d541d808a470c0ad53f983724fe2a0dc35d05f14f3667291fd19e547de11586af076244ec8fb53078a6208041048533279910fe983843ea5fb4bf40c4541988aa038411492850219505e9e98d6ca82b14d429b8d0923fa35faa09c12f05f550461848d16a81f14c429984fb0a0230caa06d21d0b81502e2eb812f06420bea9e4c42527915026889853104020824299920b279945862139160a80f01842b983d6a70f013c9c351758a6a14cc236801d22e950163be8d5aa807481c2a154018852482a9ffc5330a6e4ff6056858f0839))) (q (q (ReplayFast.packedGroup 6 0x5dc09f84b108ba134cae6853d0de61fb436c46f396f62f9c12f8f9b091e3e1a29ec5bf0f961f1c378872322b209fc29e86f326d6061c5b58bcf03d644fa379ca4704be289a29ec7ed2b9d134e37b84d30a7a307436cc4c314d114f629e8b7b17ce2a3c12f8223030e09fc39286f28a7b14f490687590de21c8c0c3827f1462097c52844d397f23e245b58c1717e22f3c0d184d304be1b643cd4f898986297a5fcd5c90a7a573a37bd493165a572429e8223143917162bf8f88831b1a4c64f868b0d3a0de41f58a8b09e2168c0469333269e15fc2c9836100ee1a7c2d38697059654ec2dc80ef2a720fdc2fa822d0196520c28890d3042a4b7ca40816102ee04fc258845d2b52063437b91f717f2314454781a309a6171442446f7aa5a30645f98a692ba2063a0c6c6f72b9e299c60b8bf1031a57460d185c509a5573eae4957f03d6088c3e38a2f149e456489f46f7a3ee1aac52f85bd044a1bdc0c755a9aba22d6c50e8b35044657222fac667193e023cad485a3193e023c04695cf0be957a61ed931295171a2c3498a8aabcf1fc48f9849108ee3b9aaf2c48b091241eaaecc22314e5555e024876ea9ef488c1d641b78156138c0db47698ae21da2999c4cb0bee327c152811902260fa4047808d0d261a2c2d182cb0cda54ec999831b2aae474ca7b844b2b9f103c28e54f78d260a7c64f82cb2a76023c08c808d02260a94345866d2666555ca77954b2a1e0de417e54ef83620e5a999c69f0d3a0ccc87d94ef09920de40e79332a96b0874a504c9f993e1a2c9a784cb193d5036355940d29694dae11295d4993f327caec51b381ce44fa7c4c2cb0b71327e34b8f890976569c1bc83610b4615fc2c991b3059e327c2d39573059653dc2dc9527228e573c9b58a672bbb12fc608536bab922f9c5bd8c4d04be4d349b583acab935724aa355cfab9e297c2608bfcab9f169c906875b0f9a55fc261954d897a2a1a7c4c6930d1617dc33684f10b4646cc1678c9f054a0b2ca9d95dd06c20cb4a7b824b28ce55347c495cf2bc32f3c1b68a669f133e24af055e397a20db453455e1a266297a7c4d1f11f11577616582a523665774ad3837904de577e7bf8e0304ee3ccaaeec2cb2a760a942fb91b30c4e0cb412594672a9a09bcaedcf6b2b8b37ac13b8f168e6315f439887aeab7f0a9433551b38d261a2cae982a523665762a50d5c52a8d46ce2d185932b7e0b3c34f86930d3a1a2c34b82cb2a7617dcad3832d0cda132412584f1294246ccaa68b18abb31a2c34995d2ab7f0d841678c9f0d261a2c2d386970c3e19ac33685930afe168c2788627059616e4ab994f7228e549cadf95b72ba156fe59a957716b552861678c9f29ee549c2d394a1292656dcadf55d7897e2d42aeac6ab281a1182ae9c5f70cd552861678c9f29ee574459a8aa316b6287435694a0aba347dc59655cbab962d0aae7c37506d2473c5274b19942a2cb41b58b18a9430524a5055cd965a1fb45a055cb9682114c59d5543a2f64694a3b550382d21292a7bc22d2ae6496408d908d2902078407695032a8653daae4d2312afd571e91f95c5a462562a9d1c09d2745570e23d848d21755706249848b08f23b8aadfd5771669389624a847d1c4956f62798aa0ab7709ec13b8f749e0709e478155b988ee3d6aadbcb3d09822852adacea51d5e120c7544c9f8bee1a4c3458c9eab670cd4ac3832cab630cd41a383328e2300d40418711223156be1619148ab5b12bc2774dc79b8e126c24290229b8f40142438ffc9b7756b46dd8dbf0906371aad6d5ad0936121471255ad9c26121c706425584ee0952ad5c04b2a7d569613b95a4ab5300a41258157066537ce6f98f2304ee3dc2996c6ab2659386670c8f5104ee3e5a7b7cf6f1bbf56a46ef8dd0ab5309e413d8efa9edf3dbc78f82771bdd377e13a8dde84ab017412a55a580ba5692ad3c68b0d2e55eaad2c56b04a91f76740817f1e45095601a87dd04a9452e221914aab4711dc2478e24aaaf092caab55558bc25552ad0c5691e853e4e02f805d1f25567e34b94eb0962118c8d5556f8b1216e2a93d56f2a4d5676349868b0cdd566e355918aa7bb1ab49ee9240ab33065c64c54f782a253daa99c63709ad549ea999526ab2f130c4ff5595826a11b2ac9c22b2b23088c426558f9dc6120c764558d833213dca2452878ae24a1aac5c6ad0b814876a5a921d0b7d56261118188ab0f04bc0ab558584324b22ac1c22b0d5e151c89d923aab031e54252557f8d5a16f2abec1811d4555ee2fb8628aaf3100422555778d5a16f4abad231247d55ce0fd820b023555c61e283c307e955bea998223043a2812ab6c0cf086555ae146933aaad318cc0cb9266aacf18c40cc84fd09a9499e9338658aacb0bf419945f58d261a5c01694670bea0bac19981310bc51d4694d87512531558e0d79274862b1d0418a55318d3e1a742c482992a62029c10a55618eae1f149b4426980c209a2922c5052489437e86f92988397051c0e5555f844608644c5555d8afe1692aadc4f515a53f1e7518fc7060e3c5aa4fc22b0a8d1c7ea4f871eaab3168c8c85557aa9600b224ec14b0bda1272aaac13b08e1547e349869705c2547c1ca54a7a94e441aaa9c459180155460fc854eaa9f005c01280d6aa5f3864a979014a5bf05440ed47d38a064b7a37bc6f70fa5520e0d494830729) (ReplayFast.packedGroup 6 0x35ea93cc22d211935ee29585290a5a3124303962f09612bb61e0852b0a5a35ec93c8aed18954bdea7786072a1549e630383c112ae12d40fd94eea2fb4af41d84d9fabda15926bdc3c112ae1acc2a491070a2607ecb228d638c0e12d24abc3c10a5614b44ab8d631af6312c35985491857144c6154d7b8782255c6b18aed8d6e2a0e2a8852d0a56303c8eb8aed1506454c3ab925e950714ac2968a8303e607b49224d638782255c2a8852f0a5607cc0f68d4507b612b460394ef0d6e4d6c118854914f60d8457384f102925822611c51318453516a7781fb0e8d2fe6297852b18452f9635b934e96f307f4a7749578a5214ac1e08d5f186614a4295852f187e58bc99a8b790a5a31249898be512ae0f24a388bf921ce05cc1e7826d07ea01145aa8d1984be3a225fcd1470d2e182c22484030ac90f06295852d0a52132c1e084c91891173e2e796431ad5173e241961e87830f042e78bf907ce3376224844b0d2608142774bf98b9e0f041f384490782173c1f38ca90792132c2948bf90a1a3194231893b28a93196296852919ba32a25fcc3c90b9e132c1e08d5f0a5a14a4264894f189e51542f68bb507ce14b4294844d2a72112c4f5820b01ee14a42968a8516ee189c1f98bf916a245245f0808104be3192683cc4f19bb14346164ca98892112c34992f69937139c27486932605316606684308eef4e1412b4773836a49e22e4c50d1849138e1be914489571904322856487831ddc26383ed078e1ddc2e483c11abe35146838c9b0a5e14a42e48c250a5630cc207893b0eee0f041e38d5f0a4e12ac23284e308c651543b98495089e337462c8ca903fa03bc8be92e51909341e2978529184a14ac619893b193612ac23284632c761dcc24a804b19b9326e24184951b3d1dde2e4852d0a52132c61646c981022d422e7c4c90b9d172629685290a5e1b2420084c90b911dce24d84991ae91b56077844e8d93132436a43c189920f0436486d58a5614b429484cb18911b26297852d0a52141c2008c3c878313241e085cf8a5e14b429485c9899630f21e0cd5f2c8e13641f983ed07ce14bc29683c11ad631ec6bd856d0b9d0f066af964709b20f9c99a840d07e60fb41e3852b0a5a17246b196490eee1dcc36a86c90782120c2438005001204740948c6d1982346464d808504960fcc63685652766189c68382791a4d326e1fb80fb020a326a9d9c26f22920b949d94d638906358ab24c52f0a5a0f5402f848318d9591e26496458a5614b4615564389363342b20c0170052055aa8dc0132a3558fe3058564ac470aeca474d658596523a64dcd6b1aca326c0529622ac7b497421940038a5e14ac001563ba8aa112422780a501ee00b2b1cc6b70a9158de2c0858309cd317663f849318b958d666e84931b4d58ce245849919b158c601e961d0ef20f32b17c52f0a5614b42948c4907b630fab16c6b3269d58ae00e8156ac531ef48805625823a055ab11d6252c46035ab13c01301210fee1ed83f480071dc435f877d0ec60fec00183ccac3b14bc295961cac4b0764b0f56238096587ab10c0671b2d587e2438cc0ac3b02641fd53a98d6e492a2e7c05f27520f5204dd0ef01360a2c0cd86bc85bb173c16e555f8a32557ab0dc57907fd58661f2841f2a71585e2d5850108a64fb2b0ac6ab08c154060739500ac27116422b8bac8e63090439856118be25152788c3a70c121a8273dce7b06260c2474c4e7b9cf60c2c78852ff832e4bfc94c560f8bba1764350560d88fe3cf27acc4831eb13a0e24a849b1d0517462e985d10d41486e0a8815323f5484635384ff0bda18cc908853e9a7b039c90d4d399a7a34e410a560b829212fc0c59129a252129ab04c1c522a61d5c1d656078c0a1592911c375244558162cf8564ac071ae41be944eac0316ac22b85c0a47b089c91e501da03a40a42418ffeabff089c07086ad0b56115c90c55fd8c0e57ee1ed91470416113aafccd772216356aafbc227010248f691e810ca44702049a29223241957d69119546abdf1aacaf746698d6219a2af9c3db266957c62d580e1243157be11484590a8d57b6012841aabd73f3481483091e45574e12f83448e8f181c25b408b88d213ba044c3630e8d000604580010111574635b84cb0a91573e2c1841cab9b091c16355bd8a2a4d5aad5d02d08f2407aad4c227076554062d892a72a020ae2ad0d23d0215566e2ea846aaabf168c338553b83fa0814065948125be054c9ac552d8b161052a8ec3e7089d52560ba9313221a523ca4a55018f0e1cdaa77c6b7220d53962c09172a7db1aac9f654a99ae65204292548388521692a12c3c50ac94dae1ba8369149d4ce635586a718414cce5aa8b5d09fa2a8a95ac5012b791b0e36180b8a55b15a4a3f4293852653ba92ec1d92b55468e2c995a09f130884aaf4c9f863a468a5fcc60d29c92dee2b5947c95171adca8047ed8c7a49723e5c60f29511cce3229338887f14bc21f46f787421cca379c3a92569058e0b381628d3b146495645c5ab3652da0c6c18d0b8a327a2fad425079917161f995a6831b1a4c345818d2ba514f6391875889a75474886418d859e0a940c68693193e1a2c34e8379237e0fc41f58a8b0cce13c42d1808d26664d3c2bf859306c201dc34f85a70d2e17142db80ef2a7254ec1fb85f5045a032ca41851121a6085496f948102c2)) (q (ReplayFast.packedGroup 6 0x4652364c5d30baa51b21fcc1b50ee611bc1fc45cf836a0fe6324839487830fe429483c10a5a173c54245d98fce1d7c1d945cf87f20f04001852d0a52173c577852b1892253c4a88c2d09564a422e7c52d0a52179434081f303da19ec2e78bb50bee1b222e7c52d0a52173c60883a3029206e42f2868103e607b433d82ff02b21764364c577189d17662968529129e25442958c490a4e18f4b088f110d422f8430a83671971173e0a481b90a5a14a44a789510a563124340852703e607b433d85cf189e18f4b0885f7176a05641b88c571972185435043f9878214ac29684cb0a92475c1fc8a831856312a0e5c37103950fe61e0852d260a14241fc8a6f0782000c34081f303da19ec2968add0b9f17942bb43c18782082c2e4c6070992451a2bbc50525f64912206c1cf02ad0f061e083d58c3a000a1e0c00307820f5420685d508cb0f6c576440d8d2e0f6ca5e43c187820f561ed844e8783000c1ea85d50d2e53ac2d983c10ac90f5634b8d7b15d90f0634985290782080c0fd910712761004ad6844a87831a5c8a340039abe0f044ab8003081a119488381fd0aee0f54923457780060f04232910703f6255c2a485090a0e475c9a7840d0aa2357c303874726b60fac1b083e50a5e29b461489db17f62b6c59d950d0102123c63644ad8d161a24afd44658d6e000a206c0030d6e000c1e089570a92141c8eb8551081a07cc0f6852d17fa2b74537925f257a4912222c3e50895103600183c112ae1524284850707f314b461843d588ca1722001c9570782357c296852900060f542e4840d079211141ed894f08de0fe487c945508d20f6c29685290d161a5c2e4844d16ee253c1f583dd0c522d44a4784ad1d12097c5f0835f06f607ec1689277211912b6296852916ee2d442568bb529c62f8412f8d04895b14b429482ff0bda313c3f6815887f314b42948003088a0f6c4a7840d0792357c2938211088e0fe48dc85d9095a2ed42f69177189d12b61fc800301e614b4294844507b6253c20683c907ba04c40168051088e149c1088957095611bc8b9832c87f30f044ab8003081a0f2407783f9088a0f6c6af83eb0a5a14a462e86c91509111620683c90006357c1e0895707aa172422685270a5a14a41fa8ca90892112c26d86970d3e07f410580f3228e31944a78b77189e51542f68469176a4b94a718b51237e34645f0440d9abe0f044ab83d50b92000c66e8d5f0782255c1ea85c90006326c27885cf027e14b429483c507b6253c25584451ad22bbc683852d0a52253c0f6877321f22fdc34b945529ba53ca1eac40d07e20f52206cd5f0782255c001846507ca11242258697041603cc07b914700060f0c4ab852d0a52253ca2a8469005a0f3c61643f98a5a14a441289eb07b6118c20643d59abe0f044ab800308ca14b429483f91936444c90583d50aee11e42568c7a8aef000c1e0852d0a5231fc256c3e52c32041457689ea88cb100487880532c6658d426c83f987f2124c2438d9887f3336423c8cd087ab328423c8ca4800712b41f2852f0a520f044ab852d187a25144a48003192614ac2558d2f08c615942bb83f91afa31fc1ea8d8887f314bc2948949128a14b461e89571abe0f042568c93000612ac697848b07f231742328c8487f314bc29483c112ae14b461e8945129212b46498d5f0926122c2558d2f08c615942bb83e50a561dec6c68d8107ab017c1ea87710efa0fe23bdc52f0a5225244a2852d187a255c1e084ad192612ac69783e5222611946468cc51992587402f877b07a9119629685290a5e30f42328053260534be277820307ca12ca693c1af0059324e256852f0a5225244a2852d187a255c1e08d5f1a4e118c2b28c93080e4e82693c4ad07ca14bc294852d187a0f046d14c9388ca118c26c8565082600b402996332c6912b64ab83c11abe12b42e4c5c9091e122c23c8d7509b235aa2e4cd6f090612546cc84d91b4d12b629785291abe0f0400183f50a5a30f41ef85c9095a34bc62e8c93188a17b45d68b4914fa02044f38d2706f22f741398e8904be34ee1658b749a4f14bc29486290d7230241ba8d27091e34ea697c52f0a5225244a2852d187a255c2e48465095634bc00981b309da4c0e29785291982055a697c52f0a5225241e0800307ea25142968c3d12ae1724231856508ca0f7c016804b184a16842194c938a5a14a42978c3d12ae17244a2894908c615949818c248b9314bc29483c112ae14b461e8945129212ac27782031ac5000e6af83c112ae0fc42978529129225142968c3d0a4e0fac9d98003096612c42e7820303f608340b7963f09de104c97240038a5a14a42978c3d12ae357c1e083f1128a149c9898bdd2766000c022804314fa2d248df96331d120db4b1a825f09b22dd42e483a92b3e31142f491731a5e349cb188c928007255c2978529276614b461e8463129225149b2820321ce000c27684130ac94ece29785291292251425540038a5a14a42978c3d26ca357c1e0895707e24c4c23284d90b9231142f49499000633062878c24800714bc2948a7d0782357c2968ae902ae05247448cc11992331400191308b93255c29785290b914d961e0852d0a5214bc3a38c3ca607101c286859d085d1036a2a8449081a15926bdc69308864d9425a4445840a11142774aed896612c41058697089d255e57689570782) (q (ReplayFast.packedGroup 6 0x48849638542a433247490c8923261a249cb2b8a8b10354c3635b85072619595e0cc821b2cae4882b35d5391241144e1658512acd3164c49796678b56599622995d4acc7462c89d52c989824a3a935d26b259123f61e283c902ce05a447e84b912a1208e28084f3100e592441156618452489ab2fc22f0771144e1648512acbb0df48ca52bf878e0f2495f565b8b56489ab2cd29b0df6449ab2bc7a10e0659569228840aca71324a75c60729d55946b248926a9af053c2f694d6ac9f132c9d852198c0e131ca75451388a2248449785ab1036115c070851312661a9444d96512431144e8e3881b113624bc228892108ae0384b2785131255594611088408a2700ac01080270032331428983c30792382c70b847d1c35593eb2789270452043437387ab09e64602b27c3c7079218f4273850d123911462db8450ac9b24243188773124d11461e283c701f2114244dc81b1082020444d481190220204446564ba16a421424190bcaaa30f0c1e490b5210a1214774530daaa24c32b24c1ab2619432607c90c8ac8f0b8462454598982488a41ac3c9111a228c41a88a728b22172b22c37b0c120e9c1ad8359041e05c4ad786a0ac871824a83563b8bba11aab1ac1690de21e544248481094958beb178b40ac6714145705631834635aa999c37929a14ad695a93328ccb199433086a0ac5f2a6ca618b44aa9306c4aa45627a0ea42b424d8ed8ac3f3b7c24290a89cf702ac20e4c939cf6324ab0ec37106ce2c5a9dbc3c5276e358ab0cc57f0b021a82b08c4ff1689134e30784d29d3f3bb474083091d3d58261879066abf716842b255eda996281c0a78a40ab9b1a1c2f14fc1a15a3b6484c8f510f3e3f026bdcd7b1d0156d626c851ea1bf1a9c28190de96972d2c22a8b5a989b130c62655ad82de358aacfc5d508e14e460799390aac717c42b2552d89de11bc624550b88b21bea971d2e329e23ac42478ec0a9e31244249903ea9c70ea407880ab042953760b784b49a2b1ad468a54cf9ffa11e48024ef39d9a122c7644e719ce23bac2478ef29ce3124424d90be991b323473584831ce152ce19485f8a95b18241af53f3aac614829d9c0470121119e1e2816f096a119c2b253b18d66144c2a45391882243e29b2c4250f750a2601e8097016e1b5c36f90ef0ed60a242aac55507994c0e88d91fca603199c2d252fb88aa29fa97cd13922354bd65458090a30b087c27b84608f173cbc13d8dfe88b71e2c22d45bda30a16f2977c60f299d324e6498f44a5b71364aaa52a9830a4ec2946c05d2519319663291fca5230ed4168528d84f24e42941c58b09ba106a8ebc4dd2a5946de26c8470a3170c241898e96a2773b041838fd88a5f14bc57250b7a0d6126c81d452f8a0247dc53b83751689041e070852f0eb21d7437886e903ee061c0dd8106a10f065c0e350818ab617e27f0c1df2226076a7edc0d503c12bb61948aec9dcb10ac9054ea181f60b4274ec3391a713a263ae878708ae16ac070928d01c2115c3ae875b0dd21f3408596010162164c21a4e6d8a6a4aa26d3c5db05f9366622b95c69b1b0b048a4410fa36e0e5432185f8821304240f5810e9b130e7c0b387089b0329cc6bed3f314d935ee6bd8499091a3d7a6bdcf6109263d726bac203072935be354819909fa32623c1c0e10f0611026b5c461258e135a1c5d241032e0e2a6afc4cb0aa134be33e83889a4f132c8834d198c8653c2683c6b9289d255e35c89569a0b097c06f85ad0fc24a0c0864cdd8b5a336635595ef08b2462a3bbc56b0eed33466e395b49993156c17d9506998b247448c802c85bb088c96d412982520b72660ca5f17960d9c5c84cb9a9660852652c249048a0aaa650c4312b9e10e264dd55526e60cb2649c24d1cf63f6c1838ecc991b11dc2478e6c816b00ec88c937b01691dde01d8776990b411482a843d209931fe2af85a498f715742d24c6d84925732632d10d21c1317611894ee98af4c4ca4787ca98970e9c0b694ad189318241ad4c4185c60d5a618d2bb03b530ae2b5912b16f530a61d283a706360bd2611cc231dd6421c24290b698473b94248847b21012fe6111822712fd2ddeb02866a95db0c8c3144ae78482025c35e4a7b8036589a3ccc45916911d3697a87ce8e371c6c75084831d391c6e24d84851fc1154e211804f01ad099e04b871b0aaa154c13382888e37094c38d870f0aae43bc144471b8e36094a18ac2d526aa053c18a874c8f27140c10f930e8d0357bc89d95468cf713cc97792c70fd119de27c87e88a5713ec97c43d58cee19d422f84a709aa0f063cc879283e708b406581e083db035421c400387aa2bb41e080030bca1a04297852b03e607b433d8b771852308c6208bf90a2a2b9c2bb8a7a97f30f045fc4c2395da0f04297852b184530a6b1c8aec96ef2bb45bb8be18d6614242a44b778cf607b40f9852f0d02000c1e08aed29de179435b85490a0e2ddc614857714d92dde5768231078214bc56d4aed8782000c297852915da29f4297852915d2179434081f303da19ec0a4861f169215dc62285f7175a05641b98cb8836706cc6934aed878214bc2958529187e330400183c10a5e14ac2948c3f15da25144a486c90e661592576c52f0a520f046124a85a602195a541c2350a950f061e080030d1e1a2c34385272211255e1bd944e8efb0d848ca477b86ee) (ReplayFast.packedGroup 6 0x21142d585c2894f2a2c8328c5903861574427884510ae1abc1158453246508ce35c82332289070e0e18a8b094e0d8416582cf23f2009c1b583750a82408c44988ab0c2647d433d820310ba229c0f9850f113d070e8e395710996132425383610aba070c405802706ea224c45188ab23ea19ec42e88a72c9213c48e7480b87561c6e35c85130e35201e0fd914483870d842a08513004e341c0e1454186d60dd444741c3894e22fc26584c90aba428c0e1836d11de23dc40a88bb10d614b40b4808101be065c0a492fc8387428c45f855d1126202c45188ab111e222c42e852d02d2037c0cb85010292362436587b10dda1be42a08189020a070a3b9c6930cd9129e253836b06ea223c253837106ea0d843b9888d2c8e0b8410187ea8ee7129c1b8837507024afc446471ba28a07ec8fc8612894f0d8401386b9289e129a309c60906b915863538542894f0d84309802707920f1c3b9855d00560f0c00c81570ac246544ac851f124e129c0a48ee31d92120c30e91d4894f1574015801902ae184c1e483c70ee6009c8ca851f124e1ae48a28233042e144c443886110f621fc40394c909921ea43d288770f2a456422f8169094e1a0c30187e110d60974484456186c2184c01383c9078e1dcc1e2856109721c6c1b9802b0032055c309802707920f1c3b991950a3e20d238dc8eb10ce237c46e92c7232a23922b0c56106c2184c2fc802b0032055c289802107860f2417c826d1d1a23541b3833910ce1c6c0a48e9891ab158401583610c2617e400c815707860f2448288d50bda4742309c0270d72144c2ae8561005618fc8a281f903f60e5c1ca829f0aaa47e433586130bee506a4acc95909e6140443d495990fe13ec4ac52bfa3f2224c1708920a53b13fc8fb526ba7d6020a90cc29d26751b0689583c10ced021e3608086a403088caa3512b88be533285fd447293d42be229965a917f0e741d088bea14708641108806a13f08a49005071a7b6497a832c2cf004d408e1e283c9114612e44474f4d87220e4c0fc868722893d262ae85549ddb03540f14ed388f641fa6ccc5ab1b3135d623a8ec492a3533c24784772045211e35685c28abb15744238d749247087cb33455d897653ac2ae8951108f12ec54589228abb15842ae88469cd74c8495e933e9cbb418423b903e9c5f02046824d75897a12fc42748478986211a6adc47b092240da662d3932b5132363048628984708740cc81c4927318c435486568e971d2c9aa492787860f2449395510902125c83e492787860f247638ee108fa3ba2490c36111e718241ac455592420f1c49c855511e6428c8b6892691e723cc49cc555054a15541e183c9127215b42b490bf22da308a49cc9392ae2026401e83cd0ed61b7c05b80fb238d1de621e947f0ef2356a49cc555054624e263dc1a9072124e62aa83c307923974735893922da12147174939878639741e48c8c926708f401d809925391d9e9a491188aab3ccc2aa83c3207251e43b587670e321efc4998939078e41341e190390ac217e4326947b0b46419249cc02b0032419c6ce815b1d7524ce1e1903928f21d9c3df83c920ba24cc2419066926715842fc83c920ba0f1c82683c320721934a3d90650cce418c95f8938925f154428f492b819e10c22aac92105fe4e5c2aa4927878e0f2484f84851da515561e28f49078e3d347a8843d1242248c07d8c59126e033c71c803d013202dc36b86df0eda1dac2aa83fc9247471cab84921878640e2133c03b04cd247601a856b2256094a484c2e106b20d5c3488d748e5300f4394947691e70f0c1e383c920e2120c84f48c38d221a1c31448718d6255ea420c22306ea551a134c57304d1194e776848521710f56101815b2901009e48e892b0a52242432989330a26230c1d0802b0042009c1e18019078e316449080e7198a31ec493850d10e2087cb3483d50866248c05888f324d62102286c50d004e0f0c28c80cd19410f56493892f0f4a0f52493c6531266008400c802b004e242462c8cc50a1a249c48e892b078613c427b8ca1019a21c21eac91d125621042608169004200640158027198a31ec32989330a1a249c1ea8542925f008400c802b004e242462c8cc518f6144c461892101ce24744958529074224bc3654c7b8ca624cc2868927121206440cc88710a324d8a286c50d257d31661e283c72a7124be0b48840923b2424329893325162472484c51305a1226e25d95e6903708a408546538ca6226c986892b121221c427884f52ca1194e3298593261a24ac1e183c7125e206c62c8433123924be22c892e91374c3449586a718f6206c11484610f561b9c28988c301be226c0864c7b8ca6164c0158021004e0f0c00c83c718b210cc6624c599212032c43846538ca624ba3e4c229264e1182329c91d261a24ac62c84f12c9a595428988c30b5a1a9c48488712432143c49385c12baa50343e887c903ce1d4c3e2865298b34c34495890910e21934b24892709ea5934b2a83c3078e42bc62c8c7aacab0f141e384532cd5593628988c30b5a206c11484592ba94c36484887107860f1c48e851501aa10c2479c3c5079212e44798167108148661e383c90c665932484d2191256140c10f86a7078e0f2498687731212065cb298923097a150c3d391532ca94c3690c892b124e4b1cb298922a58f140c10f86a7097a))))) (q (q (q (ReplayFast.packedGroup 6 0x16ac229958a877318cc94b4315862a217c1dc880b2abe23121a1d06b1e6a0c247ea43159016205445e83b9062a230446786ad0496091410e86fd06660cb409f836106851bf645b86fd1016205445e8315118222dc10e88cf0d5a215c1a1c3b10eba1c048f784f110160ee41a1867090170ee446788d3109e217c40888b710161d743aa875b0e021d243e6882311920e6445e9355106e209c40688ca906f04fc185883a90470c54460819909fa39ac41b481191a60c54460884f10be08741dc88cf0496091442e87d50eba1d6c38087cd06660cb409f88231196203445e8399119213f4611480d862a230410e86ad032e47bc0e084fd016223144648ca5260a164c46396011022203242ec3b904960914667484f8772092c122884f06c2217442bc31511820dc441b484f91a6138c45e8633062a230446786ad10ce20dc11187d50eae1f1432c84ff09f2232c46288c90cab035496843b9919e0ee446985e5062a2304356884f10be138c45e88670c6619543f3875f27be0c54460824b048e0d8441b836b11e622e2427c3b911a6179418a88c110d6232442b884e90d70c5446088cf0772234c2f286ad073222f4319850520e1215e3f3875f24bd213e27e893890170c54460933f106d138e125824918f50ee6122824909c6202c1dc48398b46035465244e3862a0b421dcc2ab0687168c46243158686233c1dc83150d5608dc465434390c222e41a184e3117a092c7ec82d5109e22da1dcc83910be215c41b88611172059c18a8237240e232a18ac31511a6187c1dc4839862a234c167880d106e0d0c00f80172cbe222404880810c3e382218ac86111720d0c27188bd0ac6092c3268315116e0b542fc8fd8862b0c5441c4867848a09242c982ab01aa231218ac31510af218445c883706da222218ac86710ae218445c834309c60c5445e4867906e007c00b82cf101a024444480811bd521861bd824b048e0d641ab8689100d217619688b690af0df445b4845844202040c34343859e0d0c45b824b003e091c00b8889108a0c247b482770122379a422c889101a007c1228017106e02440408dcc86870d0c41cd60310bd0d0e2f2884f116e0d0c37ec147106d0d0e2f2883911a6213c27188bd032e20dc1a18219038a1404462964f11950d0e37c87490dfa1d1445b84e3117a065c0dc8029002e20dc0aa884506c20dec45c816705aa34bc1a1484f849609141be832c907306e441c48458496091412388f3066222e445b836705aa051c74a48398bca092c12285ed2c8222dc1be83309063086491591ec89c7092c1248831072207e41c9868709c520c6125824918f6158c45b91e3072207e41028209106220e42fc883b8496091489d8f3890730e8c00b9102906b3e1479c82771c1120c642f88b7049600a41228017106e05540a3882ba31639e21ccc1b50731209e281821f23da5634a2488bd119206441cc48238a06087c09f824906fa23043ea875d0e0247b4ac688bd1412232240ac24b0492478a408d28b0a0a234a405c0cf0596231233ac5b5058d197611284c30a8d196e32e86750cb5200e10c93550a061d3ca7987ad030615823f8c14902962ad238dd25900ee09fa329c5b7014115761158453004f16ac0134555a3e61fc444d86528a271aa49ed83ae8a1b1abc91e44b9891e11e483f43c98916122423a9082878f13ec282850118a50f167299057037e3ada1e1c21f043a086c4ea439984960924324839882d7087410d88188057140c32c40278d5a4f9a010d25903b500660158019004e08ac2868c5900560064013816b004215741e183c723ee1c6c2788453125624da015c019004e15742aa84cb02d6008442788fd044600ac4138c591292551c3ac875d0de2212409f814910fe032c16588cd273a0644a40402b8032009c2ae85550996213c11188fd02d60084aa387590de2063c04088aa803315742aa84cb097200840158019078a213c472837d2c0622ac167887f02ae471c4138149010236da1e2c3ab0a2612e40b583c5107620e4b0182cf10624ca440143c5804200ac1e1801907920f141be960302ae33442ae861d0aa90f160b586ab0d72594c2ae85550972008446e8169240e219c167822f10220f148a24761844657d442445419e363c7421e8f1e8a1b05ac010855d23ee1a042a044b98aba155417f802100560f0c00c83c902b618743138cd0878b18848e384b882d7202c41583c5120222cc28680210aba594c545895310ae258c301816b268a1bb437887430eb21d841a2480b81f6471c405476184be23443b085129017202c2ae95710996594c459850d0042254c4b188570c0605ac91193450a261bb446887432ba5202e1e289008e3700842ae84a68a1b01dc459871b127e215c2ae95710996258c1129653078a2f8c62c802100560f0c00c83c90c3a189c6e38cd10316055c378850d0f5253244b4471b90ae020441544b980560f0c00c83c902b636ea253c6af217d0f16253837b004e0de41e283c90972157442b895311d205a42aa80210aba132c4b1814b29724832253c3c5079212e4010855d1e92129c42b895302d2132c4b186af23ee481c27884f3110659244ae454189e2208a253c71b004d1146301912a838714048cb4021804200640e184cb25ea55c20e1c4a703861574427880310ae57bc22c86ab0f5646343e6883908a2) (ReplayFast.packedGroup 6 0x5246dc4399929a0e6454589648733138c49886cf2471041e0cb84e31262087445a84f1075e240c1cc810712ca13dc4af89410b62253421f86cf88a6259a2d8c2450802412c796853b04ee41341f98dfc820f138c4988107129a092c123882303f607f41af86890d2e54742a441078496091c9778955043a22d418a83a1104607ec11a8357105a21641b09229010205a4083443f862a039c2d883a10496091c953843f0f1205843af880d06ad0e6612383af120613c42718931043a0c547bd86cf100225941cc894d1a7a45643aa854f0d460eca400c31509ee48ec4af8755128245642008d3d12991b3e123824b03f652b21d7c4e31262087445a8315048e097c1b48f7b075a1d548ac8d3d129a0e6627d895f080225020b5c4e3049609241cc839307221b3c3158687032207e40d4816b126222d4481895f110a0da410e83af1002208426b48018f421d7caa38966875f0c540b588b50d9e240c12f8381075e2002410c4f109ee153c4b24801848a091c1248f651dee3e0c8ce856b21de58a21d7c38102d622d4367890304920fdc18a825f09c6091412382a71eca3bdc71f919d234a00ec18a82ad048e092416880fb275602dc04c8f6682d7138c18a83af02d6097c40043af849609241c881a9072618ac3678399048a23c447c83af10d105ae12386cf09c620040b582ff06ca0dfc7b54801849609241c881a9072618ac1cc8245112e229442d83af843a13f46b78887252d05ae27183810732092c12483910352091c7b28191062a05ac43788790d520da41d7875d0eaa1d4c8ac8d3d09f21f8c92a416b848e091477b82491eca092c1c9862b0702138c0b58f830a0a3e043828919084a10a47bd8f77233a45e46704705843a4a5a0b5c505048a138c1cc824b04920e442c982ab016206440b589250d5232620b5c2471f0209142718399049609241c881a90b260aac38280b10322071c0b580cf0a451c160588d6f0492092c1c8820507261a4c18a86f922b21e5c69e87a3123e0fdc87c44e3859e138a367c24b048e09241c983910d221b3a271c3150496091c6af884d1106138c416896704521164355918d2bde216404084c11a0a2554977890289c7220c40a8d5f109a200441484e312b60e64489824b0aba214c473808106e6379c43582d511fd138e114831501be14a412582470aba214c473808106e6138c6ed88f304be23fa271c8e710a60c541d0824b0052091400b861f06f636d447f813f02aa059c38284e30346244a400c8831abe21344178889104213d431883150b5a1a9c1258029048a092400b855d1002203c112881d0b7a164c15580b101aa20140aa8199028e20ac54245bd8b7a4c7a444cd5f109a2054441882f0d4e091412382490732205c3198889111a223c155859318fe10a42878805043e065c93387d329e2124430f8ef91bf1223e4178399102e18cc353855d1002203c112881d01aa20140cb94d6911b091412392dc911313c42818805103a212e06a8888905f0c542d686a701be08a422c918d23024a6c9a984f1105e02c490b810a905f0c5406f85ad048a092415585930b821f4437492c3109620bc444c22f2571220e6af884d062a09141248809115e22d411485ad08b2220c448888910b608bc4459453110e5752445c4f109ea229444e81ab1fb5222631982450492140c0cb921322aa221e2c994209107116418a824b049231ec8c7929b10b521fe122824704923d9413b8f0690f7097c89f91ff04fd21de122855f04921694aa782aa909b209400f8247002e213443b80911bb921de412884d003e091400b887701223732426c8a90102213243bc8a9062a007c00b825f04ea09dc47d809110d70dec6f5480d86c20eb23dbc2791dfd1576b01824b048a0df4b20832a8a2f0de4286c24b048e23ca18ac3150a1a145c3db880d1142114c457439f873e092c12382491fa23ed42ae8f7c8f6f1edc28683150592225a3dbc5170a1a0c5440686af115e48eca2b88a08a2f143428b88a88abb0e0c19dc38506760cf43db450d8a1a157428b8315101a24ec49a84531279157618a82cb003e091412380170aba02447b7481f81c248f22aec361062a143428b880d05921574414894b12c224b442980e10d5e20422aec517062a203449d89350aba2462286c3150592143240ccf131e3e0c0c73e450d90d6143440c886b062a203440f887b08b221da40fc517062a2034494894510fa209422b85ab27b920664358517062a2034122824901aa0aac2c9850d103224a44a2880b1049206643f881f103216ac229822b2b8d21fe22c887b803e091412380171e5e3df413b80911bfd143628b8315101a0914123882912962584496845501c23cbc7be827704ea143243bc453103d21ae165831490cf140c91c485faafe48c49ef485d8456599242bc2272a8d213e28a90d08a2f1adc28b8315048a157c124884f07da4ec42a4948308560aaa427c80d0ac600a400f801709964bd42a483f50a0e0f8423892f6904f141c20e48238d6e153a40ac01f002e0242405c2271b31145e18a82cb103a0c5428b954f127a21cc18a880d126a115c2d5821b048a092416489192b8e164c1554517903a203449a880b0a2e250449e84570d4a210c406893501c20b2448c889d10230dd4afb480d81f216dc636480b89964d5a1e0c3c10fd11b0630186c08dfb)) (q (ReplayFast.packedGroup 6 0x50bc6ee43ef8ad60c5412f823b006a446438787130d7a1ecc3df80e500be16bc3008597227e1ce42ba43e9862a091c71f825f115107ae0158245049202c415585a31275071e8788f7682ab21840aa892910fa24ec125824725de253c296821d049200ac8f18911032e0c5412285a3055602c4067882501be071c3ae89210759071e01583150742092c123870103ee071c0b084e282ab218412582490056478c1228155032207ac1cc85a3055602c4067923b0eba1ba41f4886d100a068c912887924a621d21f4c1910496092401591e3032e066440b890f244a494c48643998496092401591e31216065c43941eb920e065c437415590c20e6443083e9062a0ebc1f7923b0eba1c043aa86af055e038c07280df03d614a40e08247075e0c54157824b1ed20acc124802b23c60e841568029002e242c1c287b50bf6541c1bc81551086236c0a38e868383091c1228ef704963da4015864d047609242d182ab1f0602c4067857b0ad607043f9859b024200fc3df86c487df14a4430824b048e00ac18a83a107de168c48c822b24761d740fb816129590fbe294886100560c541d0824b048a091c12482ab016223cc30483ef0c3e0d7c338816109e21b2c37c8755038e48ec43744e386be13c4958443f88f614aa1d7c3af00560c5421f885b115222bc16785ad0d56202422c91870e6e45643d687c7230246142e084f1114a164c31e9190887f0ebc167801f002e0244124887f1bc90e661cc891887d30e6443943af8492091478382471eca0e6444e887f04ea37947d383f10c3e3ec41f98fbd091e3ee21ccc02b0517168c411424f862a097c44b416b89fa4c82001c0031a9900ae21f8399005605ac271824f0516208c2c983af120e24b435283e9099a13f42ac43e981f62a2c4948503043e437cab49269271600e4a118780875f208c2c983af101a244a1d7c21d0b620c52145c4e3049e0e6418a8931043a1b3c411424f887e0e6401583f702d6138c1278931122a2214411814d075e259c2c9895f12ca0c542d684f310ba2534a9c83db12aa19ec42c424f873210fc067802b07ee05ac27188230b260fa40a683af049e241c48789110c6208ac1459296849f053441185930a1a13c42ac86a92ac2093a2acc315125a24942d685bc8a1b07cc21883f124b10fbeac98929044a20fa1f4c4e31046164c18a886f11022a2c2d6887d045655da1ccc4e3123205ac2718315055a0b4412282490abe169415580cb10422504485893b10e6140c1cc402b87de00aa1d7c231048a00942af824901960aac96885a5245e1454427868b26ae046c1f483ae87df2a2c21f43af87de1b54650428b922a13d44874195898647da0a6c1ab0a1e07ca015c02b02d6138c0ca893110de241c494828b062a0ab427884f5124a24640d5814c8517138c49886a70c660c54156824504920a2c155859326d21f943a99265124a06ac1d781f305a10ebe271850f12310a2e06a8918832b00ac0ca888512ca0a2c1158315048a0924400428b81aa25020cac02b0d52093c3ab87c5032a0a2c1d780d509fe24ea145c02b0d52093c3ab87c5032a0a2c1d7c4ff10f90a2e271802b0d52093c3ab87c5032a0a2c27887590e46092c12390d5087e07cca5681ab062a0ebc286825f0e35143647d84f511f10ebe1ba836910790a2e18a82ad10b622a4445822d05a1093e1d9923b2b210656354802b02d6138c0ca8659048a09242c982ab049e0984067887284c30ebc18a424f848a09242c982ab062a0ab406582d0832b138c18a82ad0c6218cc487886d0356242c287814da6c60b42083c0d5121500ae0b584e3062a08ec0838815005607c40cb81950326241c44887f91222497c28187590eba1d543ab87410e0245643e287050cfe18bc31682b9056e097c1318261051623b4397872d0a1a145c007855906c2235c12785eb029a0c5a382c6a90496091412487050cae164c2f282ab0162072409f882a8057138c0b581b9020e205401482450492005c3d1874f0eba1f9492f8897120e24a431993550d4e140c01586570b260aac3fd882d11b20c24414482d862a091c28b88f104be3dec7c0842712311fee2f2824b048a04fc185833311b11e8e271816b020e205438087a30e921d543ef925f048a092448389290c661a9c9a5888700551e8e3a987010f5a138c0b58107102a0c5415682450abe08ec1238249105a1fec44b890712524d5494c850325364d2c14294490f4602c401c8121124a0aac16885a5125a03ec22993ab123e1b5c20086bd04c23dea416c70104960914124925f0eae1f1440689110a064d2ca2480b1027e0aac2c993990bca20ae19988d7231620dc787482982aa39e240ac10709c605ac40a8315055a37241684815902a18cc27881b909c60c5412382491042141c411859326ca1c147bd8fb3125a249415885bd8d4a16f2411c315055a091412493c3055520865458876902b13c42718907122649043ae87530f46243c283890a901b14141ccd25f0eae1f143548197048a09249b488871931041e0b58915020e065c2718931043a0c541228249073225943578c990162200615586cf8b26259c2d8c5ad2aed0e660838399032e138c49882450abe09244b386ad248232643ae80b10ea60aac2d293052a66257a21fc31509c60ebe15682d0873322d40dc8399105a205442c80812c82) (q (ReplayFast.packedGroup 6 0x1a5410483949047208c40a482b86be55120eec20104124e1c90581dc903b13cc5d148158a6214cc40a881d186520a667d847d19e1209625e84c314dd208e2788a8c904335c423e8d9a903b13e461c48179b2211f46b3481589fe13cc61a48138a6214cc27bc4f7187230cc27e8ae089ef13dc57284f515bd13de27b85031869203e6d2831319f520364068ce319620c2465b480d99ce347c1838d00900b14cc40288098a0213cc56f48058a62503c57048018bda141432b47ff8d2e1a2c2d987f30c511ff630194cc8ff71ae44038c488ff316742de47f789761fdc22984bd1ac62a1a3fbc4bb097a358c53c47f580864b823f9c5f307a91fb6097832102b51f9650482fc8c17182c0b784b28faf0c4c74a47d38c0e18a23dfc63109fa144a0b5c19902d51ed677490c51d911e8e35585c28d9f13f436744698c8211a4a3646498a1e06ac3d1406d80e201b20dac1b50c9253f23d1c22d23c91e0617d90ca8e6f1cdc95b90e3169e1e0459885f7161613cc50c837103291e0611786b505921a7459e47799e720c2c787473981ee00b239bc73d16a11cb60fa818e8e370a541ea471381a2030c1f44705819a5202367c199242a528ca5246c588b208a490746bd88ae526a305c4b12626182c17c46858e160f5a340c63d0cd50306060811a8cff014c9bb467b848e186c88485d10b1a0f52339c31f0cb74dd49fd43c18782114200cc0192ac5196600c95fa8c6b0064b02462d80322dda255c019095517f600c963e836700640d945fb803230c22f5c0192575170600c953a8b7b0064b0345b18032486a2d7c01924f9166e00c94548b2f006497645758032519a2b2c01926b1158e00c93468abb00648d5455980324b922a9c01924ed14b600c86728a5300643eb450d803245da271c01922d512e600c914c88c3006487e43ef803243921f4c01921cd00b600c802c87ab00642b243afa94a4a5432d439f82d21abc96443998052005c0ad43898102376a05ac0b508650e1e2758ca08477087c11d4237898608da0e1c21f03850e1624584b8870716b4423433f8ad21de219ec6b92c890cee115868085b71324afe41078ac6041a16cc3792c8d0ace1158bf8856302942a942af82da3102145c4c725ed06be21087ba811706bc04542878d5e4ce2142c5b3272109960978c2884c30064156831523f5093e10f91e884771a9c3e94237843248120e5c4fd29b1058e1218162838f086492241c18446072a0d2c5ab2981041e306911e81cb124cae140e3834a4b7a05ac4390a1e1072015c0e3046e032c05a8107005623d205ac0e3049600a412380170c1223cc1af837907a900ae072831500560a1411b80fb01c606e41258245048e005c06581070382097c7b48ef71c7e0b5405a8571038d0706083889c805708ec11b80e501c600ac18a83a10496091c1248f651f46343c12f833d0672225c45793df038216b435687550fda1ed431b88a484770b3c11bc0e304c2255c08388f504c2041c2ae88db01ca0c54125824705aa3da412f889c820f038c41c802a81cb0924125802b23c6038c083824b049200ac8f1824501ca0aaa0f5c0ef21f1070600c802b048a092407180cb0556168c2b1855f21a6367c0aac51103e5038e0718a8b062a0ab40aa81eb05a105560e081550055070611b81c10476203c1258029048a005c0ae814f1d2e39e418483011076187c7e3423b862a08dc156855d05a108de54580e28383038c6af81c083d7038c0158237048a092415592cb2a9d070618a82ad1d4105562d1887281cb168c48540e382aa07ac07180e500560a2c47a40e5805621a42718315059e204c47f84590d564634230918509e223e447a863d2ab1038e0f584e3075e092c124802b23c60c5411d886d049e038c48382cf102e244c87a889081c7092c124802b23c60c54071825f1121038e12582490056478c18a923b04ca1d7448581f101be039407187010381093e12582490056478c18a85ad122508ee0f584e30a520ebc18a83a10496091c1278f6907060b5411d85ad05660fa491d875d03ee059c429423b8496091c1278f6905aa0ebc1c28383062a0a1c0f584e30a520e8411d82af05720fbc39b873503ee0cfc34242af80560c5406f82af0b462464167881c855f091c18a83af01ce091477b802b0c9a009412482ab1f0615ac2cd87bd0f861db438c93a319c244647bd8f77006a154c08a8ddc8477092c123824f1ed20b6416d83af070a0e0c18a8285050e07ac29483a10d5e48ec132875d0eaa037c07287010f6a18041578f83048e091477b856b03d6138c1d7802b0c9a08ec89187f503821ff2157c247048a3bdc015823b0b460a9c71f803b0ffa4f8a132d23b22b60ae2127c3af062a0a1c0f584e30a5200ac32683a10496091411d82b1055e099419d8f0f073e093c357923b0eaa0e241cc8197070e168c3fa87b51fae17f42b59122871348ec3aa8749062a099412f802b071218d428685a31139143612582451e1e00ac326823b1fae15ac3fb9122873f0c5412f84e30a520b3c45788090d5611641cf433b862a0abc158852907420e0c16a83ef0675138e1158229043e21bc167880487df1abc35583e9925a157447341eb82aa23ec1d783150496092401591e312220a140f583e9050e1ffc326801f048a091c00b82a71152097c7b48ef71f060b6c16c82d507de) (ReplayFast.packedGroup 6 0x2246ac85330a6e204c6538105103a362c9e4841f082e36a404980b726f6095a40ec1dd011235643bb8da908525022409c5351ae202248898d588a6b32041508cfd03ba0f2c1fa83d3282a09dc3b441df8552077c29a861f191514d629a849318bd14d69e9847918f9077e0ef82a885730aec15541df8a6a0a840ef861f1a01077e15c81dd011235640ef832710424fd488994011b2a363c65687771b59077e0448d591026060423d944322264f3c0448d5922264fd410982010a6e187c0ef8d8f1b2a046c9fb48138c3e338a29ac2a103ba02246ac85350a66204c23c849327ea444c411881d191e334c6668ccb08da1ddc00a876f19bd20760ee8089103a3562411ccfb27a632c215cc61f05722086a2188131af2338c23b93d31b49204ea21848f08f2505c66142b9857207740448d590426080429b83e51026360c6ca93f52226363c656811b087a04144da481383ba02246ac847909264fd48898813103b4f4ca008d911b42361c3bb8ca2902714c429a8537198e33346658817087a130c34ac4bf18790ae61508d01057232c49e9847919f50ae615081dd0a6214dc0c08a39147e29042298cf885530aa4109820f0402082415c8d2907da34e432d847b1a6d196e3468699237a18a215cc4851a6e46f424d8d408553084c1078201041232ec15482b91a7118b601a827726bd0ae665d93d31a6e18741f68d41090634a2154d3d31a6e0a8467582a908ee34a2154c1dd011235649fa9401222634c469f8c950eee34d2150c2a123620aa2150c2a9063a1a3410082b9228a02246ac93d30d320a8434a85e30c520fb412282130a6214cc316851f0a36076432c811b08660fdc9ff82d1055a1cdc32d8c9d1026120c6a348139b223684aa18d108e6f322c63e848318dd196e6ca8dad195a550c68942a985421a340448d590d2a196c33582a90b464c1a150c2b90426083c1008209237a204c69b82a10652187439b8cba8543204c15c8213041e0804104861d1a72205c8b682a09027204c30e8d54902702246ac8531040208242998813030a45b440b85f70a3e4c5c28d481783ba14c429a8a3f102b12f451d4813a2da46f463e847b18bd203e2d1851e8cb70a8c10080891ab214c41048533287d1886100820903b602246ac86950d1a14c4299943c85730ae4100916f04120a8c0ed83250112356434a868d0a6214ccadf851e857345bc0448d590d2a1a342988201041214cc12d804d054a076c30f943c83bb18846b081dd0572189c6aa42b988f20ae2293c48319e10ae62938d5108ba46f49e982b88a4f149c68b829b101e358417f869504120e5c32d480f8a6a14cc4099169101d204e2938d16901f203c2438d50901f0bfc0ee916f2336330c2418cd2900b0a9466f41dd83ba349239bc47b1a71149e0ee85270616349430f8d608a4f0b4c0ee8d25197e1884293916f19dd18860ee861f1a4907760ee862122da1cdc1818cbe8e6f0bfc0ee825b002a188434a820905360e5c9fd8d168c43077417f8d61062246c465f41dd902a1cdc30e81dd0c411cde40a83610d2a083c1048699101e53ec1ad85d728164b9c1ea41dd902a46f41b0820f0a6a1a6429b880503ba203c6a8835d094247f46a441dd902a46f440281dd10261cdc18685350a6e20748fe8cd30942331a409c27904ea33ec63184a107d633ca402c1dd06de0dcc1b0868d0a6a08048a28a628e6f33ec25093cc83bb33bc409861d0a6a14dc1b08699041e07741ae91fd06b6175c17f85f9237a0bfc29a88051aaa35246a884a10e6e05620eec817237a14d429b880f103a47f48df81dd19b6334c6638c5f0942061450c41dd902e203c40e91bf06c246f429a830d19fa33ec9e681dd0942286240eccb3061a339240bc361100a0d8434c820f04ba0d74407881599de204e1878d60901f0d8486b942d19dd20361518cb0900b33bc65f830d1a4906965878b09034a2c4231bc367179d188667e830d19b5149ea088d60899f1284898433d820a1d3215cc5330a6a20348b4880f19a50a8630f81dd1976061462f41dd8302060c634408983ba13c434a868d0cde02242d181dd83ba14c429983c7054213cc27c8af6854314cc29883c715e613fc57841df9b4a45d46c141dd811213c410082091fb5039e27f89ee811313c434a868d01122054337866d01ce14ec40291bd03ba205a073c6950d1a13c440a866f0cda20148de81dd104213c4100820903be1a5434688150cda19bc0f082a1235e502c9058535256e208c15485330112188440e942d1051022627886950a620804104808917ea039c409921903c1039e34a868d041246bc14f866e811314c44118ba501120cf44f040898a6214cc61986370a6e309429a8c2d041e1a6416582cf186e2dc45ff8b410b56039c356836f01124f7c5ec875522b21d2415c9319226d0cf62988537184a038419e8b7105922d045ff8c370d5a115c4088a72867b0e0419e853110462e942998c330a6e30941078699186e115c6c884cf1b0a540420a841704ba156c01182fb1056346a19ec53110462e9429b8c250d2a4fc44168bf50a4e2ffc16789e1186e115c68d82d5067a2f62293d3f10a6220b45fa8823174a13c434a868d0a6a14cc2938c392b3619b2293c39b0a6214cc61981a30a6e309429a8c2d0a4e29cc0b48223267e1d740fb939d01c22dc416589e0905b)))) (q (q (ReplayFast.packedGroup 6 0xc2c73b490386d62c82305c1e50c15240624b849b1ec123fe24b883a91fb20ec24d91d48c6f2e6431b8a6691f7160432183d491f339b41ea48f78a062ad2440ce9f11023c547af41dd83ba130caee48f589e613fc60d40e789e6039a478c22512e923be32383d491db13649fe48eb8a4a56d421948e991d2125c24c900491d3400424d902c91cf125475648e58936126484248df8922124c246908a91bb18341ea44ed895606cc27648db8b16082246cc5db21b5235e01584b91199234e46988d1830a234246ac3bd077e4102469cdb90306380a468c17f1d75233e6f5957d1fdd23362fb88cb8d6219aa337c6b10cdd075e13985eb07de08020e8c1d703a20802464c89b1cf9231e173802c918b05dc10048c19fea0c4c75142f385e60f52448c89120b522fe2de82a8917b3cb421e8f2a9177543c2ba48b986223ce226ac12f0059129608b81110401128e3d487a50f2a1e5c25184a50cfa135245bc6310ac21ea43d287950f2e129426ac1ef09a922d645a8971029e25aa45ac1490296261a459d1a9275522be102820b027922ae2558888915306cc27548a78b7a063415448a5815e00b2451c2950b21228625584e6913f04cc0bb489b861a0c447aa4251a71a0942259c3e90965225e34d868f0c51224e9d58ae70dad22461898eb6911f0c4c833488d8bb60be2445cb6b181246cc5e744e589ca22262c5841c8a7b0da412f853c910f12ac27640bd895602f2442c1b3081202ba441c6b90c51220674f8313060e3f8a43fc87f061a0c0474d487f9d4e0c1c7e541bf9c663c940df8e7690fb21f474782751d5521f6183830d1f9906c60d881ad005921e6275841c90ef02ac20d48759ff6060c761486f941255523bcd6630ef239e2436c08104420dd493f88568a7b09fc29e920c90d717f4a6f48698986052c1b886af29f116168e685850865218613082c690bb01bc035820090b708148af90d30b66113a42cc0671b2e0aaa429c0cf1b01213e229897e867b00dc19e484d8f9611ba423c02302b520fe25a816f02b520f602286a0907720ec41e8ee7092a3b1241ec47d08fe3b3241dd58f1de120e605482008f2718cc3c94837843a0dc46f447dd845e3a42294c5290b49022604487dd030a060473b47dd9b96060c6d940898fba3752036c08900d920be04492e08feb02243fa467b811219ea416c08929c520ae04496188ccb02243324829811232e2411c08925a520860449104903b02246d3481781124b52409c089189520360449594900b0224a30409f8112027a3b8c0892c1d174604485d08e6f0224a7246f381123c42350c08922051a3604494648bb702242ed462181124cf209ac0890269156604485588a6f0224379452d81124a92293c08922cd1436044852c88c302248b942a98112143210ac0892211084e0448460841f022487d420981121a82100c0890429077e10e917d23dd02f6044960f0179077653384bd14c504a6a1d84c32bad02de2de86288017010ca1740058016001405b40898552022429b88168113077c39b83eb0a4e0f2c9168089198e14dc19488211afd022639b8cbf011220140ef922d0a6e0c7468e4089900a18842938089007a1a348bf87630e76077c0ee8213041e08041048129066e46fc3b8853722de3a7468447718e6e1dc430e8cda8c43204c40680890d1a164c0588620901b4f4c29b8d9a900b149c1e5882108ee204a3b8c2430a4e022401e868d0ee245fc3b1833f0ad21cdc1dd8ccb1966338c9ff85730b964e9465a469980ce498c16593b28d1b0aa40ef868d0d32201429b880d19fe2bb4916480d8a6e0aa415288168aaf155c1fe480585521cdc4028cb08553149c2b88089007a07749ca40898e6e149c1e58089191e4f4c9eb8c9d194e187465640898e6e1dc429381df05520fac0448ccb198e10f440694790ec61db49d1829d1969203639b880c811302246ac81d903be010ca76801d285d205e39b8527104611dc67e48138e6e46f48b68cd28e6f149c24288130e6e3582409c49b0a4d1dc63b885371b251dc629383cb104211dc39bd1bd1aa1196e2618bb48a6f0fcc0ef453584ae00ec9c045338ae61eca298c4a1030628ea293cd4707e2077a150d41f087a50143b841df8112356429381df18de0a848898c5a83bf14c40ef83610d1a1a6431485270a6232048de847718f90a8629382a103ba02246ac94090852322463c8777083e31d2298c61d0a4e322c1f68c6f0a624f4c24d8c5e8a631cdc293c1df054209ec0ee87691a8e0fb434c81df06c21a343148527054207740448d590a62444ca048429083e18746d48d8b194e1ddc6c9453183be0a8413d81dd0ed2149c30e8d708a4f149c25d82a103be06141b08201011235648de827b03ba14c410486990a66205c438851f0ed23f846b6847b1985149e15081df030a09ec0ef8361040212ec40b80891ab214cc298869910e2147c0ec82130a6e046ca498a1d142e51344b642a183be0a84631852719fa061429a882308ee33c41f28cf319f212849f745358542149c67e81df06c2196c23d8cfa8a4f0a8463181df0112356410982010a6e149c0bf853507c6444c9fa8cf31922046c67a93f719f114d6678861d09363402293c2a1104618741f685271a010aa60448d590a6614dc8b041df83be189c15441df83be14d46b88d9319020a8467e803503ba) (ReplayFast.packedGroup 6 0x543c40248ff93e6315422a8c46826704cc647487985fa4e0c2ad887891fb010c0e681d3105d20ee47e883b093223fa37dc6fb1439283e507836314251bee4fa8a0d14221bec5104d8786e658726c2c4c3144135fe4dd8971098226da6b0cd611afd360ea3a855b236d35fe51b83751721257ea9e85d7026e04cc4af82f69af7236c20d41cb9f12072a523c37306de0d94523458b8b0e162c2304d798c7e147a6b8ca6114d2114c5334d6d8032147a6b3c52508de13aa67fc91919fd35861b9836f14bd35662fc8d55aa1e174246dc58711b5309e4ca8b1108b22c3a612cc271849354644494690de535362cd86d49a9313642364c27a2ba278c22a8c269a8f11345d74d4196762d0c22b899a9a7f2e7c5d3845317492ebe5d79613136a114c4dd4d39845a3a42584cb0f1612114c5884d37a102169269ac6f304e5248e54a8b091622248c5874d3180560aa2697c46d0aa9213e4c0884f12f1196e25f865a9a5339f47aa849b1e7534962258449266a07f410595309a3f56dc5a04d1d8de221120e5c1470395346e4bb8a7508b229ca68bc3a70c1220aa689cba7136611645d24d118d6219b2483c3a7120d294e1ba836914a5105e20c84170ab61f92687c18d2ab93426839847f20f534160c68664814302849418208920714440f1477592062a1a1c6c38d0eea0bf22b1c6090ac516162ad85849a031fcc48c4cff87d61b52526c369097a2932626cc4d2a9a2a3a626c4bf189930964f08c2508ae30da67ec1a908cd233631c88cc99e733cc9d34cfb8446009a67cc44f19eb1a5c34985e30b3533ce2e793fc91db10cc4768438904f209c21c4cf188fa42e258dca1716360dac5974c898c262c666448b1899df4e5c24a8f5e969740e49cb8f329203237c9cb8e8312023a1257ac1ff03b52bae84293971eb92676a39865893272bac4c9845515e91e6683a93971ea11af64ce8b4b133a1af43cc4ceb8b36113a673cb43133611645a045f5807a17d2672cae315b6114c5704ce395c6300461b94c3187533862ad85a499bf00548e14cdba0ce3aec24c906299a735ec9cb88de999f2e840b48a36873f2e445d08ba5073e28da666c1fb03b517ee01585fa9973086465c48e589262392294c5810a51030607480c099970144a154c8b8c86322a663c21f22791fee1bd87fa998b115c91b408b8c82022a661c21b19891d369db87468aef08642bb4037806e1d32499c3bf126532fe25f9634821f06a4087409b8482026a65dc223285132e60b4960a8e630efc3984cb78c1e525239bc57f0e6d165e01585968ac753ec2b14387884a22ac1c342f39f8a42547cf90ab0afa42820d6c1ad05e5247e244891e91bf32dc46f8ef2996f421484484991d8d32c66588ea508f63ff265aca0922d1209e413843299670a54a74491f891e247a658c47709223aa244dc89b26cd32b67fd8ea70936406a4a9c953086504f62eb813c991344cc6444ca7994a299c5cc837316693296652837106de2872652ca3f06ea2c3a651c7590e4609f264ec35b29f60fba498c931048e0d5a47fc48111fe420a64cc803153931961f38c648b5f53ec2d74c958ee212d231bc637192a28fc1b18a4e992b0dac1b88b849923006431442f380560bcc1cb4c8f826e0802645c2e907250cfe7ff90091c9a409c80a833f201d322652f8369149132060158564950f2a1c53549039206288263eca7317fe30e4a868ae098f7543461c4c79a57a0722340c6710d021472179c29505e60e5263ad3a71a324732637c3e9096931b61128a5e88cf02a414c40298052119a47ed1d511fa47ac41d4ae589fe14045724c699c3605fc76d4c63aa960bd262fcf7d1e5e09dc6ff413d8baa04f262dc0ab082d31662ea833298a7097c7b84c4b82a2054c0164c41845a033408d4c3da6c6033492c4c359b9a30ce9cb8df8986330c413d82791ded30c66e682751bb930a66dc8e8704ee39e2489c69112252fe66818c6b04ee33b244fc203113e20a41994bf59a062fd413c827518c12fd66818c6704ee33a25f1cef91bd92f4e13d82751bc12dde17482ef06fd2cf60d984e895fb080c05783ee95e702ac4624aed8bd620a256fc46f0aa92a361d383ef005a080409b835e90ef06cc43b4469884a11a4ae74a8796720db45e94a8590561fca53cca1d166a0dac58e490da4b2455c846890c93df28744b4ca2f04be293a4b3c20f02ad231629388c492cb140427f8aa69013202461984fb15c1258e5a0850115352586b178b2c92bf0e94100495d9c12256e6fc849b1b7125662798af292ab083ca764953883a137c21c494f815606cc20e494d8ae209dca46457d8afa027421e93c1283d1d9602e82770ec9252e02f805d1ef12526015802c928b2e948fb8b9092832cb45a08b3b21822bf249fc0a9005924f65ae9583167124ee28e86810a4922de27a88b6926f17442ed8332926b177c19648c987da10c244dc8c911360c3c76f493191ba0d6a496c8dd06bd24ae31488c30d2e16442de4929910e280a493cb290c662d720ebc85d03ad2496a6d89f7029e288a490c56d0ae2468c7b148ef8c8623ba48fc8df1de102f605e820892331a5c3458628922b1a6c10684b6922716442fe490f8d22243a488c5032ab5243e2c888dc921b01b41f04405880a43e2485d2f92219242642e826c920f2374104490580d609ca185cf271e1a)) (q (ReplayFast.packedGroup 6 0x81403a4f119956431a786c2fd27065372783c0d1018616ba781c8f3141d3c067d38fe91ed63fac2be8fe692a3254480e4c9587aa17f464a4eff8ee211aa779d0672072120c82e4b13961e2c4c54a8751160537be19693b506692f4e0a8850c960301cc2d7404d809a096a519d31317a5283e5198a0f16012a1e255851e94a737bc0c08ea68eeb2a1c52987748c9716343254ef184e60b1a523ca471f9537866f08fee9dcf092474c87f31c653b8e2dc82089da7449c6634e9d9e464e5c7ff4df39d3a3a9424990048f6f1edc6f94ecd8b6e03e41634ec9a53e0f52763c08113c13b16008962a9d5b3c0c6ec4eab91ba0d62754c61305f93a8674f8dd69bc7541c13742759d3e375c13a8de29d3f09ec13c8f009d3b123c2488eae9d370f5474cc5890b1a085274ac84d27053a3e6878e6c9d0b08141634d87a91e0fd25e9d499096d2df613b8f6a941f361c5074a47a0360c2478f4a33948e2df451a836914652df61ba836d16f91ede5e987b69d0756ec7934e818b3607aa73bc85d229133268a4801d1991292e2298a4a9cdb4384a4c87469c67186c3088e329cd737d413b8f729c670aa42e885f88f6f1edc6ea4de9826e0e5a6f0d6091e6523064608f169b33557440e4959878e13fc4ac412391de0e4a090c12102463f7a6c9c3f1070e0fcca1c922d1aeb0c8c9714d51a66a0b421c3c387074e0dfc17f83f11a86247e9cb8cec8f6b43143da848d1ae91ed68628ed30f69222648f88de89bb10e421984dd1111334e99a8ca08e3b308427a8c18883320342aa439f88be1b3a183cfd1060e3ada1c3c61f073e337c1c3837f05a2106435b84cb29de07ec1f8941d07d6343c015860915be15541af8d9308d910661f8838707d60fcc312839f283a0b4499a8cd306fe343c3048a7b1b3210646a8871d1bc136661c383eb07e618941cf941d19a60dfc687860919be366438ec00b15be1c726f0c2ab08720afc26e86f29b330b441558433051a0afc66788050ef1362e3539418999f333c6cc4cd387d60e1c1bf8d0f073e337c1f883f319a65074b1c87371b1616942848d2e9b1758e42838d2e912322447974cd3870e0e7c015862507e60fc41f582d1266a0a7c153859306fe343c66f8a7b06c2362c88a95cf115610949758a090de6078c2d3952718aa155489c877919a5362e1cf838706fe0fac68782d107e20fcca0e9335055a0a7c56f8d8a9b27019c16184ab1a69362e3bc89e9975e27a2677c043286e2182622c49b1ea90e1e1c3839f19be29ec01583eb06f213243038da329be0b4402280430c4a33bc1558c45066533be39b9518870f0e7c6c58386882f273422b8bfa870f105c1cf83870d620ccc8e2802b105e233625c866c870f0fc41f5839f070e0b4499a8417119a0bfc6128d9511fe0fcc67790748833162c20c48cd8a4a20bc199441786f2364c358839f19be18e433688cd06360e1c53d83eb05a20a7c99a841705a20ab414f82ff2aae30944f44ddb84c219d26c9c3f108de0fac1cf83871b260c6c41d4dc9905616926c9c2d1266a0de466f8a7b1ae6146c237946f05fa156c2ef841909dd0e1e1cf83871b17132c62e91c50666132c1f88ade870f0fc41c3831b07e62b7a622cd8b057e176a4f4cd29272e364a1c3c3331b920bfc1f9838691ff41dc9cb8f5291fb23fc47e89f108ae311247ec45308b227a21c3c39f238a23f48ec83f1070d372e25e84c31511313e62784bf15210e1e1f5839f05a24cd453d802b06c210e465084310c4a164c2d081ab070e369c29385a7042e31545a54dc9873e0ccc8e2882f808a07540e7882e9b5312342458ede98b706cc62d4d0f89924c4a579c4c314c12bbe7ab8e81090e3d7a49fcaef097e281244fc4c30fed17ee2648746873f023c0468119022600ac579889f06fe182449f85fb04020fbc056889f06fe023c0158119022602345798609127e17ec100816d022a36a41cf45fb840658841af439f811a2bcc0898119011e00ac44f837f127e20f43bc83eb08962a2c2fd811506c201dc10081751a1e0e7a44fc2cb113d369e3b883d4913f0fac046811902262bcc047802b1b4e00b4054820106f2227c2648da3015a112c14b862507aa16e43b84d0f87e210ca361c6c322612bce08a82ab0bf70a7c047808d00560464089811515e617ec107802d0b2e17ac1f58d0f015d371e35f94069b6f4e5c7a784831ea9343e21285830b4a05540ad93c71a1e1b526dacdb5272e40c48198f770afa3ec26dacf2b1e0e3bdc2be8f2c9b673a4c7438eb30afa3ad2579c3f115e5369671f89331ef52bce1658af298ab3134ae481dc95e700ac047808d0232044c08a83eb07e61cdc1ea8af31b464c4ca9f85e106660dfa579d2630c4a1cdc0158af306fe369462a4af380560de46d38af3005a055c2259549066616e440e4af380560de46d38af3005936b60a7814b13fd36a60ad85fa873f34fc1cf4da7841e04cc1994da58046056c9714d9f9b3e3d126d0cd9b207d367e79f84791e79366e2478479206d36664d98b91146e2e845d29459160d36564128c2d097e29ca49fc349026624fc1004d93a0f641bc7df879f1d8536467a98edb21363f0c3cf90b08807100c1ea4ccd840633326c7c275250d362e1ea829505f9323e427845925f531563048a8c988f12ac2754b1b94f2525c2298b1a921f1a5c48749f385f6) (q (ReplayFast.packedGroup 6 0x3c6c015829f054e0fd43128619277a1cdc1ea84db0a222e24257901b0bb6177c9b6933b18824a4463144af9f9a189c78d83f5054e4ef4015873707aa136c13382f10c4a18642888b890a1e0a942578693295e22ec22385e324f24a4440644af80564ef4312826f07ea369c29488a5095e3dec58e8128895f2d2c0948d7f095d229613783f507b622947bd95410d7a23f47e785ed2b4611dc486cf9d04ee3d6a452cbaf0f3236dc6d04529845a55cc64a890c8a230a9c9de802b117e14a4a5792792522144226dc61905e2099c7e68f1b00560a7c15282a7114a149428f9365141212ac045846105ea22ec2f183dd09b6493c62a802c914b3f3430c862504ce3c6c15282a7114a31560ac8056963b3f3c57bc48f106927265d284c3146d205626188148def344c37b4511905600ac14f86610a22199429492b3284a111c631880d0bc52296415802b053e0a9c2d186650a52147422384430b360f7404581b3114923760ea81cf040114a62dc866485e30e9c1338fcd1e3600ac14f82f10c4e0fd439b88dd0c4a27242948ecd07c2004400e817102b62b7c1af4529a2ca0b0c8fe902321f2109429449c9874e00ac88689df0586369a178c3a704ce3c6c015829f054a0a9c313837b0c120b444e483f524b255cc39b862507aa523c486835f16ee176c17881fd045a27cc0ac83dd0886015c45249dfa5de27767e2910c939332dc1c8910c908f004c423426786fa099a257cdb71e763e1c13b8e0a8783270c4e489df07822772144c0af07d1099e1bc8fcd1e3600ac14f82a5054e0d842578627207637649b286190c4a099c0e7815102a63f540ea80af005a0a246208b1d07e90a262d28dc90cea4eea133c29f00564d94152903b1bb204fc17f82a71e16168457b82d1055a0a2462a8c351eee3ca47d88e5100ba099a62ac2ff1e5230d413b8f7685134e5c1448dd51c721e640828f0895ef13c42c980fb15164964ab991570a3e549c2778f591b4e169c62a8f091e7e2bda784d3971f06375471c8f090ada407604b80369e17372429283a9269e0b426ecc25d04e6340c03790331d892c7616883a900d92bde58e828715ed34163dd84ee895f0de47e68f1b00560a7c15282a706c219342d1859f0cc216f481b862720760f5418d85e302620fd468282d1055a0ea47668d310b4e37642889033095e4f2a6ecc02b07aa171c2c98157005e376471ecd412039376617f95df05123e2c2f78f288513123c9cb8e3d1bb23c2c7aa8105051117be2b785ef223134168ab8d04a0770ccc4378554a0670754819503784ba340c682866505860b42819c1cf1faa0802811d0e104e2241a80eca9b165a52d45a14fd58b8216c41684d119faa3442466c02b11993f3e7948fcf061240fa80dd31521b640562ef933aa01f0fbc1af4f4588ae30327a0cf39250e40fa23ecf4108fa3d122a6c1f90a993f8e43082d09fbf38d40828f2e9ec31dc48dc438587920e127acc60708c620ac2ba8c949e8b58347a24f419ec23d647a04f67841633aa7b2cf35272e40ea712ce251c1a11fc7094cf19ece0b421e4c3c919e212547b24cf1879233c48444fdb89e613fc5dd4fcd8c4e3f547e64fd7858e0b427dfcfbf2a8d3f567ea8489091640fa7ead067092a40e27cfc2771f3d3f4e8318e3b9c0a3cd47c082770251375e6eb81051c753e369cb8f8d04ee38427e6c6271a210e46504955507210e16b258385211611dc85d4d11a0c641ac247903a956b12e468845dd8bba140427f8ab50b462b022eecabd0a0a2efc2d18ba487230e4c1c885dd2955272e85b8ebc938f272c4e389ed078227aa628d0a72162120c83b4af7a3ee2bda58ecb1d143a2d6c59a81670ec130fe27c89ed187e202c6284fcb835613a27c8c31b27a92bde5098a992a0a2c5a578caf709f22bc27c5cf451c2609dc7c84f3f9c1e3e2c13b8f3e9a1323fc6db8d089f8b555450491389f87282498e41b7984e2c44587899515f216b4b304139827206da23ec49508fa3d6a37bc9b317522c1c5d38b6316fe1a9406f86f69f7f48c42df4fb3aaaa51bc89c4fa3aa1e24da134d0f704d10e1e1be838697131cdc2d24b6996d226fc5e08bbf21ea2e227c1cf5f272e42227bdd0671fa60c2479949919326264422b8ae891f31a4434b869b11f13de699a90e11d993d9e76690e121913d9623f907c90df21bc9c14c59aaaa31642384cb9970a2ed451f8abd0c0632e27b1c459097a130c4bd4d7f989a35fc32d8459147d3c6e78d82cf06fa50741f98f498c3e4b8a761d07b09263b0a78dc2a5070d166678d859889df12ac2774f3dac222d02795c50515453c9e5968b4123e22a6a791cb450a0a2a6a78ec9d90a06262a764cae52c6630e2757ceaf06220c1474b4eaf9d820c0c7ec4ea5897219aa41cc50123ed029e05388388a5b14b47644805825e2012731c5d711e51b064f289c91386277436089de991307ec6444e3d9c7a4e5c7314e8d99a236ec13c8e8c97872c7458783671439295659c84a716b92916522837506da2f0a522ca5506d22912325c38f0c9526861148560926b24d46f748e9934226144d2823b132d239e4748ea511ce3aba78dd11d07992bf61058afc9e2b176c2e8832e9e2708a410f896a9b9f3be46e74f059ff61da478f48c79e363c1478f8ef50afa3c72149c293118e0e4a173c29307260b9c1cb802d0406) (ReplayFast.packedGroup 6 0x3d4a144c20304160a224c7c993132211644c9898f1321094601d82508f1b40d43b48f2e85f3004c3c642f785f237a417b4aef957a2afc5778aa89a8f47dc51f4cf1825e33c26a0d0cd2009347678f93971ff533c6a43901505e90d6e57e835a98df123cadc4be1830606146de4aef8b5a489c55ac2251e2523067b68fa91ff215f47fb460d8c1a541a286c25d1a06143245ccf35061e41aa408c8c1102222e473c49ed807a4bca4eec229136126767f5905b061e3cba483cec52291223e1028ef090bf23ec1cb483f984a226a408c30d061e3b02405ce251c551e7e6fb8ded090637c23b9cf171d463e9c7fa879f1fd11a56757952a8cc3277488d463982660bd2073d4af0961028605080e70783132c62e40e78142099c073842907da58e2073c26707da0f042d280e701421adc68b837e8783099c878804924160284359859f01ce0a94015859309720b441bf89070b6e0b0c20d83c109a6202a073c0a10996039a284d05720b611fc82940e784ce028428480e68a5339640828e0485e311fc245905c81cf039c050829f0b4a0bc413380e719c20a941bc85288a9745948fe82c6882f105c6004529a1e2005402995648a1310a4b1c441b9d6e41546ff81810a510d0e35683b110221d640fa8d1c85e3282494f852303f2152a073c0a10996039c13385a321e20124017801300220a94905833301421acc2cf864d05fe0a7c015859306c22f842a491072aaa106c278866103f207ec0ff91af05e20b44226837907aa353c23085c70b4e0d0c1e0cd411852124c41a434395de17bc7148e3d0782020479f40e781421acc2d1829f054a099c90590f10666005407387730cda18e4ad882d11ebe0b1a11cc5ab0b5a28aa073c2a50b46099c905833301421424aaa905b20a6121c75b40a18c4e039c13380a1035e0a7c152823908520d0c77682d1055a113455a869511fa2ebc404853b26122642404cebd1e6a0c4c83544719a8e36421a1c26704720f3c07390f304ce00ac11c85a10b7a0f3c21480e7014206bc15282a70b260d8423890d105a20ea4226815b0cfe083c41f8fcb042e3d5c5d788fd06863dec29d87e5987e0772238c0e702b108e60738267014206bc14f82a700561694670920b21e2005411c81e310123f1417d82f92c6e4a7c2388205207e309211cc26721e2005405085a50b02482c670955d01ce06bc14f82a5054e19944f682fb21f21de45d782d1055a27247e040e78c4e0de414f82a501ce0ccc4378267014206bc67882d1075200ac2c982390852168466d83610c4a0f541f289371b46169c0ee885f18991a567e08da91b2108e613381af053e0a9c2d28ce1184a43c42c08015111e1f940f1847081cf099c1f682670056482c2d0805328020a7c05081af06f233c41528387054e164c11c815121aa4344057899d1bb23f2c1b08c6f01ce0774626889f0566572439c85ab0d2931be82a8f570566077211cc02b0b7a0b441d4837919e20e1c1b095270472055c637820f05823d5c35e8fd32bbe122c41a4f57a0aa07747df8c4c9ad3411c8278fbb0afa3e02294c8910a512ad655a8f8290130a9c0f182a50ef217744048ebd092641aa55ac4d3175d20261528f7b0bba418a073ce0320c6395c08280e6815f069c057447188e2202481149ed9b4e1492447c5250a3621bc6b440a181420b423b7d5531399199699d95108a533cbc6ff905b13da3df2269cebb111e3cca050c02b156a189c3b782670056167c2de83a90cca16dc16185a70d620ab42d1829f054a0d8429484d301411dbe133859f005616f41d486650b6e5004156829f054a0d8419994e90c4e168c2cf802b0b7a19942d386b107ca368c050cc252802164c3b7801301423d5c7e05065a416099a76fcedf093211fc76b5061898628d2820c5dd175e415a81fce0b21f253fc2cd4877840a21dc2254e0b889a523c705503b8b3643e281bc47b09264182819ce7d1e9e121c7aa50239dbe429c2438edaa03717746c84edf9dbe42a424090b09f9f3ba485e8487216937669e581ab1bb127b62b7862c81cf039c4f64fcda15642b423f90a49eaf31347ab81dc9f6304bc2f14f9d81e6113a1d2c3a505e93e1e0d984ee98df546ca9f8c6e880b00b40798404992b32544eb4f83a15622442ee4d2f802a01146974f6183fa441a669c3e719a53d7e0fe854e9b6f36dc81a423b937626fc4c3823b135d34969d38d24992b32544ea4f5b91de0e52710ce29090638827acc01104b53d5e15994a09e83054c1f488dc9e7f29b44bb8a5f27d229d272ecabd130e116455f49ed93e213e44f64aed82a62bb26cdcd9b1cb9202e5cf8ba71366202c5c84f3b82b24b8a78dc1e1235a119a785c46f1ec20cca784c8dd1d8938e606180d100592f4e12e8d0317a538be1a393ac9c17112c07b91489bb3221c9e54dd58c6a12e42f14da7840a07f40ed4da1908e056c1f7812f06bd32d641a8f40992b114c22c89ce98c72c3c5858a0d098206da427c45718111ce64278a7d08ae2a3a079c0f30e7131567bb82771bf11dce3458772963b32d489c4aff968250345a142678c3e099a4c7c453131d24368e08f5c91f316b42d58afe914b0b3c1bf44af844238ba178c8f90969099e1788267095e14a6164837e8a23568c23b848f1219136e7ab84831ebd12be17882670c4e12bc2a8837e895f189c17882671f9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bc16496030d7245141378993238a18a40fc84bb0cc213ac0db823b17c64e5c23e423b847609461e3895884773e3475041b791d24ad46eb8d08815f00ac01785a10b7a06943f983c907aa0a9419682e529d2168c17f82a70b260b4405783ed07ca10a42108993266a12c471281b921aa06dc28488fd1be2077444f936b187e56aa0dbc6bd02520942057c2d1005600bc2d085bd034a1fcc1e483d5054a0cb42ef82e529d20bfc14f81b7015e0e141d4882107e60b0c23e880b272e3be2057c02b005e16841ea81a5054a1fcc19682e505a20a7c2d185bd29d20bfc1e481b70bbe0cd41538425047624640578ec5111e1982057c3a91faa054c0ea80af039e075c163423b875220841f983e7058636d47b741b79ef21af43c6402f834a00ac0db83a30d7208ec0db86b9228a07ec0fc9195034a580c16483a305fe0a9414f859300560cd419695b324164714762812f005e4524309886f071a19342cf8635117e23342e385a72b4e13c425d83b9088a2f8c3cf93971e423a0a222c4450bde373c2418efd04f2374a222cf8b272e3ab21dccce715fd0e36aae852d1b3106de0d2802b05a20ea40db861b0477184454241b785a20ea40d282a50b2600ac0db859f0d6222fc46685a72b4e0b0c2db84f10976132c1f98c251ede2bfa0dbc1a5054a0cd4196812f24160b441d482ff053e00ac67087bb2aba16942c08821047606dc2268c250f32579447f423b8b4a1adc68b8d9914124a7c47d85230a99084e9b595e0836f0cb419a85251ae619947ea81d50a6e37ba0d2c3b9232a0b241d181a50b42168c152802b0d7216f4683914503f207ec0fe81b70c520f543a68d570426175c330860d04de08ec0d78444847705648ca823b1cfe0e3443e890c8477177437941b78772341c01581a50b421ae40ac914503fa07e48ca82c90746168c15282a7053e164c25d83f307ce18741f683d515e220440db86c907223f143b8823b2c8622ec137844b1ede109429446c982b200ac41d8661884a174e277851e88d30b1c4578860877300ac0d282d10752168c1dc84692752132c0ac96390bf2355c71984290bae0b0c26cc8f3141e11c66588fee88d30a7c15281a50b4616841dc82a70c3a11c416883a90bf2174c2eb8215058623cc507846903c63f1c2ee8ff088d317e42eb82d10ba60ea410a82c311e6283c2db859300560564a0e884721aa1b24ae7874d08d20f9426c90cf0d7a23f46c887b709fe1f9226ccbaf1fd511a66ab846888e30b449bc842508521134234c2d1075217e42e985d7042a0b0c4798a0f1bee433c35e8469283a3f1a234c7b717c611dc7f643b9805606942d085bd07720f26265935a877300ac0d285a107720f542de82d1055a168c15282a7053e19841e4881103c6177448081af08e10f2633088c3117211a486584d91f8a0f22234c91908d20b6c3b948b980a619fc7d8815a8ee710c423484011a721bce5758d7f11fd19862128429089a4b8c234c91900560564a0e88fb07ea152c3308a0f111237da1dcc1a505a216842d182a5054e0a7c01584bb0992188c1f983e707da0f5499a83b908d220440f1904088d323241f3933500560f541f68159108e435447d846919a606ac88890cb12622ebc5078d1c87730b441568425077220444f443b989e20b441d485930056056428788fb27960ee416185db21962ebc6db43b98772267447e85ed19690ee65d783b9243a3dbc58841a5834a00ac69b859f0031136645c8ff0834b0a942c9802b034a0e8c35c91450592513c8ca81fd0de6167c2de862907e60f9c1f684bb119a22fc0ac851d117620442258d13036e13646948feb0def09ec6dd46f3834a1ae48ca82c9054a164c67087731232230c3798dd90ded1dce0d291950d72513c16482a5054e164c25d81590a4a204468983c515dd0696152859300560b441d487730b3e1ac42de862907e60f9c25d84cb117e4cd41618c251ede26740d28a0c8ee70a9c6828ccf03c60a944088ce105a20ab414f802b07aa1eec71486b71a2e1dca714c2ad054a0a7c689901a999f341416882a5054e0a7c670802b02b2435486888fb2826432c6248e2912324d5c1638e6d199d38a626484cb199d341668282d1054a0a9c14f8e2926ca0ab47158773941e1dca715c8c30c1219849ad85250a3635cc666952c9c5334149b288c31232338416883a9054a0a7ca008159283a0754ab581cf2826432c22683f518ba30942a5806d0cc209cc5078f6f1e09341615282a7053e00ac26484cb0a4a146c6b98e29102233346898e2b141e31247e28d049c570fb46564e299ae6146c670802b23723412486c90d250e40e2708cafd0c25375e70892871bad384670881051cbd34e67ed8bbf09f22eda578c159102217721dcc9bb147e08845df8b9907722e32444d33110211ed625d8888881b04b4206438d89761ed2054c0a9071905560d581548ac70de42b140f781ee4b62272c0cb1a71135605584e48497092c26a41d7848e075a342c3bd0d09244e34b89128e9b13243a64469804611a24acc95915e13896924893509cd37de5d78d1c84a342647a882511ccd37c683182f120cd37b6868882303c510166a7840484a302641284de9902243cc8654dd99022521c86548fb91f64cea6d4cfe9087a3f9a6c8d01120163ebc2be8f729a9f0f747ce4993879e56ca4c8d0770ed2) (ReplayFast.packedGroup 6 0x197c01291d7023253bc931802b06c204541678b191c220114a5442cd87e6354c931802500560d8408a86930b7202e404785891c2205361678b1882670fcc012802b06c2044c22787ff059e02aa071d4fb06b2175c1ea40b991b63b8a055cd61165a28541b88b06804b0fcc015811929de0fc408a8025086602ac0a680e30172252428f859d117e2bc445d82cd1b250096055814d01c602e44a48119084a0094a7781330a3e107625c88ca826735b4308861b11b500962af8025083902ae16780b90232044c0a683f1022a252405580e3083217f421984df0a4e101c204802b0c82173c099808f005919066c9802b0232044c08a82cb05320aac9168047005a04cc19785b9042917f6152802b07e2099c16588bb042a0cd479d44198c821914120c02b07a9053605c80ab12920fc408a843108720534204802b059622ec97188ab042905361678949015602e40a6811507e210e42188583194200942fe84b1262639ec9fe82a51b260f542ea885f111224020d3d001272e3c920a6c3f1022a32840128023086210e42c18e7b0232044c462880d059e364c16592631d560f542eb855481c70b3c05580b912920fc408c8113022a038c3248ccd13d205341658930829b1d1c20c40e39b2602ac05c8949022a046474882cb01c6498c01591d3199a069c19a861b0299069e1f88115054a011c219895f016905361958fa31d5102e605583f11aa6350c2488cbc81570fc40a682ff01560e8c6a18d9307e6225c8b6891e81570b3c1f98119022a0b2c9318d930226083c0a6804512920fc407d802b034e0a948b6831d053610cc4af8eab12a6024c00d80ab110a231424f85fd096247242e3950f2a3622fc0dc88170eea02e412086c31ce6123c73746c3a54606dc36b85e90d7e3e848989096848339847c786c320d902e61208e5101721b5c35f8f77226240c2120c3bb0ad22bbc0db8e651c8639042b99131048215ec3854aef8ad2123c0db8e56902f205c7f2856911da123c0db8e4c91db06dc7274817a00640bc2479026834f05340d3802b022a0b2c9318d9307e2011430988f307de0b9419083d51232230c20585850b4216420d3c8ed0232044c10788c50056011440b8045034e055a476c02b022a364c0a6804512920fc408988ed0556168443585fd0036221464d84b091db0a7c4768433015a12ca52dc3751409254e4a9855892bf102c40bc08d005905360a6804504b625241f88119022604540158847102e0e8c1d3936f1a86283c577939719d105364a483f10232044c08a802b108e205c1d4869b0299205e107883d0ab206ac0e78ca0829b296c4239263008a096c4a483f10232044c08a82330b5e0534507956d053e205c6818d331a1634ac2be8d2c829b16bc4af8cf30556573c507814d1a461a824a4c3f10232044c99a844f28e2498c34f85b307e6023c0468a5b161a2fdc581820f12912fde01587f29607252434b85af0d3e04d45818470961b0fcc67f4a5b859e364a502ca0515221d2c52d4b0b96ba2ca4551874b8e96497a581c2cf141d2bfeaba8382845708acaec8bfe845708ac6364af18d621fe42ce8c9095df0bfc6f44aeb86d60dc45bf4477a1b2400480f847720492a3668382d0950b142c9a849ed806a4e7a426c84d10dd27a628c81e2869f0d3c13749598d125732490c959147e088c5cc41e1845a07840a8815312412776216842b0ce1095612a8f289327033401042559eee09546fc4021845a00824b2cedf204505de038817692b308941158a348c97176c3258208926317e430d8d549243320446e44678596119a488c475091642a226dc91109b6367a359c63f0d6619aa488cc6f1b3d243623c8e0c91ff55bc23048f780ba37aa478cffb1f92401478c83091a7d23a680c8e490a6a3c7a233c4670555232604c961a9173154c08d48af88de0cc2242cea71ff61214809488f92423d0a446cfed1fea120c7f2487d848e01cc01640eb81d621f242fc02b10bd21fe2dc8d3090fb5454546484f975223dc5d2481990fe2062404c56f22591f96015879f9a321e3697483d48ee7080409980a8860f0c1c79745df8566177a332c2b30cca08844ea46f3a4c6361a364d1350696173a332c2b30bbe299a330c9d313aa13d44ec4635922254a2305d3130c1517be64a948908b2213a2efc22911e10e961d2888c8a9b28345858b0d16062c3ca45944a8a6f51744fe452d92ca3cac5ae428985121d1a294c3e30895142601181ad053113ae6b49056888b27745cc43c797ee12fc52d43b995ca31f211dce11163106965d284ff175102be7c3851e81430f841fa402f877200bc05782670b4610a405087d9076a0b241d183cf08420a94153829f06fa0dec6f68159047609bc1f281a50ef23f0c1288808834b056401585dd05e606946bf8baf051217220d2d0b109263b6a057c02f0c3e00bc0d28267076e0b241d1823b06c20a94153829f00560df41bd83c70b3e16f413783f107ca12e405788cd0b72482c6af859f0b2600ac87886650026005417a8dd50ef21174a3a8d130896082c6d384b718c632e440a8e18878f069401783a3171106960d283b98c3e00ba1c6d06720ba121c75d423b805e0fb413341b793da51fa0d2c0a1005d02be2cf88be805f00bc2d085a3034a0bfc15282a7053e164c01585bd07aa1fcc6458335065a53a417285df0792)) (q (ReplayFast.packedGroup 6 0xd2e344834b0749198e35c837b1919197e9cb8be28c930b2c01746418d621a022bcc02f09590ffe0b4821909f608ec0a486788177095c38b86dd0e1e1db401d857901320ffc92880bb099a4fe231dcafd121e0d7231cc0fb0aa6016489645fda2920044a31825a8b9f160410a459d8856472a2afcbd329d915361bc8c488a8b3d648a44541a29209bc0378c488a7b21741394519908e474a269c63b250112e63048f0721aa184a212c02b0e26333220ed079036d042e085881b0cc90ace15983b082cb05941538165019612b49e2802b0c3e17c420e855d1519107601586110551105614e8fd685ef4f144174209804a046a0b2c165005e00949df802b02ca167c2de822d004a0b2c846887e82cb08240b2802b0556105420e82f7045a0b2c21285f70be24ebc4238d970e36187ca0582991e06348c74c4425919618fc31d90dd02351076b2f82c92c06187c42388cb1a2a18ec14c42f782ca4f14155802b05ed1056015841d041200942fb941c841305941048415004a00bc15584ad0c3e1092256c02b0839119e5d38ba5173e51344d9441583c627a4233859f26021052233c1650d62082401582ab095a520427284671d323a92256c4ad02ca0aac1048424895b1ac4015861f1d491096015965f05ef0b4414882bf117d05960b2802508c648b20b2c42502ca12b446b4165884a096c0088015082a0824481959f02c908261038af482cb187cb2f85f10c22078c32f86630c3a33340b2802b0412157400c91490b12184c17b84d8882b1ac40158414895b00840174463805e235a212d1b1054a235a209c29b1fc505960b283872396557c8b689e882cb0e1c1f884252cbe00ac39e83ed07ca104c15593bf08c60b440b2829105760afc1479335095a27a40f18903199a30947b784b910220cd43a3854c8973198c2e883d4895b0e1c015920b00a61464aaf843510d64ff495b90e288c7165c01085192415109601586b10c3e557c1f883872416105625c8021005e19aa209c02f0b460fa69058020870f035406890f0867f00ec9c7947c859b4df49578cd6852f3e1477b83091ed104660f2935d2639044e089811885030a347bc423b8332487a115c1591db1083e1ba83b082670db443d4119898a0f6c2568f61089d044e1ed868b0d2e1314a53408f89ba02e4219402587d6083c046860907e64c4c11d8025245a0b2c9319507063e0a5a046c37b1b250096046808f041e18241f99313004a00ac08c94ef047604cc1f88113022a01dc07d8813005a024c14088e9067e33fc31495cb0d461ae4115952507621d64391827f04ba3654166433f822a0234012820f023203ec11d813307e64c4ca7783f1067d0a060468025041e04641f9931329de08ec09983f1022a03ec140833f8c363654166833f24c60b0c69a93350a890a0604680250056023c10781190226204c016823b02660fcc1f8811501f60a04166833f2bd6498c1a8882c850304641f994ef041e4c4c0128d94841f009408c83f329de083c6ca820f004a04641f994ef0502137c30d860707e6245401583d51d321092140c3f30e8e05841f4838705fe182c30383f10266104c012802b023253bc11d811500ee223c48c8a470fa61b5435c95cb1b0223c41159525011e0eb4a6f875901261bc43918187106e0a0418988ec88270fa41c382ff07e6187c209874702de182c97587788827083c012811907e653bc6ca420f87d20e1c17f91bf047604cc1f9802507e20464089811501f6354c166861f09a63dec107883d0c1618e4a8b8620859b409c7b88e4d1ffe402419f8569007a51fc3b1876b0d7e1b7ca0393ab08760b321f4c3f3047604cc1f8811501f60a6c1678d9307d2409c7268fff1f5a15a42fa43e982260fcc012802b245a0b3c6c985590476046408a829b008e53bc046853d07d2156c6ca8da30512118c20a43e98056230c48c889707aa164462d82011b2a246446185910c0e0fa420994bc8a7b0a6c012802b02320fcca7786110c36137c6ca891508490e1e8df8025005604641f994ef047604cc1f88113022a14f41c382330ab20b2c155828321fe250468e855f0b3a150477a825f17a916769cb8e4720061ddc7fc455f96e62dc42298b6e8ab31ffc227453d82320fcca77802500ee2e945838b7f059e2e4429e82cb16c50b3687f8fac847708ec1f983f100561ac4133859f0b7a324211dc11907e653bc012829f054a04cc1f8811518fe16943dd955d0b02023c13382891b2a354c74e82151bc104ce012811506c204cc14f82cd18fe1eec04782cf0596498c11d42cd859e00941f982cd0c122c62166c36110e202aa0a6cd8106ea5492099c025026618240a641338596498c1b083f30266009431486b9163202ac62b8297823200ac1f988970226204c309820306b20b9414b83f1022a0aac18e8ade852f0a6c19a8559052e0f52099c2cb24c60094015836107e6046408986110c3604cc1668d530abe113ca9c8ceb0d2616cc2ea80e3011e02346d18877115223140118d7a8abf0fcc1668d530c3600ac6aa8e9b0c22498c1b08025022a0b3c58c80ab06b20c7c15542cd82320fcca778025059e0b3226fc5d51b463652212c3f3022a023c1ea88db051104ce08c83f329de0d84012813304660b361b08b1918ae3652099c1330c3600ac1f98d531aaa3a6c1f98d530c22186c09982cd042a) (ReplayFast.packedGroup 6 0xe8e22b8eb685bb0094ab94211a3360aaa106c9f5029e28320ffc2dd109101ee1d6869f042207fc21f87f500f60a8c67b8caf075231841f283ed089e354c0c08853278901ee29983ad07e231dc28a8c8707ca31c421f820d07da354c34d84b704221a7c22781ff1a0609741d383a30a6e10ac2118c8318e614ec21e812900f6105229bc3ad07e214cc63b82110d3e0f94227824d03fe2fe4ae545339a0609dc1d6820d07da354c34d83e5096e07fc0944515887e4e1c1d644d58ad618b20ffc68f03fe349a240c8f71f1214da22dc41f0b450b5e45982d711250eb61d6843fa77e0ea61d483a3004a0b421d6c0b10fea0a8c64b439fa73639da192c067064700948ec43198c162c72144c07523350486079844a80eb01d4090427d8c4e4b8a122d1cb1b7501d602a807521e1081e70281b3883e37f203ac07507ca048631383251ae901d615182a511ae1204313807500aa0f5c1c18319064a0934122836105364efc0d9841f06fa0de41448323118a081c12e82c30a7a09cc230821700b218ac255963b024209f428a85ea84fb09f40c08e0908f2380213ec39f04fa1c9c39287530eb60eb44fe843f14c90486701812120aa395c019810511aa224c7dc4207883e081a191c4810366107c14d862707060c9416585fd040f116c249853283670c8c3138383064a15f203ac3d70902189c103820303f201541528319049a09141b0925905361c8c1be83790e8e235c46281230bbe4cd403a825d0586118425584d5086a13c40d985eb825207743328c4c8367380c82a8e57020a17bc8fb89c680eb081410180750cea17ac0d9894f0a3e10d2391c62729dd199665195468c030b4414d82c68b9b33744fb456d8ace15b481e448187ae189c1fa40e59176039424c84812171167646f88e50f6a125c85e457d99b6124c246906a8a6741447de8f85209215f482d445b9efe41548268fb90afa41121ebc37d1b250246012809087070a9419283231d82026c313837d1b2637147388ecb07ca3b7476883832396167420f8e311daa00c4082809907ae4f421c1ceeb09163bba1a0c6271b81026e151832506460d0404d83f325c50d061f8809a837b0a6c749409b8646026c7588e2d05363a4c2bd8db9064a3b0418c8e970b96090c2b381bd21de51dc15685fd1d0e09fc16ac3e51d6509fe1de8532837b1b5c8bd8eb681370c8c716829b1d2636e41928ec1012e159c19e8eb6806b00d473e80331ba101fe1b6825f04fd01ee69d807b05fe29f45ee836d02ce310c4a189470b5a097c1678c090d5a083c3ac87550e461d148ac827f04fa0d041a282b500fe15ac2e686010af61d9a03dc07b059e302203dc02517ba2eb453e8c4301f6251c0de8ae91a76059c1b6883700f601fc0a386ad041e1d6c3e6875522b21d643a285ad0706097c1a082b505aa469c04d41bd94fa310c356820f0eaa456411682cb01962dd4901913e83770de4309409b8af6548c04d845a823f032c010405b9bd63c5c7b5873d1fea09dc4044037812e15a419e83bb0af606f40dd8031221e16643e780370d4a1d8c07e90ef28ee16b42e187d103ee047c02d8ae68b4743c400980151b05099613288d8836300ac0d844fb8b122032107c223041d08ee27d823a803f007c4a4456189fe1582271c5a309c50d2e34b834a80d701ac6c645df8cca14e42ef4137804a3102054c1370151030601280c085cf00ac1734953999209ba1add4fb06b50e661cc8da08b3315a42cc429380560a4a4a4c0111a9d25060158f5a9263568c710491f80563a9248ac4c91d1d048e0158122920718c427a84d084d309a4a03484b8a1e212a334c0190cd124063338ebc8ac30894261856091ef086410d821d12e9233623f8dbe8b3f114c5e644e38b3e00bc01282cf09c6099c1f6962d21e2482c9c38011002e0b2cab9925922ae452414f91af0c3e229c1bf8cb70c120d7c6ca8fc50719138e01782a502ca0b3c47b80ab02b200ac01782cf0b3e1ac454585bd09c62334314881109e212ec4a248f7805600bc15380250b3e4efc4534837844653dc41b48f1805e10e2476c10d22c61e8a474c4f1086a13da1cfca19143628844fa839f142500d601a803f1b7923161be82d0821708a4942810a917f22fc35686a9187522fe60086a518050b3632882cc917703947e74897a4d645ea442c03504a643b438784571b8d1c2e9d1910b0e151db60c2827b13d9155e263874687af1db435f805f087a155c1eb487f8d2651b4a34487b90f63504816487b90f6407c241900090f7433423f8ffc8b6b13246b144d38b6a134a43bd2b12b3a0aa23fac7f5278a03ec08a82a317f2340c6ae8c6b19da017440447f58546187c9e2802501f618746a98d0317ea033c9058d4319da010468687170da625346338d03251a31aa17bd1c5004a0bdc8b6802f0556074c0e68477a78a1fd217bc29f053a341c8b682ab05ee0fc421c8045004a024403491db21aa0b4499a828d28160d5c58c847725a230948678d1c88ef0bdc1f8843921aa00948ed916d05560b44146940b06ae2c649b983f308ed0bde01282f690bb0094017483d9fea3fc43288ff2905f182c237482d81aa02d240bc4f112722d5a409c0b10211203615f85b88e7b23dc7b5470b80764eaa361ca8b1b2906c60d891ae8d0305240a58a948cf30864a84460d85ca18320a6c14d2b95))) (q (q (ReplayFast.packedGroup 6 0x1dae0018d888e0f000c38341f7800607da365c0030d951c2600187088ecf000c3dc4765849632722cec9c9128903de3da88df0b3a03dc7744763888e0f5239ed10b27111cde2c082148e530c249cb4725898e1adc3e947239892283a388c02f052a0aaa385c6090b5d1b7eaf1837506d22942364c2c306950e360039037071915f62be80068d7f0a7467e81da8d43089cad0469f8ebe56a223fcccd0b91039623f80e52b823b02185c30b22760c243eb469ba3323b044668dc288ff03947e78ec108fe3b82347c147000d1a364c68adb08ae2b8a03dc07b114d19ee03d89668cdf01ec43b408f80f6023a0f0c07b03c1199e03d89548ccb01ec47f464b80f63d02321c07b15d918fe03d8f088c5b01ec7d1462b80f63c2a2fec07b11b917ae03d8b888bb701ec77f41d180f607422e8c07b1e29173e03d8dc88b8f01ec71945a380f63b9a2ccc07b1af5162e03d858a8ae301ec4f9453d80f6236a29bc07b1a61149e03d893683af01ec0eb40bd80f602f228ac07b1211129603d84a48a1301ec33d44e180f620aa267c07b1045127e03d8820892f01ec40e409f80f6027a230c07b0ee1111e03d85d0888701ec39b443f80f6517a201c07b0d410f6603d868c875301ec2ed413580f604d21a5c07b08c10aa603d82a8842b01ec10a420180f608021a4c025241101b603d81cd1896074c036426580f6092474d40f7892e10fa053c07b014e0a6205cc07b0c4602e2073cbe12a5d02a652f80811659023603d812f06361894313824907b20234073858909f602a402983d5075203dc0fd882281ef01ec2c4826501ee1dca132c07b063607e41da82d116ee531417c8298815301ec073831b09f618941ec80a903f207ec1da82d1298a0562054c31b01ce13ec31283d9011a189c054844307e9039e03d862506361184402863f01cd03de1a48347296254c2073c07b063604bc1a58265100a1b2432540a980f60c6c31283d9011a0a74097834b0c4e09242c484fb211a0b441bd81e5015203dc1d480e710510f6603d828d057e2012046c07b004a364c8ec808d076a02a429343cd9abe2a2c24043a9888e03cc02983f4874f089410c8ae08747551c9068c36843b087452f4381946e0d8c524434f95d6330219ec1b9029236b451b433382d21abc260942685bf01ec6ac42d7880640ea16ac48f09223b0213ec07b0d121a4434b83971009095e03a825a837b01ec33383a880cf0ccc03a832e807b01d49164007807a3ac40038eb7037a3ad4033827d07e20fb41f28db91d763acc21e8e0b04ae10ac75e853b2c72279c5a4808114f9095e01e8eb1037a019c75b8eb507e236e470583e51d6610f413e8b3b13b6020453641bd807a3ac4861800681373b1c5a04067807a3ac40038eb7067a3afc0338e790ad63a1c1f88db918520f94759829d1d2615ec442891c800f00f47588e2d000e0fc46dc40079d6e00f475882d500ce39e419e8ebf000e2dec13d8ea300ee30a412b81bd01363a4a0dec05f077a041419e8ebf00ce39e40038b7b04f63a8c12b82ff00ee30a401d857b234e550c16b8381055a38bc74b409b857609bc1a3861f0ef1001e03b833d1d7e019c73c803b007a3ac42b5870f0e2e1cec36e8eb7020a4e14892917b000a3ad40038e9307da44b461483a70576473413793a70b8e0cdc1a3838105be3a5a033c33d1d7e00f475880671d460fc415183ed07ca36e414d8e2d1d6e23447598e93020a00c402f889680cf026c8cd403d867a3afc0de8db9007a498c15680671b2e3a4c02094371c5901062b48728807b06f46dc833d1d7e15a41dd8e8700820a8c1f58e2d05363acc01e8e9300c215ec1e685990ec61dac35f8ae70dbe501c1d1800480833a1c2848eb30ae6018473c80410ec61afc1ec849f1d6e507c75a834f037a0fcc6dc434f9d76133c75c833d272e0d3c17f85d52b3617e49b884e10cdd0106020833d22fe3afa284c1bd07d636e21c1c02b07aa0a643218508837b0e0c73c833d1d7e15a428a8e2d0f9e1dac36f8eb722f606f2299c6a5231114561c182a31cf110fe24a8ec087070e0c94383ad84f63a8a1c1c627250e09ec1c18ea2874f09f4751827b11a225b21c1c3cb1e910d3e1e592e284fb0cf475f80fb069e3ac42b483831cf200946dc83a71d6654dc13d8ea30c3e09f21d3c0251b720b2c1c18e79067a3afc1a78eb101f6523c3b28e86870700946dc833d1d7e0d3c758856901f60a8c14d8e2d203a3a4a1a7c07b067a00ac0128db907ca0d3c02a825b07063a8c1f68eb71d7623441d3831f0c22186c3f98e9911b60b2c6f18db2874f015412d8025023e0e0c19783e507da246436a82d3059e015412d80251516235c4618d811ae2033c16e925905361d1c1cb812908de1fdc52d434f804a36e4759805f067a39e41658ebf0ad603ec1f690ed225a3aec743827b04de3a8c5f2891506f20d1c30f83ac867b3adc19e82a71c590cf61a78eb1053e0a947498e79012e15c419e885d1b710d3e15283f1270e39e46dc83e507da38b47598ebb1d6e04141d3805f1d8215bc9b08ea3005e0b2c4048c290c4a09bca31834f14664d3c1a383ad8ef2196c38843a79d6e0fc46dc810501620f9475983ed054a39e4017829f24b2008474983a708423ad421e870a874f01ec01583a71d7a24041d4d3012aba173a1d3c4f11506138c27b87bb110d) (ReplayFast.packedGroup 6 0x9c4214841f0a62381a138c27106c209341f683e5007e14ec3df86970586378a29dc06b005619142ac853a8c8b16843f9453b886a0aac15d8cf2885b09c41b0824d00560fb40278423222610b46ff8e031bfa382c702829d018e14ec1f28dfb105620dc01f843d175a0cac23a92b71c0109c6704830f04e236bc0628423085a10ac4ee8dff1bfa382c7038e050ca22ec42c3c43d07ca37ea138c2711c0e10a41f68e050916380a138c2711c0a107c298cdfd0eee37fa138c48b07da380a11ed20b0e2a078c8ee820e807f00ac2eb83d5007e1efc2fc869704e21624ad781650c3a28cc6fd8319225e134c7018e010a62001a01fc03f0642001c01585d707aa187410a8e030c8a555404ec47b1c0100fe1908007007e0bfc01585d707aa08f434b857f04e21624ad785871c0e18745198de500b223546fe856b08de027488c94851c01134e17f830f061a0c0470480071bce1efc3f680112b5d0d561268c3116fa37aa1a8c2c905321f5a179c02f054e099c832802b004a0a240d783cf24b20a7c31383e526c62a0c1658ec52a3654fc59e914910e6094471d82f2855f184c507420582b2516c751413d840a098409e880c848f06ec0b882af020f154cab940bd802a008c00e9441020e091c1ea861b0c22158c68b853d2292134c2fc406f991e1ce2016c0bd005a01bc1a6914904e60d541a883c905920cbc037827302da05d48a480bd069a00b4751886b03f6058412389210fee196c0a487f510ee2acc5cc8b9b1c721aaca358e910a861e943cb8b8b0a1e251243bc877161e2ef443682cb137521de8fb87f58fea3a8a3fbcea3147e20543fb87f589e21fd41f688e68ccf113c5d740bd817a00b4037834d03f6080c12395af04e6187430d86110ec608543df82a907720d44270864529de3f84195851f054610d48e540bd80de02f40ba8272817b01bc139806f2b5e0d5410581fb048e199c30d80bc8ccf00b41a6861d08e10a1612c85f8805b01bc8a48d970256082c0fd8247059600bc01682ab1c72199a016c06f04e60d441aa81751b2e04ac1a68247054601448b68afd005a0a141f68629118621dc1ea840b239521de028895924160f4498593ca850b45b41a6806f10ee09cc1aa8629048e04ac0288d9705462bf41a88175064a014401680a1050a103c1ea93cb12b121de0379149069a09cc1aa916d048e05d4161820b03f6188c05e888c90d701bc139835122920bfc1a682c30f7e1a5417f806f22920b0c3df827306a20d348d890ca8f7f091c2e346cf94be29dc3df8a7089cf297c53b86cf14e109d6a658159000d06fe13a8e6b037d11de0bf81812049045608a84768563139ca3682b08f035504a1a899c8e671c243d0412d82ae04ac09684a5195513b617f8780806700e40198dae89672a2c01744b19ee640ac79295a51be904ee7028f3504f63fc2062d113018a574409d40c5a70e1c54861802b07da0f940279313018a12cc05189130962546c4378066896700ac027829d106d0316062886b0966156c39995552392019a09dc71501aa444c861802b009e13b409d4853aa7e214a09dc04f054656cc38a89dd22260fc41f682510276019c762906302520de413992dc8277013c88990c307da0f94ac3813a90e71864a6f44ed89da2284762885388de019a424c911214e11e4858413b80ce039409d95550bc211bc924931305f920de48994de9057444cae84829a66a3492411cd1f12c1208682c881d8ca2415a406c2eb00cd202611488ec900b0a44168433f8ad60cfa3f8d30321c11a3625f8450868b097c3f0868306890ee6308853d0ec50e9e88d83e08427084c53c433b82d2531a107c68d2b2e27fc54d83b90d1a14e41d383610fe22b342538ce523ee0cec4c6820f15ba57a416d837f031a2b92107c68d0a720e9c1b087f1159a129c672833b131a083c57143b9867626341d383610d1a2b8c3f88acd0a72129c1dc8ce48fe3203419dc3a706c21a3457186ab08b20cec4048acc874f2b8c34689ff074e2b143f88acd06d648043ae87ad104257bc4c687f1159a27fc1d38ac506d62a6c40282cb04de314c55748058d1a14e43f88acd13fe0e9c562836b094e339457184c9041e2b723f8c3a7158a27fc3468ae3059e263422c82c9103a2a6a1d3c7f115c60e9c402880c874f1a3429c89ff074e20843f88ae30d5652dc164918d155d1fc641089ff0d1a2b344148823159a27fc571868d0a72339422c898d0773132456e8a9b041f05a43558539041e0dd43ac91f70ec232fc1dc87f107a6063436a482990421824571868d0a7221cc4148ce508b226340128a9b0596541c415948f06ba1edc1519572905703bc36a8ceb0bae2462414cacd104227fc3468823894e0dd454d4821ab2e1a3657089ff15c6357c56686ad04462a6c1ba820f0eb21bc4545898d01021a340898add097e4982346c98d15c61ab456d868d103d20762578aae901b0b3c4c6480986c20dec4ff8ac515360204a5d480588b2357c57047f79a8e28d23fac48d093240a23e5c46f0f9607923ebc02f05551ebe3d790eb274505760288329296605940ae47cf80c6019431f47b994220dac58a47b580362c02340cda30baa52f2106c68104191dce13585628ee341647978e530176412a176c02305da0a621a9c35304e6007424b455da1d257ba01bc2ad062a1572001c003006d)) (q (ReplayFast.packedGroup 6 0x217c6f7938319c213bc21841df865a00ac9b283e72a72185c31185cf0cb20b2ca8783a8834f187401292592ae6078415282cb059e0bfc1f683e701f60cd4196812f03be09bc0d387750992132c2378213101611f427f894b1d3e54d20efcec5229206ea0d3c2ff07da0a940d3802524b255cc0f082cb07ce0a7c13781df0f76080411a827d1412094213ec32d07da4e0c43d4201865a0a7c21f80c12b9e282449a887883e7056401292592ae608b410080ed09c60fb41f3829f059e0a940f9861d073e4d9415781df219609f41ae8cf083bf231c32f81de861f0604a894231825e4cba0e1c23103850c2e28396388387131ca7741bf861606fc18781c28c2b14042828bbe8aeb18c418843b7876e364a267d25f2946495a193c459046e07d436241d383ea08da0e6c23b0cfa0cea0bbc575093d04ae5bb8940822b208482d409f92ae0234678406d8c3e012c03696030c4e4ddc0ec838500960354878406d8c4e00ac036832703a6073408a86270096027c105812b099e0de4062817707e9027e30c804b03a6073410086b303a60734100802b009605442d8856505a101b6389802b03a6012c3a3809f1ac601b49bb432783a6012c1938615099e1ace1bf806b07311a7e4248fcc8d1303141fa46479262229a320c29b0669182e13382aa860f48b41834557a16642747aa833f1cd1144e32b869f0fcd0ffea38844b081e146a1a1c37506850e2e9d4815886a7191c451433b897e0cea13fc68906a508fe11f827e8147004c051421d80221ed210cc2190439007e00e801e839706e40e5434384460d0a188c4bf07fd07860f09480860b00ac47d430385fe3762024c0491a5d077e4638f050ed223020e1c305062239d20dfcec11fb20c0c1854173a4be4af40e3416f837e29cc0e1838b2686077c52f8a77041e473c4218a7524f625dc91c8d7d09763654083c02501de490c0b78173020d0e2e1c581df14be06fc5398a7524e248e44bb8d7d09cf08b407780cb04110e2e0e18a77037e13fc539433d81a22f4c0e984ce83bf0b3c0e18a77037e29cc4bb8a7505924aac51441bf837e1df40e18a770782083c52f925f0eae1f143aa9159151625dc19e81bf06c229d435288970bca1fd432b8a710c66077a19ec1c314ee0f04282820e837f070c53b83c1041e357c52f925f0eba1c0428281bf14e2139c36784871845077e19e8a56837f070c53b83c1041e14140df8d5f14be497c3aa9159151625dc2658a750d4a0cf452b86330716077c289828309263fbc9f4837914da3de4462433d94ea2824a37833c837f0f040df820e85c300fc6e641a983520b843f54523841e056440c433d8506461c51441c382ca070c52b8523067a12cc35941c38aae070a19ec1650c15070e0b28a7514e61aac421820f032e182c2fb85f1146e0cf40e1850122a6093c3d38d1b1b0247846a683db1049182e27186408aaf12cc2568523841e17dc0dfc159106d06bea51925e823f020440f40bd80a619ea00bc1af017a0fc41f283ed11ae148c87891cb24161c540088017023e23345398a77142a13fc7b791491d1e0b2c99a8d950aae42aa08fc60b2ae60b3c165811f0bf6452410785251d9236540df8f268c17309467385590ffe01ac16d8d950f6d155e90584f1184a233453a8a7314da51344bb4523835e02f446b83ed07ca574435b94ef078200ac0fc81fb0aae482c87891cb0a460054255860b0d2e24649dc84df1a01182e10a833489bf14f427740bda39602f2250c9c317b211645ed40bd817a0f941f684a10c162f940558fef1136360442186d501de33ac26f891891370fc41f684a1241602ac467460b89420fb41f280bd0c163174905820f0156206619e8ea28c17354461244a187da0fc405e8d5f059e339c6898d1b06e63fbc9058ea3030237aa05ec0bd1abe0fc41f283ed0592482c07388190c160b3c53a8a7312ee28a46ca8cdc817b226c90583f107ca0fb44668819015628543058fef200e3dbc53780bd09424ee4809489ba416226c51b88cd87e222ee1f680e69033039c40c8a368fdb078c3f641af805e0a9c15282cb004a138c92c955d0b4a06bc0f58581241643c4a408011041e4524259852524ea13dc1e292dd2b95028e01180a310c115be2b7856b216522ce7f784911d45229e707890d1c252286113822114d10e063198576869f33041a783808b1b443405045898b1216341a548979632224e30483c8910b141497f47b9948a1ee459146fb8df62c4c5e1836716422c543a88a9690ef37cc7f7466b8cd61492407d46d1d8a22a2218c431101e10ca435c15902ca420241bc33d000d2036012908c8fef555414547f5844e17623f6c3c5041d18a62d186288f9f2d04539837517fd1ce6992828d1d09176635485d91271196eade90f08c934524496453b921e0d6a298c0490121134e2a88d92892b1f3c048442d9c8a00941f88e51085a38d43eb8d8f2c4238fa216c3f31cae48b424a842d000d12561f88e5107e6124472b442d885a0fc4728442d8652123c72d423d800e3f1c18683031e1d057609885d502b9039ea9780e714a500fe1268c3104f608f42168c35060200fc6f3442d847a38241878c3284e31254702423d847a09c4704920b07da001c2498e02847b09c41b0824d241608f48788011007e45246cb832b0c92084211ed113047909c6269842d1b5e) (q (ReplayFast.packedGroup 6 0x1a3c03744a181c211562d5915124b5042e0708455021511f69b9832a88cf18741fa4463899257a2221c37d10e21fe446b44118a1e1042216c1592bda3a8a214c0b124dd04de01585c1026d10461ed840119510ede0a48006875f0b54b13431780da0562080c1010e650a861b091951a0e09d435282a1060e140c18b918108b246341648a2306da2d8218bc9ad06da25c2183ca3f06da2e12150c9f906da2ac213aca4106da2e1a112c2330af1003639d94450b9600343d942098dee40ca0edc159116a3a8a0e8c5ff0ae612a20cac4572285063e0f988d6826716ec327876680ff1ae405b40658266010c1f9807f0aa2009466f8a7b01220b4413080d700ca07449ab4133804a29ec1f9807f0aa20094168818f245a011c0998773237d063e42e8859026704cc1f583f300fe154401282d1266a194c87f8b79058d04ce09983f300fe0fac42e818f085a3f9c7f48feb1fe60a847b5418f8aa23224a7741838156148a099c3f309a601fe0b78025030630941f5933500ee339c0ca84a102ce0db40c7813316e601fc39091590e860d120c7c16f06da059c4f089ab044a01fc39386f50986063a099c45916e2037c0994195804a060c61283eb266a0b4493183f300560dec304866306b2184c2eb8f668307060c048806507e60fac3a38d9520a9064607085ab1011060e0ca83f302de011c02283f10322076c43a81831cfa4a1c1b9939683b70fcc82a41958c3e0114021885d0fda004c00a8047032a0edc49d41958fda13c46c983b507d600943ee81db1b4e216c2259603032a156c1a8419585f60c1c233419191663fea0aacce718a103460ca8a1f03222c7c0b380d116220d9ca018b5b02aa2cdc10484288353065450f8191163e059c0688b1106ce500c5ad82091a0e2a920aac195143e064458f816701a22c441b3940316b6052c1d586a9062e32ec1bf8aa509764d5c27881548323287c0ca80d1162206a459b8317154a06442658274862f0dc42f6814b267e1d643a083170eae1f143ae87010d5214141d794d50886200213ac1910d6e287c0ca80d1162206a459b933f0eae1f142f69357150a205a0d4c19106f646520c8cb5b143e06540688b110ac21ec43af933f166e255c13a40d181a210420aac195143e05544d182210faa1d743d6856116b61d5c3e287590f2a3fc42858b5712721794392868d16a503460ca81a916b606445528a1f2c064cdc59b40c381a2030c2b141a983222a940ca815513461dec59b86a903522cac319846308fa0d8430483c90bca144a23ec1950c661dec59b86a902aa268c50f82210faa1d5c3e286570bca0de44494463832a13e45a1865516ad06a63bd8191154a05540d482d0882306542088b37292e118c5ad94932539118e0c8842987822a92208c1912c062a920c8c195143e0bfc45888ad005610441048b5b2926158476987a71656454c0e381910f3d104650f819502aa2cdc2088b2b02e606645ab946f05a110460ca8a1f08222cda0cacb5f032a0554231419596be05940ca422f8d6a08bc21444438c5e30aa21fc4f5134110a6164869c841306e4b2e819584ea287a0aac155059e2cda0aac15508522d6a0aac3ab143e1abc261815506c20dc4a4b8b11032a2a948fa91e116561ea43d294d10f2a1e5c21f8b52832b287c0aa8371162200ac11680cb0b8208220aac19509fe14042798154832b065450f443f943e05a435783ab10d247d40e6920716222cac5ab81b5292d10a611a86b7143e153c5a1924b2596141c5528b5f16ae10860cc81728823065c0b9415596be2a940aa8b56870b006c20880a0860b18142f143038022006c13585ae85e716ac355931a85df273c4bc836b138909f62ad82ef0531099ea9f83848403094496e41f3827600ba0f5c5070a9106f66cd8ef2834f4ee4457417791a6233a09dc177005604ec221807b0276110c0bb8075005617ac133842908420b2c1f282f32a72189431683d482ef04ec30f813b088605dc13383ed29060bcc2be41778276059430c84b30a6e169c0ac80072bda164c167952702ed04ee0de813b034e0a94167802b096618442de86050c1216842c18a0f060607ac69f8fea837b138c01282cf034e164c2d3857f2aba033c16585b9211a514410b8159000e57b40bbd57728b504ee01581a70b8e138c09d936503d60b2c0d38025005605dc0678429037a07cc4c984b3150e127a0dec1a7054a009492c9573059e0a7c25986f3055e184c42f88891a3a576c584417789c604ec9b281eb09e20b2c0d382a5004a0b3c14f85930b4a33842c084b302ee032c01083052ae6254ca0982af219616720bbc0250a3a4fcc504895309da06f209dc2cb005604ec2ad85810b42160c0f5873702ee009413e81a7054a138c167859309660804218d14927421bca13ec0cb0b2d08060de899d029a077eaed95ca837b213c69f8f6f124504ee01581a70b8e009427185a5187a069c0ac84b3054a20440128c3d034e164c0de83e50bba1b5409d8922837b17747b241a789c60a9c01581df0b421fcc0ef82a5037a069c2cb82cb053e0cd4196812f02ae3b141e79149109a0e120efc025054a06f42cb82cb24b255cc2d2955d19c21f942c08215066a37bc4838612837b06f430e81de837b00ac100864503790806259802b26ca009414f8335065a500416586f3048e0a9cab9925903c2) (ReplayFast.packedGroup 6 0x17cc0b7961705ae25e20bbc0290c3e027416780c3042a022404d81db0c3645140fd802b0c3a11640c88201145628941b28a230bee1ffc0bb874d01ad08560688a0b12da08062d680df08b220220edc61d1c05030e04d8029013a0b3c044826f0186076c0688a0b19ba25b20edc61d04f23dfa0d3c5010056184430d86ab2c2e150c3d48795034e25cc4b6897b06ca1ff4228897108ba25f426f87f2834f186c66e93e51456169c1dc90f881a725ac2e68a068187187c04e919500520b3c01580d30146006406b8c4c8147186c04e861f228a07f40fc8217232a00a468382cf00561844270853d25d2038c03780c30cde313427880a2818701bc01580c309e224a20bbc61f013a465401482cf0c3645140fe86110a7a038c03781f925d2085c683802b042a0aa42558a030187028c42a80c281c716cc87c40d38136186c04e861f228a07ec0fc8217232a00a468382cf00560224308861d096e12d401783e507b617541ea806f0a7a4ba406988d70cde13c405180d114820d9452840d380de412c81a83bf0912030a04dc61b013a187c8a281fb03f246540148d07059e00ac044826f0c2218742f28fef01a617dc0f987f30a7a4ba40719147096e12d41f583e51bd6026c261806f1fd5026e04d806f13de3df204dc18101363a8cb1e842e81f32a4404089f081c704a462680d7127e0f1c62781970d4a18cc7b5857712d1035e25e84c312f62a249558a2c81a7187430f8fef013a465468382cf005605642e381db085a3a8c2d3848d27ca031ea90814902962af2061cab5014621445038a932cb22972051c2392659027601482d10112027405180cf0056009430d861d03e6030c21983f522960ee2061c025019e496416e81f30c3a2f94137861b0bca0f942fd80d30186031c0f087b904261dd4a93863309fe4c449878129149a0772069c1f311ae17c41328210818f187c1f281f30056184430d80c30be61fcc132853d1e01030e16f88290421028e30f802905a200940518deb0c3a3fbc0f9809d011209bc061937f018e482c8cd8ea303023dac7f9823d09aa3c5a063c029011209bc16880a30c3e00946f5861d01f605bc7b58fe502ee25348b68f168187187c0128deb0c3a3fbc545816f0302130c7518b410652576a051c08916310276015802905a2009407d808904de187c0f98a8b11de06b410a809d0bae435ca9e82650b36139417f831f0bee282415582510a3e033c2588715029a377c4c8409d87260e5414e84fb03f22032044c0290c22186c30f861d29f6541c2eb826507aa138429e8089013a0b4474080a325d2080c30985450556033c21840a38ae2254c0b6835c813b184430f861b013a201c1ae409d8c22186c30f8953228a07e497440898c36184430f94fb0052541c2eb83d50a7a099430e8c57063e17dc1718321034e02741198d07228a59740fc81fb03fa1f5c277861304a224bca1b91490022035c0448e231b850226051806f0d7a11dc1d680888147405c8558f5304f604a204ec0290c22187ca83831f0c3653ec2eb83d509c2099430e82d1055600940678431048d00a601480e3018e1c5415683150c3e00a406182150956187404e80d301c61844181800b0546028c2e38015009631642c640c3806e0b0c73140a38052038c30f861d0c220c0c00582a3055a0c5404e82150956034c2e385630186008ca8d80a318b231941fa40d381f243e2063c61f0c220ab418a80d3018e16bc3b982c30b8d038e014809d01c607cc15683150bae09941ea803705560d4c33940e38c3e07cc04e8611055a0c54263861b06b23124161850915fa111c14282aa813b0ab418a86110c36187c1dc853d0586038a014c2ad062a00a44778215006e0afc8cf4029859200a41f59335056246fc032809d04010ac6308861b0c3e187427d862884030fc416587d7001603540318ec509d900a630f82cb013a186c01482c30a1209cc223801d05fa1efc3eb855f065500a630882ad062a131c04e861b0c3e1874014820b01f20af41628215088e0ee42e384ab040212d4786847c84030b2c3eb854b08ce20ac889838704a213aa014c61f0c3a0b2430882ad062a131c165809d058e171c2fc8a0f0d260afc2ea80290b6e1f5c10083e507c24ebc23842018c3a187c7f785f90baa0fd44159113070e0ac41008128805318441568315098e0b1c2fc85d50c3a00a46d142c7855a0c542f987f304ca19d2014c3e50c3a18441568315098e0b2c04e85c721020afc01487d72862138a04ec29b0596142c16482a5054645b4156861f013a0b1c10580f1058a0bbc6f58e451fe63e9caa18fea85df0ab418a82150956186c2238ecd0c22187430f82af063e09640bb846908d61a041f284dd02dd027615683150c3a0a6c165850b059245b430d827305864384736801d042a111c1dc90c9095611cc1778007013a380a177d16d05461874152829b09b2001c289847b1cae41540828c8505dd144e8298e5520be550c7db44d98c3e18747518fef1bd611ec72590132042550c7d542c7855a0c5430f861d058e19d401b87f30baa175c10884d88a170ab418a8699245a011c66f8ddb0fe502ee8068e49203202ec78f44ed85a2138c2d182c689c7187c30e80370baa175c003823d1ab62d2a263c5f1006e0aa206bc02b0b3643e405282d701ad12ce0fd820b02da22e2254cbaf131e))))) (q (q (q (ReplayFast.packedGroup 6 0x241409382c30c55049e30f80c5003607cc02990f11d8a18fc21a887f11560d2a092c00f03e64ebc0ac806d1b2e0842081c121206a003c1f8828918bd02bea9f8ec5015d020e012941c801f0fc40aa802f07e237fc015801907da0a9414d82a323360c741f28feb00a609e482c8f7d1f6a416c82a8e53208606141de805f001e1cbc3e094770fde0ab482b826f07a214ea007c2a31ca600c414d8fb5012e352c8cd831d1fa20a9482c8fa5027e1b4c36e800f0106049409380fb01fa040c38382d122a60ab4a3b90ef26fa1ef43f781c482ef00644484121a06a00641f6812082b709f438d82fa82ab1e2c7f54121a0b6001c249905481af025c978947681a702045a240c3998a1e148c040bb86ea20f2051cad5028e2e6204fc0451d8a0242047d627075e3b0a045cc9305aa2202026c09f1a0e08cc8ca808b003200bc112808f00ce1a543fd82c904de07cc06184bb07e6028c5b4804d054202ec66895b511cd030e04f8233059207cc04787fb0d7245140fc89410032022c34a80671a0e4654017802b118624643e980f70aaa01fc06184610b2219ac21391b526ea0aaa061d3a7053a02ea047c2c9011e027c00c82250d7245140fe81f91a0e4654045802f005607cc06185550c2e0f9c41d893b0a3e12ac26f95790b72127a061d3830cc61324237408f813e006411286b9228a07f40fc8d07232a022c017802b11de0e5c659829f0d7215541f3849f057e13ec41d83ff053a023a05dc4330185027e0458627003200bc971408b803200bc35c802b011645bc02891950466341c8a282a3193e07e4152829b0ff63d3416484ad238a54fca8d808f0872099c623880b02de3b2425d84c90d8202040aa408f8a4a147c2199193080e16f4047408b8032022c1be9603065a04bca76801901160df435c914503f20cb4097802b013e198c48c849707521e3204fc01901160df416486b9228a07f40fc832d2c06027c05d849f09f60f9c63a844a81770e3ca8d92a0813f0df411987d6811702ec167808b005e07cc313837b013e15441648317055616240ac8cfd018610cc4a093a68187344c4d98b7f174e2c1c5b184af02dd022e045809f0177341c0ac409f813e056205bc08d0555022e16790cb0c4e00bc0ac884700da182c6888589039e25041a8402f87e2030c017808b0512466c02a801905360f9419783ed0592198c461826f05ce4e0c072408b83e60b2401780c30116187c313837b06fa02dc3bc81e501c902de045837b04de00bc30f86710c4e030c1f8841b06fa189c01787d907ca030c1f882cf0056309c5d78d1328e23bb41e78e5d10e618546bf8e271f3e3d72045c02f0fb20f9406183f10d720b3c8a281fd0032204419a83ed0cc62464137866701ce035a017c02f06fa189c30f81f301861ae488985510422162416483b507ca1afc49d841f0b12187c0f9802b095a0f541e7851f011612ac0908664805f030c1f8801907ca034c8cd881122260fb416480190d7245140fe81f91a0e4654167802b0cc602dc48c826f25d2113c017891f0fae2ebc141858f1ede1bec05d40d79ede2832069c0190d72030c0158641066a096415283d107da24aa061c02b00a60fb4061920b07a215440698d0702b254fc7628443015d034e02980c31dca50041be8211108e056c16485890705030e069837d062e030a069c3ed0d76014c1f886b9059e00ac683914503fa00641f28919118619b4017844f2a7e203c34f825111fa01bc41e9063030a3812061c1f306fa08442c482c9076a3c6c0ac404da32a013400c80c30d221a1c3498883228a07f40518f6f2a3a2eba051c0a30351030e06180d1170e26f45b38a4104ea097c1c440c3a32a028c15382a300321edc46586b9228a07f4683919507da0f9c0ac8f6f175e344c72e844b0c2a109c4e540a395f2265466e8b0e813b027455989f906d62ac204ec09d13fa0d8c4fd409d86e20d9c561409b81ce05ba044c28f10c100a600d80130121006630d861f0052022404e82cf005645148ca81fd013600640518a1d149e25a44bf8a8f145e0d942d683070fc217dc2f9915915221f1c352914102de0b5c03740a38032026c30d809d0c3e45140fc91951a0e00ac04485e501460db41b98be7158e2e142fb87f317d24ba43528bc7032e0e02051c61b0c3e45140fc91951a0e00ac2f280d117862a8c2fb87f316ba4ba43528b29124e065c2bb40198032028c04d861b013a187c8a281fd03f2085c8ca80291a0e0b3c01580890c22179426180d301ae1fcc3b181590b4e171422c80c281af130c29e92e901c6035c35e88f90b89035e261836d01ae2b2c4c492ab1555035eb0b8bdf0f262f12069c5e501a20db41b98ac917d609d43c987f325d22f2200cc1f30146026c04e861f1a0e0b3c01580890c22235c33782a9003221ac27885a701a603441b9827481a74f94061c8b5000d028e04d861b013a187c8a281fd03f6465401482cf0056022430e80c300ee0fac10a85fb02ee034c051801901ad034e04e80290c3e0b3c30d8d07232a451410b81f903fa030c30e8089013601dc1f5821503f617ec0bb81a701a505de015898114a20d9452085f70ab22a4c6268d8b14fd030e04e8029059e022413780c3042a05dc5288a3104be37720bbc0290c3e027416780c3042a0224683809b0c3645140fe802b02ee25ac4b9836512e2) (ReplayFast.packedGroup 6 0x187c704824d093602dc0034085807637e401f8deb0c3e382424d800700960764241953f1c0100fe01f803b250e37e201dc03b009f07cc703403b8032382401d8dff009e482c00c8e09000e0c4c10e403b809e36bc6ff856b007602140038d9d270a085c10340858b26013c1268dff07da04947018deb016e17942c98085083e122c702404f83e6381c02780191c1243c42b5842b084638146fe865122021f0c38c85e51b3a031400383ed0cfe0bc2119c3bb23764ab2112c2bb05a20ddc137421d800e36bc3bb8dfd042e381422d83ed00320e3210bc499044904966e68dff05c2014c1198e05043a444c1e882171b5e04946fe423387da380c24582258032382210ed11307a236bc3bb8dfc842f0bfc180872b1bcd082625f918282ff1414a6a40a782fe029c0f98191855600ac2c483d482ff0094015817f048e029c92c80190f1a37ba0bfc025059655cc92c81e12292004400c95b2814f05fc01292591a32156c165957303c203ec17f802b03e60aac05393a7053208d4443809311ae23a472c8f350a6a41a20bfc0250596156c92c8d1903e60aac14c9573014e08d49d381e10056235c2f9951b00ce53a42e9417782760aaa0afc21300022c6c6b886df06da167a0a3c0011842114c60f41358c120874a7d80251aca12cc30940b98c2e10cc26e80b88113022479a408b811607cc79b408b87ca022c79a91131e5e0fb479983f11b9a38d47ef813508b63cc400c84791e7104d60188f2d117a57e2045c3ed01133ccc24580191e71000e04b8569000606da042ce091c0e379c6d78dfd06121dda017c02f2c3d017e59a96311665017605887c8808b011424a40598b0a02d2011c0230026022201ad51b0ec900be24d84831dad00262aa82ff105e022a000c0251bfe000406580c9001240d4151802f2a7e00d473e8019188900d600080c9005e032c00482cb0222045c151802b026a00d4a9f813b206a038c31c827b0032189c6564035827640d407180fb0de63cbc8768f7c805f04ec004903501c6000415182cb006a1bcc00c80591e9e3d54243802f1cf9016607d90ed1f2a120c7cd403587ce00041518f2f0002009400c813b001240d407182a3022e044406580c901f600d433d95370412189c2424035a11e120c849402f8002032c0648111022e19ea004c2cb0002033c004802f006a0a8c73e40358002033c905402f8002033c00483ed004a04fc017818101ce0a247a8402f8002033c0b740098796003c09d80fb001200bc89695350ade15ac186861f203100be1e5800f07da04ec07d805900be01748a4802f061e3e5a004c3cb001e04ec07d800921da44b402c914924163a2a017d091291e3e62004c56b24163b72000c025027603ec165802f02ee0f2c007800100123b746de856b21da44b4745805f291e3b3a004c17707ca00040bb83cb001e00940a3802f006a0b2c09d80fb001238746d88b7b0e2e1b746bb815f1c2a386c22d8e17090e006470f4009827603ec00c856f04a644b49ec870f0012016402f8f9302fe1cec803909304da0d1c1898337288a3f72000c177004a051c017803501f638dc73e80010da21b6c6bb815f1e963d4c22d8f4f1cfa0fb423d8f50800300946e883cb001e03ec042800100be06047a383e31ea105de0a38f2f206a051c0178177272d00be0c882ff028e00bc81a93971e5d064609d8025028e00bc0c8903505960b3cab99259042e45241128f6f0c3202dc0814225804a03ec9438dd1291a3bea10bc3d9225d00be1e5800f005d043e0ac886b108e043c14c4147828e40d40078217005f021c0174217804a55cc92c8147206a466c0f0800f00aa0a24167813b04660f1410b8a9913ea039c11289650ce2214c262852c844b0c7c2a68224846700940a3800f01a20b2c1198a0b0b5a55cc92c9035233607844fa84f127da2a2c50e4233828e40d401282891175089654b836b1fd5085e80b83c518d227d20a3c29b0276038c07d8fb50bea394a071c3cb003241e203dc02500320fd41e9802b023608b4545816f044655cc87c80e30b92382c349891906c20e8c3ac87950d8601ec10b8c2d02d249cc3b08bd90376051a10bd1f709e219a4572407b841e2a2c0b78c2f19c630dc199807b174d028e0518a66828f05bc0a38ba4842b05640638ea28403130c53541e582de052410741db9f4e37ac7f2901d1c8906a6124866511de4a820d3cdcb189d051e0a3820e8323006444741858c1200649ad415dab6605620aac1f3095900be0f9802f024f0064256402fa0b2049c797856b07e237fc1f683e5005e4154821805f02aa03ec8964155967203444d282d10eda4cd49f48b4c824f0fc46ff83ed22de41547f581851441021e81a83ed010e40d40f9905902aa0fc46ff905503223fac0ae8f2f0ad61db402f812682bb415c82a815d08ea414a0c8c61f02ab207482d4087a06a003c0c88087024f0f948214087a802416404383f11bfd021e0298ee507a2394c825920b00a60f44772805f280205548b780990062017c1de80531fd6415495481850da21b6c4199389024e021a0aac0190f0205542b38f2f0ee224ccade962482ab3d542ab856b02a906461f6903482ab24cc093c11d222d04960dc833e824312ac454410386fe55cc1af400f824240d4081800f024a00ac1f282890c3e0d341f6862528c60de4747933504e6)) (q (ReplayFast.packedGroup 6 0x189c30f8059018a013c545803b0056016c1a5837921c201d40208025095613dc96e405b80060d2c54584ab0a41016601981110192045c2018003059e0dfc05f802b07de129414e82a3019e2a2c000861f00b235941a387791a7e048c705813919f1016600186270c3e00cc08880c9022e100c167837f017e00ac1f78609004a03ac1f292e2809f00941fa40419516013c4b1804f01a2010401980b1059e01643558b4502de083c59681c1031e2c1a02cc0011516013cae582cf00660324068804101622cd450e8aa316ba1ab40e08b0f031a007c55180b1053a56640d88b28809f033c0194041859e00cc32680cf1516000c1b080012b96227441184c9020d00ce02082cf004a000c30f803300ea0a2412b91b106fe0fd430c829b1aca0044081804f00af0f6c56f404f804a0fd44ef83e080670094015800324b255cc01983e50c4a029c1bf82cb009e16241ea812b10520a6427d801b07521922027c1f3042100ce027802b014e009401980570596000c92c957303e60dfc312861906be0aac2c482ed07aa15940ad812b015a15c4003945b2ada01ea027c0251aca0fd2020c627000500fe5a38a9d169a35bc597402187ee240a00bc04b02b9000e16780030196033c00b8182800700ec00b80252ae649641658003004200fc09d8a8b0002148c93c8d3f1b02052c75191b1055500865458001141e053439182af0b92182409a84e71c16452436a801b0d161a4c6b38598800700fc01282cb2ae6005c09d80410006283c15781350042452404b83f4804304ec1084003807e005c09d8211009e005c001802523620082001c13b007e005c0ac8ea3004a000a020c03f002e00ec020404f807e05da020c4e702762a2c1089192807f0094165801700762a2c141829b007e021402084e72a4e0564102842d1d46551c492820d0eaa16b48ac95c50569010601d8017007e0b2c09d80412c4604d40278cf307ca55b2027c13b010a0094ab987cb0b6a013a020c03b002e00fc042802505360b2c92c9573027603ec2fd8041009e33cc21a84f100b208b40108515021e016a02cca8b02b2081410a823d102a47da027c0252ae62a2c000846f009e081410a889f23ee13c408c8250809f009411680210a3208c402c4041804a0b2c92c9573027631240278041045a0f6401085192ada014c1254085804a0b2cab9813b141e1c8c020804f2ada08c4010404f804a04d468782490596496409d8a8b08de01042e9843480830924056858f04fa0f5201fc02505360b2c92c9573002e2a2c00080ab030649e41ec95cb2292576a00bc01700820a7400bc085007e2a2c05c80cb009e00ec05b803f010a013c05c8017004a0fd40008a8b004a0a8c6b281de81730214027813b004a03ec00b801903b615b47fa40b78976000467295251b0220e463d4097803602e2042c085007e013c01d809680073f947f98fa71a4200140018e44812f0094067957324b2078400c813b2ada10e41658a8b0a3e102409d8439151623ac05c8950810b033c01292592ae6013c01d813b15160f3c1f2801907da3fbc2fd88c3034e0784429883d07a25272020c29b014d00fe027803b1516139c020803f010a1c5407780b710461c540778a8b2a4e04941f3861d266a09bc04b41258e2a03bc3618fee816f00fc042871501de0a1c05b40ef804a13241fd40b78082139c0b7820f17ae481a042c03f00822a2c2739527004a55cc16585c9003209bc042816f041e22fc5eb9207012f22fc5458001187230dc5ff8b7117b230b41cd83b10b5a097c301875f2b9204cc7ba4085804a55cc2e48a8b104500fe015803e80c300ac16b404f80762a2c0008025009e033cab982cb00c2010409a861305b23124687825d00d60b4c62080b7012e03445858453169a2c9c64c8084816f00046b880b701de2b3c606880317dd03be0008453028e2b5c4018bf2816f302460f8bf115aa30445b5935502d219e43a7409786ea0214502800124761d548ac84531a7a28c2042ca0115021d2c52c4061809e2a2c0008213005600fc0af8b1b06ea0da452586de807f0094067813b151603bca28803f2325013e5458001029a2c64020c517008204d46a640418596183201fc3ed07ca156201dc13b024d00ce0538158801b00643924005809e00ec6e680191c1200148d8919b12b5001601d8dcd054636bc05b829b1bca001400c8e090ace44843de90ef28ee0ab42bd8de704860bfc03a8deb01a215046ee833904c60032002c033016e00ec6e68dff22de00fc7038019054638246d7829b1bca15ec04b80051bba150415694770e5e43bc36687bd0fde381403080411bf1018600b80850365001601f8e071bfe00ec6e6829b1bca15ec1518daf016e379c00c8e090b96159c028825b05fe45bc6f58243067204941f28dfb077a15cc030823f0e1a1a1436b873f08ae0014a224125816e379c2e58567048637e424782331c0615cc1f38dfa816f00ec6e68ccb006500fe01d82a51b9900ce01d8dcd054a00644ae803f1c0e00ec6e680071bfe015414d82a31bca36bc01983e51bf60f446fe843d2bf21ebc07d82ad009a0b42042c58707f900fe703803b1b9a3814003801905360a8c7048de51b5e47740198567059900ee01d8df9007e37ac30f8e0904e200ec6fc803f1bd6187c7048085016e1ca46f340b7807637e40f9803f1bd6) (q (ReplayFast.packedGroup 6 0x1d46838919047d08661588082841b113409a4205947e045c22c8a4083ff0a4433a41c3855a04d20cac22307621d64378872d2479034e6108f4500b101060b780d3008105d6926813482c74cd409a414f868e0a9209bc13706ad050e5c7812b08b22e32092c4dd0609047e58c81fe8213006c1358298820302042ba40dd9166016a06bc06d0e56091a056c08902060db430480ac818704d415d80d5055502a6a37813480b7001402d801901520fcc7f79005091621dc4a8925d200102a600c83f303e6019421c804510ed016e1f880048073001c1a48004804f05bc01383c10071009e01c802706c22c642658184804f083c02d80a917f62cb40408221004e0654600402780b6009c5fe8169165a1b943788149108902a606b80390d6e132c88381fd089e0f4c01c805b004e2ff459686b70996441c0fd83c1041e574427881690102088406184bf0292062437686ef0f22454c93980a905b22f2a054c20f043247b45f64027804e00e40b784c50152083c10c81750c1e052406193330a9a0de45f682d310e253d460140a9838600e204bc03100f24f82013c03902de044c5fd805b04422c64106802680732ffc02d816f180208740548229012e52dc15487a90f5607d406e80db0de21b9c0c4810900722ffc10e89171236050c11b93e0812f130c0b74027804e0b1c45f402782de009c02d80a92be23002013c027012e047c06840d78b6e04d2061c20f00ba053c265815902de030c5fe84bf00ca02a46e040c3818652fc1a7837f0409030e089820d18022fec02d820f04360f4c054878280bb04040928b9b00ba0f4c22087890dd6115c07080d680bb030c5cc805d097628d425f8d451729030e830805d972204040928b9b02c62acc1158b990a02030c1fb84570d5603840f9805d001e2c1202ec3cb00ba10ca06bc0d7146908ae2658163020204945cd845728b608aa118c3d30f05058e51a81251736040422b80e102c62e64355865d0f561b9c06b4163a7522e42080cb9b024a058c22c8b9917262e449828b9702262e5426583c12c9e0e2c51a8ab304c62e74a2d8169033218c425f922119aa040418841639726058c08984cb07822e5451a945b02b212fc76c4163826a08c45cc8b9b0b6e28d45c882db249a4cd45ca8b9707a605a426094b70f521e5496640d7a5862c12059c50323021e9c3e291530f4a1d243d884590d4e0e749b49355032e421c31987510166195c2e58163044a035c36542cf81562b5422c8ad6859b00643589490848f0be412340d781ba035a165c45f24da14aa163c01902a90abe1578002858b4b04068427180da09c213fc69704fd0ad60f99190815302a402d42b388b2157440d42b18306580c9a042af88be0212154c459213e57ba045c08b1e510a9e99a815c854b510417a413d841604f2017c02f20690a8606883b324721d743ad86e90f0e1f3415282a109fe02c2152c4ff16990a86ac19239244a331437e80311b0a026427a873d2c35023e00c83f307e2023a14fc04d026908961d080df0e11000600082248243000417b402b80560482057c02b015d042e000810a81f3000407c4285800212a203fc02b00fd09f601584de84f700044784279805621ca13ac001100909c60008f1084db00ac71c426780021f5a132c0010e21098e000848084af00ac625425580021802129c001118909260008414848f00ac8074243805618ea11fc001082508f600082b2847300042ef423580021982119c0010bdd08c60008444845b00ac202421d80021dba10bc0011cb90846000883e841b000420b42078056192a079c02b01e507860008d1283bf00ac321406f800201ba0edc0011ec5072e0008d7e8383000478e41b3800223f20d8c001039506a60008c24831b00045d741838002337a0c0c00119cd05de01588aa82bf00ac477415d80021af20adc0011169053601587fe829700ac389414780020f0a09dc02b0b7904e601585b0826f00ac1f7413580020b42099c001130104ae00089ae824f00044df4125800226c2091c0011359046e00089b6823300044dd4117800225c2088c0011335043e0008994820f00044c241038002266207dc001132d03be00089a681db00044d440eb8002279a074c001139d033e0008982819b00044f540cb8002275a064c00113690306000896e817f00044d940b98002261a05bc00112fd02d6000897a816300044d240ad80022702055c0011315029e000896a812f00044f14089800225d2042c00113a101ee00089d480b700044e6405980022762020c00113c900ee00089b8806700044cf4025800225f2001c9d3000300cc000802528a2033411680c1000607cc01d80b50b1610ca01dc033079e000c000803b004a310407680cd24b21c1402088a5009f18241cc4041800208b41cf403b826e0002019c0330002009401d83e900820094000822d023603a407680030352182a020c02524b2000400180752362520201dc0cb000100ce27380018066016400183790c4e187c062804f21c201d40f9888f05fe016c5458033019e000401d8d8119ca0b3ca9280030c4e187c02c80c5009e0de487080752a4e01040588361004a13c400295df030231e41d1405b804a03ec044939704a900ee01980030c4e187c02c80c5009e00ec01580c90b6e16cc1ee94af07aa154c175885319e900ee01980cf0006) (ReplayFast.packedGroup 6 0x2d205bc04d011201f40128079014e02e40f9864d099e35bc28f8428813b01f40128079014e13f405c407d809a01f416380cf00f2029c0998089013a02dc0378503239e05bc200815b03b50276090816e80fb04cc03e80c100f20134044826315fd01f605c816f00fa048405b407d8a7201f4037924d02dd01f603c80a710ce0b240444079858e033c04e807d00f1027604e884b02dd027604e80b9858e033a04ec025009a027401d85ed00fa02dc27a80890472176204ec09d02ca033a04ec07d2c0601e203ed3a902dd01e60998089016e13fc91c923b239e01bc3ae816f03b610443a98021004900ee08c807d022e046c3ae86e90076043c03c80f3044e132c1c5809d03ea04340bc817d1db1027604e807d022e046cae884f10d6e132c0f5803b021e01e43ae87530dd21d5435680f30172089c1cd82c702462b0443188651576049c365925501be03841fb8aa9089a2ada093c22703e206740d086a1012e0432091c07d02360e2c1db80f2813b01f408b811b0d6e132c0f5875d0ea61d643ca80f301720eac1b0836b001a061404e8b81039a2e0a08bc10f0d5a045a08dc10f007601e407980b903ca0d0c583410f8236043c5d3411b858e2f043548117ab5200ea087c07d01722afc1638bc1021e04845dc410f8eba1c0427e95ed184503ce1638a4300fa132c35b80b9007627e492f875d02de1c043a995d103d613c451e86310fea03be61184870a5502e61e0807c80bb56043cd403b80fa00ec1e080b8807701f4265804d00ba045c35b82c7024e10840e4803a816702cc0a0824e818f006446140b3a3021e9c8a98229016605148f640bf8b521cc203ec0bf00ba031c0798079247201f2064c15f2ad502fe05f812b01920b2455440c98592031c05f80f300fa03bc511918109861eac3738af900fa03cc355807901024b0c0fa8d0706c24a3a063c0c900fa13cc27f812b03e6031c5608abb041e18f416640c780fa03cc0f982c7034a049c69c80d5018e0fdc20082f3176102fe095807d017e13c427981c3021e0ad431e8ba3045e2aea087c1c300fa02fc27f812b034a2b044258d38819301f426184ff058e290a05fc2ad026a03cc095807d0d5601e409b80b91a0e045c4ab83610cba130c08781230f521e9405f825f29a61d148ac80d5269a34f409f811b08fe032209bc0f30b5a4f9403e412b80fa140409580f30b5a087c03c932c825704ac16382c900ba01f410f80f300f21404b0a87b10ebe49c402e925f024d04ae0778af902560204511412b81e601f428080ef064e288a079c0f30233013402e40f3858e2f0403e93371481037622f84a2818f143c0d581e309d219fc21b407d809a031c1b0807c818f2c3c08c8bbd00f2003c06380dd00ba28fc3568081068612440ca40dd977a046403c8a3f05922d94257837b170901f602e807d147d031e51f82151a0e017403ec119161e32940408047808e001203cc04d02fe04ac22c813701ba031c51f80f30eaa45643ac87950de21d7410b805d044e0e6c47088e3031a11345b285ad01be1f840ad8bb5039605a4104886d03a256240fb836b00fa01e499181930e3d03ce09b80dd042e04ac22c805d24be0b1c5df40dd826e04ac22c805d044e06340f081f308ae05fc2268b65058e035451f8bbf086a10cc278850f079e2edc31880dd044a03cc26894e10fc6329499540f38b5a07cc3ce87a10e6a1d7c8c387e110ae0a0c12e8361048618da06ec1e103e6035421a850f176e10cc1e784f1031a11345b284c90a520f8c5da80f3089205a434981ad02861fa40d180dc82ff04dc095845900ba06340f0845707ee10045db82c7177e34e4318820516ca16b451f822b097613245da845f02d21344436879b0f3a1e5439a845102fe09a43f0422b826e04ac22c818d03c210045db82c7177e18c469c83f700ba089426887a10ebe329442b422588ba117c2328bb4840b04dc0958459031a07842008bb7058e2efc3188d3907ee4cd4af983d3176a117c268879b0f2a05fe5da8a3f0396540a09bc12b009a04dc02e412b82560b1c093412b82fe00ec09586b7099607260f580be825705fc01d81e1031a1004095815b8b92082c923412b83c205fc01d818d080204ac0bf803b0232078427f811b097a07244258217043e331c3d3915302b647b20e4d1cf00b904ae1fc812a82ff05fc08c818d0c6208142b084c30f521e943ca87970392008408d823b08a2085c4ab8122804313242e4846507b6082c22e8021089507260bf8119040a15843d8875f00ba2104087417f809a0f0402e8117084202e209bc3c108ae0b1cae884f102fe05bc5d48b9f041e044c92f8ba10eb21d740b486f10e0207940e484bf026d05fe09083c1044e115c163817f148627e451c8a3d247e044c318875d14761d4c11d417f8242574427883c10d5a0b1c0bf8ac1177605240cc8cc282ff04841e0845702fe108455b8113157205a425f886d152905fe55d8bab24be05240b981130eb21d740f78bb30de21c0425f817f026f0414ac441218a0e574206ec2250f41027e09f8eec80b701940228438808f01dc02d83f31fde03742478489008e0114816404780ee0fcc09080dc807b06340378371046500a600c803d0536027c1f983f10aaa0e44023822b0d3200a474a813684570fc42aa886f00ce48b204fc04707e61a640c1809f0106)))) (q (q (ReplayFast.packedGroup 6 0x331c3d587cd0196012409a924d046603a42d587a28073012400f8039046605d410e4039803e0a1ca0c8049028e151c3d580270dce043406f8039181a49345b64039803e04d41438027283249346058503064e298200fc049003e0b1c60f401f8092307402f801f007208cc03d8c0901c201d40a38a6701024b0c3c186e50dc21b8c1e986f122b2454c2828097029247b46088bf11a1e17ec6d180a91116080caaa87ea80eb051c03d84c914ce304404092c32512025a01cc01f0372012403d805f00ea299c0518081007101d6024807b00be01d40408a6680eb01241638c1f003e051c03d805f0a0a299c0a48075179e084c0b3818710621bb45f891590e860d141408b6a80eb0b1c60f807508c6304203ac1490a0a051c04b86ed0dde1e443cb9153039a47b460b81b517e1007e024807b00be299c040801f097602fc03a80470172084a03ac0bf00922b54048801f03ba01d40f985c90416052c21290d50556081c1478134817f012456a801f183a01ec533822100be02041198c0922861e0c37283d30de2077468785fb04260584949842481230124533807b00be020404840b9abd2077200fc04900f6017c5338081003e024665380be803f012403d8a670442017c0408c1d0182007c1198c0922861e0c37283d30de206240b081690bf6304200fc04915aa02e40a980c907e6364c048814d003d0326024807b00be299c0408e0301870f9c0b140b981820124533807b00be020406180b9008e364c1a040c381820bfc0248ad500f6017c5338081099210946e085c90bf600a4034853104661e62060c04915aa299c03d805f0102088460e813f018210942e485fb046608c460440c1827e0124533807b00be020405c80bf808e364c00240b98092304456a807b00be299c04081f3042602e40dd854d08de02fc0618026817f00a418f869b048a143c700845f182d02e60b6817104da3332059c4bd08a102b62d5877e809301241638c21015a306431880cb004e017c4508a690102132c9d494ef15ae07ec0cc83111826044c14587f71816117407095670f421c0c3b5816b17a2153401d40ad8242009a047d25707ee0832024c027011e4c1408980b30d4a01240428003004a18c425f816909964ea4a7783cd015607f40a4823b01721e6c378818b06c202b41e440498166023c0898027260a02fc0248a650c6213e435b84cb275257441e689fd033208ec3d087970e061f7c06081350b6e11342ed841f0aaa04fc0e240c18bca4682024c05f011e044c013930501021adc26595d10032012205fc05f0166023c0898027260a1a945318c0f0d6e132c9d495d129de020456881fd0172012602481350b6e11342ed841f0c8d01266c981830092246411640b98bca06c401d85f300c1023e26580b90166009c02f808f180a56f456780e9061629840808c06811f023c05c80272b7a02cc22b80ab010a141418580030c62066411d8263004a1e840a491e6811f02e40f980272b7a02cc04780ab01d202142d580190efe04543e885070ea64884001408f804e017c00783cb017207ccade80b30d4a02fc567821b01820fd4014808f003204542838c07279618c40cc84db29ae4e5a060c02700be003c1e5813503e647f41f580a10036007407a801903fe04544138507054611b42888e18817f009c02f800f079602cc06083d3017d03062d581f30d4a0fd403b877f09421f441fb86e9102610ca05cc027061656f405986a500be5744a77860705161fdc278826303f612dc22e83d3017218c406080c908ae2b3c53081992ace535c3d0803b0e061534ac28bcd01fe1daa064c0ab004a0664ab387a10e06071a060c05f004e0c2cade826329de07ec30384b707a602e4145845d0166003426980c1015603a4ab385ab0a661e72060c0bf14c202046ff40bf8b5611048a7877e8173000c6038a6508ae02043c140b3804e017c163805914d6088404086b709964ea4a7781eb15b207ec60d80b3182a12fc0b48311012e117c33e912881670b1c02c81130bf630340698230806f090401b9280812f05a40a484bf0311017e59680b327522cd450982c7167215843d586e701a2040c05980bf0986337457d84ff01722c8c31986a50442025c8a18b2f249a11341fb805e812f03440818899112a284c05c8b23016606e426182c71672158404b80d5017e484401d87b10f4a030407e8e52818303441638b390d4a02e4591839d0206284c110876b0d9645c458b817b16620de42648fee812f07c40cd819f0566025c15440bf8206034422c83c1166902ce05c8b23058e2ce43198a13112a226408180d11532065c0598b35017e115c5978113260a071c59882cb166502fe06881031132225450980b916460b1c59c8a9901662cd435b81970c661a9411081490a0a071c2bb85e70bd2221437c86ff0f2e1f3426581eb026a2ccc2e182ad017e135a059c1970d4a1164281950b016502e609a946f058e02e409a80c9142603440818b3508b21aac32e87a50f2e1ea43ca8b3309e6130c54c851f039a42ac2648b308173132c09a94ef051a07e40af8396816f0f6c0b140b5857204d2053d24d004d01f634a807c813b0cb4865803a81130cc40df803a80fb019c01d407990220cd401d402582de02d416380cf009a022403c809d00fa00940538199035e485205ac0b700fa009422e845f0516) (ReplayFast.packedGroup 6 0x230c0f9963926b6181409d803703fe107c13f920b00f9003e00f82c703e6003c15381a900de0f3c1ba803f1fde001426180811b5203aa007c239003e0b1c1e5800f01a201240738087007202c45a68b5d0eea16ac66c8d0f034d012606886ad004a285c50e8a212bfe49ec150404181a200942508a16805700c41f688c3009a007c16381f307ca0fc41e580d903fa53bc09a802b00f2015412d813d006e0fdc01f800f01ce03443568455142d00fe15381b300de0f4405d402b87da00c402681fd29de0f9410585fb026a03d407888c3058e07cc1e5805304c2092c098809d18920c1412d803702720f44015825120c6069c043883d113e084a01cc00f01a2021c0aa8b4d27d202c2018c04d00620a2430f81f307ca0f2c3128135003e4cd401c803f112200ec0628041055500fe1e5861f051200c4026801f07ca04d499a80390c3207cc029808d06363e4415580d706fd00e6163800f01a20d84aa0803b00ce021c5108cfb169900c60268135006200e4144861f03e600fc01d862505561de4020c589057e016201fc03100720a240f98625032204d40f982ab057e149a018c04d00620fb41f28289007207cc1558053027e0d8409a801f04724cd4153828f057a0afc0d4806f04f20b1c1a581b302ee1aa421a823d015e1d643ae85fd0de21eb40b08845041215840664031851200e41f681f300620aac00083e50aa204d402982bf266a196c16382ff07e20f2cb1c834b2416107c20c8157023a0104068808b000a252ca9a8457020a00fa020c08b000a4b5c13b894b0ad63692018c289007207cc029804d016a00c201cc3ed07ca187c1f88689062e0f9430f83ed07e21a2401d829d05121de47e2911301c900b692f875d0ea61c04282863101de1762011c0230269000e313804d0996010403583e703e600641f68039097604d400180c30586063c24f84190a3e06e40a981d5039e07642fe81d7005a024c024806f06ea0a9a020c01900820274097804f1b56099a027c04f0032010404e83e7105213ec026862304ea01661d48240809f0064020809d00720ba4027804b04ca0902027c0390032010404e82e907ce011402782950481013e1338a0905ce07646bc4041899601042658ccb007223cc151805103e600641f684bb027e156c0c784c9009a04d400180c3009e075409c81df0bfa006c0b0882d02de22fc08f404faa3654fc0928524808301442068040809340d420e8e52808300e40c784c9009a188c30b8241237204d40ff827d0272147a00bc2a3002d00e61f386270996056401c8d07026900e61f691b1007612ec1648003007200644ce403980760a9c1b7801921963ecc4464031809e0dfa013c005107a0102010c2a31c8a04d414d82ad2a863e9a00fc01f00061b6400f82c70006080400f84ff003e0084024800303ba02dca268af28043000c00f84c30049000e1638003004e007c14380490042549c01886350a861eac373805f00b22b6401c8a6a80b300840188049003e0a1ca9386350a861eac373805f004e000c02c8ad30072299202cc003004e007c14380490042549c01886350a861eac373805f00b22b5c03a83f700ba513456740758c6235ac0f892c313f90176a93854315ae46342268aac80b3007c14380490042549c01886350a861e943cb925707ee000c01387ab0dce017c910803914d24634a268a6314c2289c1ed90c88073020419381d30589000e00f828700920084a9380310c6a150c3d3915300b2000c0558199038e0092013c01f050e01240109527006218d42a187a50f2e08cc167802708b201640478002804f01241198021059e007c1439527006218d42a187a50f2e30840478c18804300c400f804900be009c1198039045211646108c190e3a29a421f863101021ea43d286f10f2a1e3c3cb80211826477c25180b30cee4984268849d07a62f445f9836107ee00eca8f8448807310ec14380cb00b2000c11a8631007203b42d682390a861e948ac879700420214157867709a248543f181f1056d00e60018631089a4cd4af983f707a6021415788b709a207a402e4027837200c400f8287009207cc02f807500b2000c11a853f0f4a1e5c01380d500720fdca73800e807318c492a81e7007101d60188075183601ec00f95ef00be23d40488c0d02c602dc1e980dd18290246af787ab0dce03849618a6a80eb00c400f88f500be01ec00f95ef0f561f3403a81b90062024401380d5012a036c00781b71ca50256af787ab0dce4b0c5324091803e0a1c013801f00be07cc06a8631045206e401c407b837200c400f828703e6017c0658c2118321c741148631004e035401c40758b2a16fa01cc00f1ca6038c0db8095013235aa018c01f009200c403a8134806304d401c805f0102007c01882870092042c0484031826a029c0188039003e017c03d808113fa29ac5348a610a06513203dc0490466007c06580ab038203a42d593ec806300e400f804900be00c403ac2390196009c9268074806306e401884cd050e0204534807b0123029c530407b845216ac98d90af0e7a232201cc01f050e01eca0c81350072029c6054039803e00e403d813501220a1ca0c82292bde0aa43d481f50de2009c287924d14c2027c0c44091850e50640538ace80f704d4065801f0092009c926823900eb08cc91a80e88073009c00f803900b2)) (q (ReplayFast.packedGroup 6 0x598a009c007049a005c00a80d5000e003c004801905fe0de49cb861f00ce004c0064019803600560038019049a005417f939704a6002415c800f00190056003800b049a00ec004829f0572187c00a8004803700ec003824d0c3e0c5c3bc4019849a005e00c809c802b09dc14b4007801e002400a829f000e005c14f801503e6093415c82c1003201e4097833d218d001e00a81f300760064126801b000e0234a1982aa800f002c1268007062620d200dc00b06a9005e0a7815f0d91005600c800306364b8c313800280273b14139400d98aa002e007800d03e6002c02d400d801a006412683d706690036041803b00ee001c1868047009a364a005c01900ca002c0348063002a01dc0238d93076a0a741f98043049a0354006803b08061de41f883190aa9003600a807707ae011a004c04d00120f040094009803604d400b8013001a007c1638009003a0344111923f0eb61f343ae87530eb21e5435b86ad099657440f584f1154218c40108457153a113408983f7258a2a7a010c0d1015a170c54e868302260cec54f401d801a0b1c00f8013002e006c00480d1044648fc09a86b7099657440f584f1003a0084226811307ee133c5a784bf20a90086210875b0f9a03440568b46803b0344111923f0eba1c043ac86f108ae00742108b46803b088c226811307ee133c5a794d5020a025a004caa701a2088c91f875d0e021adc26580092ba1006e00f800d0446083c068923f0eba1c0409a801b0292308c8f68b3f28de2c9200dc2c71e4500260f584f100122d6200bc013002e4ea40884017826a003400f82c70162041c1118173005a065c019946f01f5004e00f82c7001a034400b801308b24cdc0584013802e057400984bb02520f6c00780031b260fd2009c01702ba00541638b5d01a2007c0068223247e1d5c3e2875d0ea61d643788013041a03441fb840116aa18c48d084f909ae13440f786c6802f034400f800d044648fc3ac879500260b1c00b9583127a006c10680b702c610045a883d3259e2d5200dc0d1003e560c111923f0eb61f3400d4017858e003409480d1003e088c91f875b0f9a02dc00b8b5d003702b45a4401781a2088c91f875d0f5a1ab432e401586c2000a009c01f058e06045a08f3d2471003602682c7001a2874068802508b2007c91c84ff1441003602680d1058e28843528025003e089c0b795a9275227d4006802d1435003606882c714421a940128507260a3a2450b40098292308a001c009001e004c1fa8015009a007c163800d001200640f9800f0976132c0618003002e10e401381a90f9e045429740158026013409a801f058e0034004801903e6003c00a83f5266a0f0425d800303da12e40d481150eea001452a84a701f100560268135001a07cc160833d0572332c00982c70012006400783f5000610e486a802718922c62009c00d00320f9c48c80150782006c04e82a3236201440098151003a08b43f8401b802a013409a83e7018e55ac00c800d03e6003c0978ccb0036007489c81bc803b013400c83e71232008c00a83c1026a00340f9800f0272092412b801300e218fc21c401b8a1a0ae200ac3e7018e013409a800d003207cc00780151996056400d80730572438402582e50496029401b401b9232031c09a87391d2a06f200ac01907ce2464026800d013a014409a801b0c120c0c00a401b8536014409a90e11ef208fc2a5953f2b5900563048034802700641f38919009a04d4163800d002602748d880510536054443090e100e621f4304835b0a9a0e9c207851b21a9004e09a80c72ad624640f9812f19960ae41558023057a09d4a74801304ae00ec17a8de112163652009c3dd00e218fc0d4869e801b006400a807d009a04d400d800900260034af9801c8027006400a807d009a04d403c801b001e00241fa89190026096414d91650a9643e412a8f7905ca1dcc1c282408037003c1f384cb09924cd42378020802b006403c82a30026002400c804d00fa0054063891904b20a6c09a82a303e6003c1fa84330036181c16d83df052600a41208f0d0816158a014c2590bc20bac632823e803745942a5806105d608b200ac04d026a006403e8013001207cc00783e7099613243118617086611bc29e82410ba20b0c0178e8d054d004e00c81f3001e006c1f384cb0992188c30b802900f20a8c12d84390866004c00a8d490a7a013409a9335105a0a1401740298032003c03e846f009a04d499a8021835200ba00dc01b0032246416d801900fa003c56f401b8042002400d800d003b06a404d401b801e00241fa8021003201f448c803b014247f4008801b003a1c2c12d83a50d6e0842010c009007600640f9800f07ea01e4151825b0866013400883f7003e00a41f0800d0fa61a8c01080e700820dbc7f54021807a0084002402987ea015c03e402180423fca004c019001e00a41f583f3005600ec0418008805700641f98919018e019401481f3001e00ac219829d0b2201fc09a8335013a04bc677402b805600641f989190646018c1928065001e0864022824904f500ae00c83f30052003c04480f725b61552007c01900620b1c1f683e51186003c14f93352ad61f6c992946f005607e410194ef0bf645a4a3780bd0a3e0392007c04d07ca058c1f88031009a0fb41f2802b001e00e409a400f801e04d201cc03107da) (q (ReplayFast.packedGroup 2 0x60f9824d0002001c00b40018c4e001401d80070002187c033806d002600ec0038067009604b2000c00f000a00ec004824d0556000430f800b049a003457b95de800b002400980070016093417f801504e20aac30f8589000a09dc14b82bb1b2e0d3405a806b04de004408483b50c42100a00ac0070c3e) (ReplayFast.packedGroup 1 0x30c3e189c004916f0002001424780068013189c30f800f25c500060008f38800f000479940058116)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33615 : (runProg 6 (evenMask 217) (s33615,get4 s33615 0) p33615).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 43] [30] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6449 := (m.poolC false [27, 29] [30] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h30 h38 h42 h76 h84 h86 h88 h94 h100 h104 h106 h116 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u116 (R u100 Z2681 100) 116) 124)
  have u114 := (R u124 (R u116 (R u100 Z2687 100) 116) 124)
  have u120 := (R u124 (R u116 (R u100 Z2690 100) 116) 124)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33615 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3974 u76 76),Z7648,(R u1 Z3 1)⟩,⟨(R u79 Z746 79),(R Z4913 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1899,(R (R Z5722 u38 38) u120 120),Z1899,Z1899⟩,⟨(R u63 Z3036 63),(R (R Z6833 u30 30) u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z158,(R Z4178 u120 120),Z7757,Z158⟩,⟨(R (R Z996 u24 24) u52 52),(R Z5035 u76 76),(R (R Z996 u24 24) u52 52),(R (R Z996 u24 24) u52 52)⟩,⟨(R u42 Z2143 42),Z6012,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u63 Z3239 63),Z7048,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z360,(R Z4460 u120 120),Z360,Z360⟩,⟨Z1290,(R Z5222 u84 84),Z1290,Z1290⟩,⟨(R u42 Z2361 42),Z6232,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3456,Z7184,Z3456,Z3456⟩⟩,⟨⟨Z580,(R (R Z4748 u76 76) u120 120),Z580,Z580⟩,⟨Z1447,Z5515,Z1447,Z1447⟩,⟨(R u113 Z2731 113),Z6587,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3670,(R (R Z7349 u30 30) u94 94),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4030,Z7676,(R u65 Z27 65)⟩,⟨(R u15 Z763 15),(R (R Z4936 u76 76) u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1956,(R Z5751 u120 120),Z1956,Z1956⟩,⟨(R u124 Z3113 124),Z6869,(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4222 u84 84),Z7808,(R u65 Z225 65)⟩,⟨(R u86 Z1112 86),(R Z5068 u84 84),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2191,Z6079,Z2191,Z2191⟩,⟨(R u127 Z3263 127),Z7106,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4524,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1324,(R Z5246 u84 84),Z1324,Z1324⟩,⟨Z2398,(R (R Z6449 u30 30) u94 94),Z2398,Z2398⟩,⟨Z3508,Z7232,Z3508,Z3508⟩⟩,⟨⟨(R u15 Z633 15),(R Z4780 u84 84),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5553 u38 38),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u86 Z2789 86),Z6668,(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3741,Z7397,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4080 u76 76),(R (R Z7697 u30 30) u94 94),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4976 u76 76) u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2002,Z5831,Z2002,Z2002⟩,⟨(R u127 Z3162 127),Z6931,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z277,Z4326,Z277,Z277⟩,⟨(R u88 Z1161 88),Z5114,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2249,Z6131,Z2249,Z2249⟩,⟨Z3319,(R (R Z7127 u30 30) u94 94),Z3319,Z3319⟩⟩,⟨⟨Z460,(R Z4618 u38 38),Z460,Z460⟩,⟨Z1362,(R (R Z5281 u38 38) u84 84),Z1362,Z1362⟩,⟨Z2476,Z6492,Z2476,Z2476⟩,⟨Z3566,Z7253,Z3566,Z3566⟩⟩,⟨⟨(R Z692 u30 30),Z4827,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5585 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2883 u24 24),Z6743,(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3816,(R Z7469 u104 104),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4132,(R (R Z7722 u30 30) u94 94),(R u1 Z104 1)⟩,⟨Z923,(R Z5004 u76 76),Z923,Z923⟩,⟨Z2109,Z5962,Z2109,Z2109⟩,⟨Z3211,Z6999,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z309 15),Z4405,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1262,(R Z5161 u38 38),Z1262,Z1262⟩,⟨Z2338,Z6166,Z2338,Z2338⟩,⟨Z3392,Z7158,Z3392,Z3392⟩⟩,⟨⟨Z512,(R Z4710 u120 120),Z512,Z512⟩,⟨Z1394,Z5418,Z1394,Z1394⟩,⟨(R u113 Z2537 113),(R (R Z6532 u30 30) u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3620,Z7289,Z3620,Z3620⟩⟩,⟨⟨(R Z721 u94 94),(R Z4872 u38 38),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1817 u115 115),Z5639,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u113 Z2958 113),Z6774,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3874,Z7622,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3982 u84 84),Z7655,(R u1 Z9 1)⟩,⟨(R u79 Z750 79),(R Z4920 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1906,Z5728,Z1906,Z1906⟩,⟨(R u127 (R u124 Z3051 124) 127),(R (R Z6838 u30 30) u94 94),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R Z166 u36 36),(R Z4194 u84 84),Z7762,(R Z166 u36 36)⟩,⟨(R Z1046 u22 22),(R Z5046 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u42 Z2147 42),Z6024,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u127 Z3249 127),Z7058,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z376 u24 24),Z4472,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1297,(R Z5227 u84 84),Z1297,Z1297⟩,⟨Z2377,Z6276,Z2377,Z2377⟩,⟨Z3463,Z7197,Z3463,Z3463⟩⟩,⟨⟨Z587,Z4755,Z587,Z587⟩,⟨(R Z1470 u30 30),Z5520,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2739 113),Z6611,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3688,Z7356,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4038 u120 120),Z7681,(R u65 Z31 65)⟩,⟨(R u15 Z767 15),(R (R Z4957 u38 38) u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1967,(R Z5795 u38 38),Z1967,Z1967⟩,⟨(R u124 Z3120 124),Z6877,(R u124 Z3120 124),(R u124 Z3120 124)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4238 u84 84),(R Z7822 u104 104),(R u65 Z237 65)⟩,⟨(R u86 Z1121 86),Z5088,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2214,Z6087,Z2214,Z2214⟩,⟨(R u63 Z3268 63),Z7112,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4538,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1334,(R Z5254 u84 84),Z1334,Z1334⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6456,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3517,(R (R Z7238 u30 30) u94 94),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z647 79),Z4802,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5558 u38 38),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 Z2811 63),Z6684,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3760,Z7424,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4100 u76 76),(R (R Z7704 u30 30) u94 94),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4982 u38 38) u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2024 u104 104),Z5853,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3166 127),(R Z6975 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u86 Z285 86),Z4350,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5124 u120 120),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u124 (R u100 Z2276 100) 124),Z6139,(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,⟨Z3324,Z7133,Z3324,Z3324⟩⟩,⟨⟨(R u42 Z472 42),Z4636,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1370,(R Z5288 u84 84),Z1370,Z1370⟩,⟨(R Z2501 u104 104),(R (R Z6500 u30 30) u94 94),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3589,Z7260,Z3589,Z3589⟩⟩,⟨⟨(R Z696 u30 30),(R Z4840 u38 38),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5595 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2920 49),Z6751,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3827,Z7568,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4138,(R (R Z7728 u30 30) u94 94),(R u65 Z118 65)⟩,⟨Z941,(R (R Z5009 u76 76) u120 120),Z941,Z941⟩,⟨Z2128,Z5984,Z2128,Z2128⟩,⟨Z3224,(R Z7021 u104 104),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z328 79),(R Z4412 u120 120),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1268,Z5168,Z1268,Z1268⟩,⟨Z2343,Z6186,Z2343,Z2343⟩,⟨Z3397,Z7163,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z519 15),(R Z4728 u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1399,Z5430,Z1399,Z1399⟩,⟨(R u49 Z2547 49),Z6546,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3639,(R (R Z7321 u30 30) u94 94),Z3639,Z3639⟩⟩,⟨⟨(R u15 Z727 15),Z4882,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u100 Z1853 100),Z5649,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u42 Z2982 42),Z6817,(R u42 Z2982 42),(R u42 Z2982 42)⟩,⟨Z3880,(R (R Z7635 u30 30) u94 94),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3996,Z7663,(R u65 Z19 65)⟩,⟨(R u79 Z754 79),(R (R Z4925 u76 76) u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1913,Z5739,Z1913,Z1913⟩,⟨(R u124 (R u116 Z3099 116) 124),Z6844,(R u124 (R u116 Z3099 116) 124),(R u124 (R u116 Z3099 116) 124)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4206 u84 84),(R Z7780 u104 104),(R (R Z188 u76 76) u84 84)⟩,⟨(R u86 Z1053 86),(R Z5053 u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u42 Z2151 42),Z6036,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u127 Z3253 127),Z7067,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4498,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1304,(R (R Z5232 u84 84) u120 120),Z1304,Z1304⟩,⟨Z2384,Z6328,Z2384,Z2384⟩,⟨Z3489,Z7217,Z3489,Z3489⟩⟩,⟨⟨Z618,Z4764,Z618,Z618⟩,⟨(R Z1494 u94 94),(R Z5533 u38 38),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2750,(R Z6632 u104 104),Z2750,Z2750⟩,⟨Z3716,Z7361,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4052 u76 76),(R (R Z7688 u30 30) u94 94),(R u1 Z36 1)⟩,⟨(R u79 Z788 79),(R (R Z4963 u76 76) u120 120),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1972 u104 104),(R Z5806 u38 38),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u63 Z3127 63),Z6899,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z247,(R (R Z4243 u84 84) u120 120),(R Z7829 u104 104),Z247⟩,⟨Z1142,Z5102,Z1142,Z1142⟩,⟨Z2236,Z6104,Z2236,Z2236⟩,⟨(R u127 (R u124 Z3291 124) 127),(R (R Z7118 u30 30) u94 94),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4550,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1338,(R Z5262 u84 84),Z1338,Z1338⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6464,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3525,(R (R Z7242 u30 30) u94 94),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z658 79),Z4815,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1629 u30 30),Z5565,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u63 Z2826 63),(R Z6724 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3764,(R (R Z7434 u30 30) u94 94),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4109 u76 76) u120 120),(R (R Z7711 u30 30) u94 94),(R u65 Z69 65)⟩,⟨(R Z885 u22 22),(R (R Z4988 u76 76) u120 120),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z2029,(R Z5863 u120 120),Z2029,Z2029⟩,⟨Z3194,(R (R Z6982 u30 30) u94 94),Z3194,Z3194⟩⟩,⟨⟨(R u86 Z290 86),(R Z4360 u120 120),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u120 120),Z5142,(R (R u88 (R Z1233 u84 84) 88) u120 120),(R (R u88 (R Z1233 u84 84) 88) u120 120)⟩,⟨Z2316,Z6147,Z2316,Z2316⟩,⟨Z3353,Z7143,Z3353,Z3353⟩⟩,⟨⟨Z491,Z4680,Z491,Z491⟩,⟨Z1381,(R Z5299 u84 84),Z1381,Z1381⟩,⟨(R Z2505 u104 104),(R (R Z6512 u30 30) u94 94),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3596,(R Z7273 u104 104),Z3596,Z3596⟩⟩,⟨⟨Z706,Z4853,Z706,Z706⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5605 u120 120),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u113 Z2940 113),(R Z6757 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3831,(R (R (R Z7581 u30 30) u94 94) u104 104),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4148,Z7743,(R u65 Z129 65)⟩,⟨(R (R Z966 u84 84) u115 115),(R (R Z5024 u38 38) u76 76),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨(R Z2134 u106 106),Z5994,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3228 u94 94),Z7030,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z340 79),Z4426,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1277,Z5183,Z1277,Z1277⟩,⟨Z2348,Z6196,Z2348,Z2348⟩,⟨Z3434,Z7169,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z555 79),(R Z4737 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1406,(R Z5477 u38 38),Z1406,Z1406⟩,⟨(R u49 Z2551 49),Z6552,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3645,Z7338,Z3645,Z3645⟩⟩,⟨⟨(R u15 Z732 15),Z4900,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z5659,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u124 Z2992 124),Z6823,(R u124 Z2992 124),(R u124 Z2992 124)⟩,⟨Z3886,(R (R Z7639 u30 30) u94 94),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4006,(R Z7671 u104 104),(R u65 Z23 65)⟩,⟨(R u15 Z759 15),(R (R Z4931 u76 76) u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1920,(R Z5744 u120 120),Z1920,Z1920⟩,⟨(R u124 (R u116 Z3106 116) 124),(R Z6864 u104 104),(R u124 (R u116 Z3106 116) 124),(R u124 (R u116 Z3106 116) 124)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4211 u84 84),(R Z7798 u104 104),(R u1 Z201 1)⟩,⟨Z1075,(R Z5062 u84 84),Z1075,Z1075⟩,⟨(R u42 Z2155 42),Z6062,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u127 Z3258 127),Z7097,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4518 u38 38),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1316,(R (R Z5238 u38 38) u84 84),Z1316,Z1316⟩,⟨Z2394,Z6411,Z2394,Z2394⟩,⟨Z3496,Z7228,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z622 15),(R Z4773 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1499,Z5538,Z1499,Z1499⟩,⟨(R (R Z2776 u22 22) u38 38),Z6655,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3735,(R Z7381 u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4064 u76 76),(R (R Z7692 u30 30) u94 94),(R u1 Z40 1)⟩,⟨(R Z810 u76 76),(R Z4971 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1976 u104 104),(R Z5813 u38 38),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u127 Z3151 127),Z6912,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4318,Z7836,(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1154 u24 24),Z5109,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2241,Z6123,Z2241,Z2241⟩,⟨(R u127 (R u124 Z3297 124) 127),(R (R Z7122 u30 30) u94 94),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4604 u38 38),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1343,(R Z5267 u84 84),Z1343,Z1343⟩,⟨Z2454,Z6474,Z2454,Z2454⟩,⟨Z3543,(R (R Z7247 u30 30) u94 94),Z3543,Z3543⟩⟩,⟨⟨Z671,Z4821,Z671,Z671⟩,⟨(R Z1655 u94 94),(R Z5578 u120 120),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R Z2855 u115 115) u120 120),(R (R Z6737 u30 30) u94 94),(R (R Z2855 u115 115) u120 120),(R (R Z2855 u115 115) u120 120)⟩,⟨Z3774,(R (R Z7439 u30 30) u94 94),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z88,(R Z4118 u76 76),(R (R (R Z7716 u30 30) u94 94) u104 104),Z88⟩,⟨(R u86 Z907 86),(R Z4994 u76 76),(R u86 Z907 86),(R u86 Z907 86)⟩,⟨Z2050,Z5939,Z2050,Z2050⟩,⟨(R Z3201 u30 30),(R (R Z6988 u30 30) u94 94),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z300,Z4378,Z300,Z300⟩,⟨Z1247,Z5147,Z1247,Z1247⟩,⟨Z2326,Z6151,Z2326,Z2326⟩,⟨Z3373,(R Z7153 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4696,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1389,(R Z5306 u84 84),Z1389,Z1389⟩,⟨(R u49 Z2524 49),(R (R Z6520 u30 30) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3616,Z7279,Z3616,Z3616⟩⟩,⟨⟨Z715,Z4858,Z715,Z715⟩,⟨(R Z1789 u36 36),(R Z5621 u38 38),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2952 113),Z6763,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3861,(R (R Z7587 u30 30) u94 94),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z146,Z4170,(R Z7752 u104 104),Z146⟩,⟨Z978,(R Z5030 u76 76),Z978,Z978⟩,⟨(R u42 Z2139 42),(R Z6004 u104 104),(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u63 Z3234 63),(R (R Z7042 u30 30) u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4450,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1285,(R Z5208 u84 84),Z1285,Z1285⟩,⟨(R u42 Z2354 42),(R Z6208 u104 104),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3451,Z7178,Z3451,Z3451⟩⟩,⟨⟨Z567,(R Z4743 u76 76),Z567,Z567⟩,⟨(R u124 Z1424 124),Z5499,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u49 Z2706 49),Z6568,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3661,(R (R Z7344 u30 30) u94 94),Z3661,Z3661⟩⟩,⟨⟨(R u79 Z742 79),(R Z4907 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1892 u38 38),(R Z5702 u120 120),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z3016 u106 106) u114 114),(R (R Z6829 u30 30) u94 94),(R (R Z3016 u106 106) u114 114),(R (R Z3016 u106 106) u114 114)⟩,⟨Z3927,Z7644,Z3927,Z3927⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3976 u76 76),Z7650,(R u1 Z4 1)⟩,⟨(R u79 Z747 79),(R Z4916 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1900,(R Z5724 u38 38),Z1900,Z1900⟩,⟨(R u63 Z3037 63),(R (R Z6834 u30 30) u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z163 u36 36),(R Z4180 u120 120),Z7758,(R Z163 u36 36)⟩,⟨Z1023,(R Z5042 u76 76),Z1023,Z1023⟩,⟨(R u42 Z2144 42),Z6014,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u63 Z3241 63),Z7049,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z364,Z4466,Z364,Z364⟩,⟨Z1291,(R Z5223 u84 84),Z1291,Z1291⟩,⟨Z2364,(R (R Z6250 u30 30) u94 94),Z2364,Z2364⟩,⟨Z3458,Z7187,Z3458,Z3458⟩⟩,⟨⟨Z581,(R Z4750 u76 76),Z581,Z581⟩,⟨Z1464,Z5516,Z1464,Z1464⟩,⟨(R u113 Z2732 113),Z6600,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3680,(R (R Z7351 u30 30) u94 94),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4032,Z7677,(R u65 Z28 65)⟩,⟨(R u15 Z764 15),(R Z4952 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1957,(R Z5791 u38 38),Z1957,Z1957⟩,⟨(R u124 (R u116 Z3114 116) 124),Z6870,(R u124 (R u116 Z3114 116) 124),(R u124 (R u116 Z3114 116) 124)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4232 u84 84),Z7811,(R u65 Z226 65)⟩,⟨(R u88 (R u86 Z1114 86) 88),(R Z5069 u84 84),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨Z2210,Z6080,Z2210,Z2210⟩,⟨Z3264,(R (R Z7107 u30 30) u94 94),Z3264,Z3264⟩⟩,⟨⟨(R u1 Z415 1),Z4532,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1328,(R Z5247 u84 84),Z1328,Z1328⟩,⟨(R Z2399 u106 106),(R (R Z6450 u30 30) u94 94),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3510,Z7233,Z3510,Z3510⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4781 u84 84) u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5554 u38 38),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u86 Z2799 86),Z6670,(R u86 Z2799 86),(R u86 Z2799 86)⟩,⟨Z3756,(R (R Z7412 u30 30) u94 94),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4086 u38 38) u76 76),(R (R (R Z7698 u30 30) u94 94) u104 104),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4978 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2015,(R Z5832 u120 120),Z2015,Z2015⟩,⟨(R u127 Z3163 127),Z6945,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u86 Z281 86),Z4328,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u88 Z1162 88),Z5116,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u42 Z2255 42),Z6132,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3320,(R Z7130 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u42 Z463 42),Z4633,(R u42 Z463 42),(R u42 Z463 42)⟩,⟨Z1364,(R (R (R Z5282 u38 38) u84 84) u120 120),Z1364,Z1364⟩,⟨Z2477,(R (R Z6494 u30 30) u94 94),Z2477,Z2477⟩,⟨Z3572,Z7255,Z3572,Z3572⟩⟩,⟨⟨Z693,(R Z4829 u38 38),Z693,Z693⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5587,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2884 u24 24) u52 52),Z6744,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩,⟨Z3817,(R Z7470 u104 104),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4133,(R (R Z7723 u30 30) u94 94),(R u65 Z115 65)⟩,⟨Z924,(R Z5006 u76 76),Z924,Z924⟩,⟨Z2121,Z5964,Z2121,Z2121⟩,⟨Z3215,Z7000,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z314 15),Z4407,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1264,(R (R Z5162 u38 38) u120 120),Z1264,Z1264⟩,⟨Z2339,Z6168,Z2339,Z2339⟩,⟨Z3393,Z7159,Z3393,Z3393⟩⟩,⟨⟨(R u15 Z513 15),(R Z4712 u120 120),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1395,(R Z5422 u38 38),Z1395,Z1395⟩,⟨(R u113 Z2538 113),Z6535,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3632,Z7292,Z3632,Z3632⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z4873 u38 38) u120 120),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u100 Z1846 100),(R Z5640 u120 120),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2961,Z6775,Z2961,Z2961⟩,⟨Z3875,Z7626,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3984 u84 84),Z7656,(R u1 Z12 1)⟩,⟨(R u79 Z751 79),(R (R Z4922 u76 76) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1907,(R Z5729 u120 120),Z1907,Z1907⟩,⟨(R u127 Z3056 127),(R Z6841 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z167 u36 36),(R Z4196 u84 84),Z7765,(R Z167 u36 36)⟩,⟨(R Z1048 u22 22),(R Z5047 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u42 Z2148 42),Z6028,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u127 Z3250 127),(R Z7061 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4478 u38 38),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1298,(R Z5229 u84 84),Z1298,Z1298⟩,⟨Z2378,Z6302,Z2378,Z2378⟩,⟨Z3465,Z7201,Z3465,Z3465⟩⟩,⟨⟨Z588,Z4757,Z588,Z588⟩,⟨(R Z1471 u30 30),Z5521,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2743 113),Z6612,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3689,Z7357,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4040 u120 120),Z7683,(R u65 Z32 65)⟩,⟨(R u15 Z768 15),(R Z4958 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1968,(R Z5802 u38 38),Z1968,Z1968⟩,⟨Z3124,Z6880,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z238 65),(R Z4240 u84 84),(R Z7823 u104 104),(R u65 Z238 65)⟩,⟨(R (R u86 Z1127 86) u94 94),Z5089,(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨Z2217,Z6098,Z2217,Z2217⟩,⟨(R u63 Z3272 63),Z7113,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4540,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1335 u94 94),(R (R Z5255 u84 84) u120 120),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6458,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3519,(R (R Z7239 u30 30) u94 94),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z648 79),(R Z4804 u38 38),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1606,Z5561,Z1606,Z1606⟩,⟨(R u63 Z2814 63),Z6698,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3761,Z7428,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4102 u76 76),(R (R (R Z7705 u30 30) u94 94) u104 104),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4983 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2025 u104 104),Z5856,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3175,Z6976,Z3175,Z3175⟩⟩,⟨⟨(R u86 Z287 86),Z4354,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5126,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u124 (R u100 Z2285 100) 124),Z6140,(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,⟨Z3325,Z7135,Z3325,Z3325⟩⟩,⟨⟨(R u42 Z475 42),(R Z4638 u120 120),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1371,(R (R Z5289 u84 84) u120 120),Z1371,Z1371⟩,⟨(R Z2502 u104 104),(R (R (R Z6505 u30 30) u94 94) u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3591,(R Z7265 u104 104),Z3591,Z3591⟩⟩,⟨⟨(R Z697 u30 30),Z4845,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1712,(R Z5599 u38 38),Z1712,Z1712⟩,⟨(R u49 Z2921 49),Z6752,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3828,(R Z7571 u104 104),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4140,(R (R Z7729 u30 30) u94 94),(R u65 Z126 65)⟩,⟨Z960,(R Z5011 u76 76),Z960,Z960⟩,⟨(R Z2130 u106 106),(R (R Z5986 u30 30) u94 94),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3225 u94 94),Z7022,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z331 79),Z4420,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1271,(R Z5169 u120 120),Z1271,Z1271⟩,⟨Z2344,Z6188,Z2344,Z2344⟩,⟨Z3399,Z7165,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z531 15),(R Z4733 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1400,Z5460,Z1400,Z1400⟩,⟨(R u49 Z2548 49),Z6547,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3641,(R (R Z7332 u30 30) u94 94),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z728 15),Z4890,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z5651 u120 120),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨Z2983,(R (R Z6818 u30 30) u94 94),Z2983,Z2983⟩,⟨Z3881,(R (R (R Z7636 u30 30) u94 94) u104 104),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3998,(R Z7667 u104 104),(R u65 Z20 65)⟩,⟨(R u79 Z755 79),(R (R Z4926 u76 76) u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1917,(R Z5740 u120 120),Z1917,Z1917⟩,⟨(R u124 Z3100 124),Z6847,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z194,(R Z4208 u84 84),(R Z7781 u104 104),Z194⟩,⟨(R u86 Z1057 86),(R (R Z5055 u76 76) u120 120),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u42 Z2152 42),Z6055,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u127 Z3254 127),(R (R Z7071 u30 30) u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4502 u120 120),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1308,(R Z5234 u84 84),Z1308,Z1308⟩,⟨Z2388,Z6348,Z2388,Z2388⟩,⟨Z3491,(R Z7220 u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z619 15),(R Z4765 u120 120),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1495 u94 94),Z5534,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2753,(R Z6636 u104 104),Z2753,Z2753⟩,⟨Z3718,(R Z7363 u104 104),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4053 u76 76) u84 84),(R (R Z7689 u30 30) u94 94),(R u1 Z37 1)⟩,⟨(R u79 Z792 79),(R Z4966 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1973 u104 104),(R Z5807 u38 38),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u63 Z3128 63),Z6905,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z249,(R (R Z4244 u84 84) u120 120),(R Z7832 u104 104),Z249⟩,⟨Z1145,Z5104,Z1145,Z1145⟩,⟨Z2237,Z6108,Z2237,Z2237⟩,⟨(R u127 Z3293 127),(R (R Z7119 u30 30) u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4552,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1339 u94 94),(R Z5263 u84 84),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6466 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3536,(R (R Z7243 u30 30) u94 94),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z659 79),(R Z4817 u38 38),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5572,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u127 Z2846 127),Z6731,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3765,(R (R Z7436 u30 30) u94 94),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4110 u76 76) u120 120),(R (R (R Z7712 u30 30) u94 94) u104 104),(R u65 Z70 65)⟩,⟨(R Z887 u22 22),(R Z4990 u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2038,Z5865,Z2038,Z2038⟩,⟨Z3198,(R (R (R Z6985 u30 30) u94 94) u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u86 Z292 86),Z4366,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1235,Z5143,Z1235,Z1235⟩,⟨Z2317,Z6148,Z2317,Z2317⟩,⟨Z3357,Z7147,Z3357,Z3357⟩⟩,⟨⟨Z502,(R Z4684 u120 120),Z502,Z502⟩,⟨Z1382,(R (R Z5300 u84 84) u120 120),Z1382,Z1382⟩,⟨(R u49 Z2509 49),(R (R Z6514 u30 30) u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3613,(R Z7274 u104 104),Z3613,Z3613⟩⟩,⟨⟨Z708,Z4854,Z708,Z708⟩,⟨Z1765,Z5607,Z1765,Z1765⟩,⟨(R u113 Z2943 113),Z6758,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3832,(R (R Z7583 u30 30) u94 94),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4154 u38 38),(R Z7748 u104 104),(R u65 Z130 65)⟩,⟨(R (R Z967 u84 84) u115 115),(R (R Z5025 u38 38) u76 76),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨Z2135,Z5998,Z2135,Z2135⟩,⟨(R Z3229 u94 94),Z7036,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z341 79),Z4428,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1280,Z5186,Z1280,Z1280⟩,⟨(R u42 Z2349 42),Z6200,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3436,Z7172,Z3436,Z3436⟩⟩,⟨⟨(R u79 Z556 79),(R Z4738 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1408,(R (R Z5478 u38 38) u120 120),Z1408,Z1408⟩,⟨(R u49 Z2610 49),Z6554,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3647,Z7339,Z3647,Z3647⟩⟩,⟨⟨(R u15 Z734 15),(R Z4902 u120 120),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R Z5660 u120 120),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u124 Z2995 124),Z6824,(R u124 Z2995 124),(R u124 Z2995 124)⟩,⟨Z3895,(R (R Z7641 u30 30) u94 94),Z3895,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4008,(R Z7672 u104 104),(R u65 Z24 65)⟩,⟨(R u15 Z760 15),(R (R Z4932 u76 76) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1922,Z5746,Z1922,Z1922⟩,⟨(R u124 (R u116 Z3108 116) 124),(R Z6865 u104 104),(R u124 (R u116 Z3108 116) 124),(R u124 (R u116 Z3108 116) 124)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4212 u84 84),(R Z7799 u104 104),(R u1 Z211 1)⟩,⟨(R u88 (R u86 Z1103 86) 88),(R (R Z5064 u38 38) u84 84),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R u42 Z2156 42),Z6063,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u127 Z3259 127),(R Z7100 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4519 u38 38),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1317,(R Z5239 u84 84),Z1317,Z1317⟩,⟨(R Z2395 u106 106),(R Z6424 u104 104),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3498,Z7229,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4775 u38 38) u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5539 u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6656,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3737,(R Z7382 u104 104),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4068 u76 76),(R (R Z7693 u30 30) u94 94),(R u1 Z41 1)⟩,⟨Z811,(R Z4973 u76 76),Z811,Z811⟩,⟨Z1977,(R (R Z5815 u38 38) u120 120),Z1977,Z1977⟩,⟨(R u127 Z3152 127),Z6913,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4320,Z7839,(R (R Z272 u22 22) u38 38)⟩,⟨(R u88 Z1156 88),Z5110,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2242,Z6124,Z2242,Z2242⟩,⟨(R u127 Z3300 127),(R (R Z7123 u30 30) u94 94),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4606 u38 38),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1355,(R (R Z5277 u38 38) u84 84),Z1355,Z1355⟩,⟨Z2465,Z6475,Z2465,Z2465⟩,⟨Z3553,(R Z7250 u104 104),Z3553,Z3553⟩⟩,⟨⟨Z676,Z4822,Z676,Z676⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5580,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2862,Z6738,Z2862,Z2862⟩,⟨Z3792,(R (R Z7440 u30 30) u94 94),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4122 u84 84),(R (R (R Z7717 u30 30) u94 94) u104 104),(R u1 Z90 1)⟩,⟨(R (R Z914 u84 84) u114 114),(R Z4998 u76 76),(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5956,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R Z3202 u30 30),(R (R Z6991 u30 30) u94 94),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4386 u38 38),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1248,(R Z5157 u38 38),Z1248,Z1248⟩,⟨Z2328,Z6152,Z2328,Z2328⟩,⟨Z3375,(R Z7154 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4698 u120 120),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1390,(R (R Z5307 u84 84) u120 120),Z1390,Z1390⟩,⟨(R u113 Z2534 113),(R (R Z6526 u30 30) u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3617,Z7282,Z3617,Z3617⟩⟩,⟨⟨(R Z718 u94 94),(R Z4868 u38 38),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u100 Z1796 100),(R (R Z5622 u38 38) u120 120),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2953 113),Z6767,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3866,Z7596,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z149,Z4172,(R Z7753 u104 104),Z149⟩,⟨Z984,(R Z5031 u76 76),Z984,Z984⟩,⟨(R u42 Z2140 42),Z6007,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u63 Z3235 63),Z7043,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z353,Z4454,Z353,Z353⟩,⟨Z1286,(R Z5211 u84 84),Z1286,Z1286⟩,⟨(R u42 Z2355 42),Z6212,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3452,(R Z7181 u104 104),Z3452,Z3452⟩⟩,⟨⟨Z573,(R Z4745 u76 76),Z573,Z573⟩,⟨(R u124 Z1427 124),(R Z5503 u120 120),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u49 Z2707 49),Z6579,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3663,(R (R Z7345 u30 30) u94 94),Z3663,Z3663⟩⟩,⟨⟨(R u79 Z743 79),(R Z4908 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1893 u38 38),(R Z5717 u38 38),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z3018,(R (R Z6830 u30 30) u94 94),Z3018,Z3018⟩,⟨Z3931,(R Z7645 u104 104),Z3931,Z3931⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3978,Z7651,(R u1 Z5 1)⟩,⟨(R u79 Z748 79),(R Z4917 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1901,Z5726,Z1901,Z1901⟩,⟨(R u127 (R u124 Z3045 124) 127),(R (R Z6835 u30 30) u94 94),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R Z164 u36 36),Z4186,Z7759,(R Z164 u36 36)⟩,⟨Z1037,(R Z5043 u76 76),Z1037,Z1037⟩,⟨(R u42 Z2145 42),Z6015,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u63 Z3247 63),Z7052,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z366,Z4468,Z366,Z366⟩,⟨Z1292,(R Z5224 u84 84),Z1292,Z1292⟩,⟨(R u42 Z2367 42),(R (R Z6251 u30 30) u94 94),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3460,Z7190,Z3460,Z3460⟩⟩,⟨⟨Z585,(R Z4751 u84 84),Z585,Z585⟩,⟨Z1465,Z5517,Z1465,Z1465⟩,⟨(R u113 Z2733 113),(R Z6604 u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3684,(R (R Z7352 u30 30) u94 94),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4034,Z7678,(R u65 Z29 65)⟩,⟨(R u15 Z765 15),(R Z4953 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1958,(R Z5792 u38 38),Z1958,Z1958⟩,⟨(R u124 (R u116 Z3115 116) 124),Z6873,(R u124 (R u116 Z3115 116) 124),(R u124 (R u116 Z3115 116) 124)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4234 u84 84),(R Z7818 u104 104),(R u65 Z227 65)⟩,⟨(R u88 (R u86 Z1115 86) 88),(R (R Z5070 u84 84) u120 120),(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨Z2211,Z6083,Z2211,Z2211⟩,⟨(R u63 Z3266 63),Z7108,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u1 Z420 1),Z4534,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1329,(R (R Z5249 u38 38) u84 84),Z1329,Z1329⟩,⟨(R Z2400 u106 106),(R (R Z6452 u30 30) u94 94),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3512,Z7234,Z3512,Z3512⟩⟩,⟨⟨(R u79 Z645 79),(R Z4783 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5555 u38 38),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2800 u114 114) u120 120),Z6672,(R (R Z2800 u114 114) u120 120),(R (R Z2800 u114 114) u120 120)⟩,⟨Z3758,(R Z7416 u104 104),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4092 u76 76),(R (R Z7700 u30 30) u94 94),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4979 u76 76),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2016,Z5834,Z2016,Z2016⟩,⟨(R u127 Z3164 127),(R (R Z6971 u30 30) u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z282,(R Z4334 u38 38),Z282,Z282⟩,⟨(R u88 Z1165 88),(R Z5118 u38 38),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u100 Z2273 100),Z6135,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3321,Z7131,Z3321,Z3321⟩⟩,⟨⟨Z470,Z4634,Z470,Z470⟩,⟨Z1366,(R (R Z5284 u38 38) u84 84),Z1366,Z1366⟩,⟨Z2478,(R (R Z6495 u30 30) u94 94),Z2478,Z2478⟩,⟨Z3575,Z7256,Z3575,Z3575⟩⟩,⟨⟨(R Z694 u30 30),Z4830,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5590,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2885 u24 24) u52 52),Z6746,(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩,⟨Z3823,Z7479,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4135,(R (R Z7725 u30 30) u94 94),(R u65 Z116 65)⟩,⟨Z935,(R Z5007 u76 76),Z935,Z935⟩,⟨Z2122,Z5967,Z2122,Z2122⟩,⟨Z3217,Z7008,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z317 15),Z4408,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1265,(R Z5164 u38 38),Z1265,Z1265⟩,⟨Z2341,Z6172,Z2341,Z2341⟩,⟨Z3394,Z7161,Z3394,Z3394⟩⟩,⟨⟨(R u15 Z517 15),Z4718,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1396,Z5427,Z1396,Z1396⟩,⟨(R (R (R u113 Z2540 113) u114 114) u115 115),Z6539,(R (R (R u113 Z2540 113) u114 114) u115 115),(R (R (R u113 Z2540 113) u114 114) u115 115)⟩,⟨Z3633,(R (R Z7296 u30 30) u94 94),Z3633,Z3633⟩⟩,⟨⟨(R Z723 u94 94),(R Z4875 u38 38),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z5643,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨Z2965,(R (R Z6782 u30 30) u94 94),Z2965,Z2965⟩,⟨Z3878,(R (R Z7633 u30 30) u94 94),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3990,(R Z7660 u104 104),(R u1 Z16 1)⟩,⟨(R u79 Z752 79),(R (R Z4923 u76 76) u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1911,Z5731,Z1911,Z1911⟩,⟨(R u127 Z3057 127),Z6842,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u100 Z174 100),(R Z4200 u84 84),Z7768,(R u100 Z174 100)⟩,⟨(R u86 Z1051 86),(R Z5050 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u42 Z2149 42),Z6031,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u127 Z3251 127),Z7062,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z378 u24 24),Z4482,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1302,(R Z5230 u84 84),Z1302,Z1302⟩,⟨Z2382,(R (R Z6306 u30 30) u94 94),Z2382,Z2382⟩,⟨Z3467,Z7215,Z3467,Z3467⟩⟩,⟨⟨Z589,(R Z4759 u38 38),Z589,Z589⟩,⟨Z1490,Z5528,Z1490,Z1490⟩,⟨(R u113 Z2744 113),Z6615,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3703,Z7358,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4046,Z7684,(R u65 Z34 65)⟩,⟨(R u79 Z786 79),(R Z4960 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1969,(R Z5803 u38 38),Z1969,Z1969⟩,⟨(R u63 Z3125 63),(R (R Z6890 u30 30) u94 94),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4241 u84 84) u120 120),(R Z7826 u104 104),(R u65 Z239 65)⟩,⟨Z1129,Z5091,Z1129,Z1129⟩,⟨Z2229,Z6100,Z2229,Z2229⟩,⟨(R u63 Z3273 63),Z7114,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4542 u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1336 u94 94),(R (R Z5259 u38 38) u84 84),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6462,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3521,(R (R Z7240 u30 30) u94 94),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z656 79),Z4813,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1627 u24 24) u30 30),Z5562,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u63 Z2815 63),Z6712,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3762,Z7429,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4106 u76 76),(R (R Z7707 u30 30) u94 94),(R u65 Z67 65)⟩,⟨Z864,(R Z4985 u76 76),Z864,Z864⟩,⟨(R Z2027 u104 104),(R Z5857 u120 120),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3177,Z6977,Z3177,Z3177⟩⟩,⟨⟨Z288,Z4356,Z288,Z288⟩,⟨(R u88 Z1216 88),(R Z5139 u38 38),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2295,(R Z6144 u104 104),Z2295,Z2295⟩,⟨Z3326,Z7136,Z3326,Z3326⟩⟩,⟨⟨Z476,Z4646,Z476,Z476⟩,⟨Z1375,(R Z5291 u84 84),Z1375,Z1375⟩,⟨Z2503,(R (R (R Z6507 u30 30) u94 94) u104 104),Z2503,Z2503⟩,⟨Z3593,Z7267,Z3593,Z3593⟩⟩,⟨⟨Z702,(R Z4850 u38 38),Z702,Z702⟩,⟨(R (R Z1735 u36 36) u38 38),Z5600,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2927 49),(R (R Z6753 u30 30) u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3829,Z7573,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4142,Z7739,(R u65 Z127 65)⟩,⟨(R Z964 u84 84),(R (R Z5021 u38 38) u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2131 u106 106),Z5991,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3226 u94 94),Z7026,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z334 79),Z4422,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1273,Z5178,Z1273,Z1273⟩,⟨Z2345,(R (R Z6190 u30 30) u94 94),Z2345,Z2345⟩,⟨Z3432,Z7166,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4734 u76 76) u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1402,Z5463,Z1402,Z1402⟩,⟨(R u49 Z2549 49),Z6548,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3642,Z7333,Z3642,Z3642⟩⟩,⟨⟨(R u15 Z730 15),Z4894,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z5654 u38 38),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u42 Z2984 42),Z6819,(R u42 Z2984 42),(R u42 Z2984 42)⟩,⟨Z3884,(R (R Z7637 u30 30) u94 94),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4000,(R Z7668 u104 104),(R u65 Z21 65)⟩,⟨(R u79 Z757 79),(R (R (R Z4928 u38 38) u76 76) u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1918,Z5742,Z1918,Z1918⟩,⟨(R u124 Z3101 124),(R Z6856 u104 104),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4209 u84 84),Z7787,(R u1 Z199 1)⟩,⟨(R u86 Z1058 86),(R Z5059 u84 84),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u42 Z2153 42),Z6056,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u127 Z3255 127),Z7095,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u88 Z391 88),Z4510,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R Z1311 u30 30),(R Z5235 u84 84),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2389,(R (R Z6406 u30 30) u94 94),Z2389,Z2389⟩,⟨Z3493,Z7222,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z620 15),(R Z4770 u84 84),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1496 u94 94),Z5536,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2764,(R Z6652 u104 104),Z2764,Z2764⟩,⟨Z3719,(R Z7377 u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4056 u76 76) u84 84),(R (R (R Z7690 u30 30) u94 94) u104 104),(R u1 Z38 1)⟩,⟨(R u79 Z793 79),(R Z4968 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1974 u104 104),(R Z5810 u38 38),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u63 Z3137 63),(R (R Z6906 u30 30) u94 94),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4250 u84 84),Z7833,(R Z268 u22 22)⟩,⟨(R Z1151 u24 24),(R Z5106 u38 38),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2238,Z6112,Z2238,Z2238⟩,⟨(R u127 Z3294 127),(R (R Z7120 u30 30) u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4590 u38 38),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1340 u94 94),(R Z5264 u84 84),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6468 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3540,(R (R Z7244 u30 30) u94 94),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z660 79),Z4818,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u88 Z1649 88),Z5573,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u127 Z2847 127),Z6735,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3769,(R (R (R Z7437 u30 30) u94 94) u104 104),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4111 u76 76) u120 120),(R (R (R Z7713 u30 30) u94 94) u104 104),(R u65 Z71 65)⟩,⟨Z888,(R Z4991 u76 76),Z888,Z888⟩,⟨Z2039,(R Z5870 u120 120),Z2039,Z2039⟩,⟨(R Z3199 u30 30),(R (R Z6986 u30 30) u94 94),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u86 Z293 86),Z4372,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1236,Z5144,Z1236,Z1236⟩,⟨Z2318,Z6149,Z2318,Z2318⟩,⟨Z3359,Z7150,Z3359,Z3359⟩⟩,⟨⟨(R Z506 u76 76),Z4690,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1387,(R Z5303 u84 84),Z1387,Z1387⟩,⟨(R u49 Z2510 49),(R (R Z6516 u30 30) u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3614,(R Z7277 u104 104),Z3614,Z3614⟩⟩,⟨⟨Z710,Z4855,Z710,Z710⟩,⟨(R Z1787 u36 36),(R Z5617 u38 38),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2946 113),Z6759,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3847,(R (R Z7584 u30 30) u94 94),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z139,Z4158,(R Z7749 u104 104),Z139⟩,⟨Z972,(R (R (R Z5026 u38 38) u76 76) u120 120),Z972,Z972⟩,⟨(R u42 Z2137 42),Z6000,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u63 Z3232 63),Z7040,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4434 u38 38),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1282,(R Z5187 u120 120),Z1282,Z1282⟩,⟨Z2351,Z6204,Z2351,Z2351⟩,⟨Z3437,Z7176,Z3437,Z3437⟩⟩,⟨⟨(R u79 Z557 79),(R Z4740 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1411,Z5484,Z1411,Z1411⟩,⟨(R Z2619 u52 52),Z6555,(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3649,Z7342,Z3649,Z3649⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4904 u76 76) u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z5676 u38 38),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2998,Z6825,Z2998,Z2998⟩,⟨Z3903,(R (R Z7642 u30 30) u94 94),Z3903,Z3903⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4014 u38 38),Z7673,(R u65 Z25 65)⟩,⟨(R u15 Z761 15),(R (R Z4933 u76 76) u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1923,(R Z5747 u120 120),Z1923,Z1923⟩,⟨(R u124 (R u116 Z3111 116) 124),(R Z6867 u104 104),(R u124 (R u116 Z3111 116) 124),(R u124 (R u116 Z3111 116) 124)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4218 u38 38) u84 84),(R Z7802 u104 104),(R u1 Z213 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z5065 u84 84),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u42 Z2159 42),Z6064,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u127 Z3260 127),Z7101,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z406,(R Z4520 u38 38),Z406,Z406⟩,⟨Z1322,(R Z5243 u84 84),Z1322,Z1322⟩,⟨(R Z2396 u106 106),Z6432,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3500,Z7230,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z631 15),(R Z4776 u84 84),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5541,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2787,Z6658,Z2787,Z2787⟩,⟨Z3738,Z7387,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4070 u76 76),(R (R Z7695 u30 30) u94 94),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4974 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1978,Z5824,Z1978,Z1978⟩,⟨(R u127 Z3153 127),Z6916,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4322,Z7845,(R (R Z273 u22 22) u38 38)⟩,⟨(R u88 Z1158 88),Z5111,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u42 Z2243 42),(R (R Z6126 u30 30) u94 94),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3317,(R (R Z7124 u30 30) u94 94),Z3317,Z3317⟩⟩,⟨⟨Z455,(R (R Z4610 u38 38) u120 120),Z455,Z455⟩,⟨Z1356,(R (R Z5279 u38 38) u84 84),Z1356,Z1356⟩,⟨Z2472,Z6476,Z2472,Z2472⟩,⟨Z3559,Z7251,Z3559,Z3559⟩⟩,⟨⟨Z682,(R Z4823 u120 120),Z682,Z682⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5581 u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z6741 u104 104),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,⟨Z3810,(R (R Z7443 u30 30) u94 94),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4124 u84 84),(R (R Z7718 u30 30) u94 94),(R u1 Z91 1)⟩,⟨Z917,(R (R Z4999 u76 76) u120 120),Z917,Z917⟩,⟨Z2083,Z5959,Z2083,Z2083⟩,⟨(R Z3203 u30 30),Z6996,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u15 Z305 15),Z4400,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1259,(R Z5159 u38 38),Z1259,Z1259⟩,⟨Z2329,Z6155,Z2329,Z2329⟩,⟨Z3378,(R Z7156 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R Z510 u106 106),(R Z4700 u120 120),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1392,(R Z5309 u84 84),Z1392,Z1392⟩,⟨(R u113 Z2535 113),(R (R Z6530 u30 30) u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3618,Z7283,Z3618,Z3618⟩⟩,⟨⟨Z719,(R Z4870 u38 38),Z719,Z719⟩,⟨(R u100 Z1798 100),Z5628,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2955 113),(R (R Z6768 u30 30) u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3868,(R Z7598 u104 104),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z152,Z4174,Z7754,Z152⟩,⟨(R (R Z992 u24 24) u52 52),(R Z5032 u76 76),(R (R Z992 u24 24) u52 52),(R (R Z992 u24 24) u52 52)⟩,⟨(R u42 Z2141 42),Z6008,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u63 Z3237 63),(R Z7046 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z354,Z4456,Z354,Z354⟩,⟨Z1287,(R (R Z5213 u38 38) u84 84),Z1287,Z1287⟩,⟨Z2358,Z6216,Z2358,Z2358⟩,⟨Z3454,Z7182,Z3454,Z3454⟩⟩,⟨⟨Z574,(R Z4746 u76 76),Z574,Z574⟩,⟨(R u124 Z1433 124),Z5510,(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R u49 Z2719 49),Z6583,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3665,(R (R (R Z7346 u30 30) u94 94) u104 104),Z3665,Z3665⟩⟩,⟨⟨(R u79 Z744 79),(R Z4910 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1894 u38 38),(R Z5719 u38 38),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z3031 63),(R (R Z6831 u30 30) u94 94),(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨(R Z3939 u38 38),Z7646,(R Z3939 u38 38),(R Z3939 u38 38)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3980,(R Z7653 u104 104),(R u1 Z8 1)⟩,⟨(R u79 Z749 79),(R (R Z4918 u76 76) u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1905,Z5727,Z1905,Z1905⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R Z6837 u30 30) u94 94),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R Z165 u36 36),Z4188,Z7761,(R Z165 u36 36)⟩,⟨Z1038,(R (R Z5044 u76 76) u120 120),Z1038,Z1038⟩,⟨(R u42 Z2146 42),Z6022,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u127 Z3248 127),(R (R Z7057 u30 30) u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4470,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1296,(R (R Z5226 u38 38) u84 84),Z1296,Z1296⟩,⟨Z2376,Z6255,Z2376,Z2376⟩,⟨Z3462,(R (R Z7191 u30 30) u94 94),Z3462,Z3462⟩⟩,⟨⟨Z586,Z4754,Z586,Z586⟩,⟨Z1467,(R Z5518 u120 120),Z1467,Z1467⟩,⟨(R u113 Z2738 113),Z6608,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3686,(R Z7355 u104 104),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4036,Z7680,(R u65 Z30 65)⟩,⟨(R u15 Z766 15),(R Z4955 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1959,(R (R Z5793 u38 38) u120 120),Z1959,Z1959⟩,⟨(R u124 (R u116 Z3117 116) 124),Z6874,(R u124 (R u116 Z3117 116) 124),(R u124 (R u116 Z3117 116) 124)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4236 u84 84),(R Z7819 u104 104),(R u65 Z232 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z5072 u84 84),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2212,Z6084,Z2212,Z2212⟩,⟨(R u63 Z3267 63),(R Z7111 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u1 Z423 1),Z4536,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1330,(R Z5250 u84 84),Z1330,Z1330⟩,⟨Z2401,Z6455,Z2401,Z2401⟩,⟨Z3514,Z7237,Z3514,Z3514⟩⟩,⟨⟨(R u79 Z646 79),Z4799,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5556 u38 38) u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2806,Z6675,Z2806,Z2806⟩,⟨Z3759,(R (R Z7423 u30 30) u94 94),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4098 u76 76),(R (R Z7701 u30 30) u94 94),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4980 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2022,(R Z5836 u120 120),Z2022,Z2022⟩,⟨(R u127 Z3165 127),Z6972,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u86 Z283 86),Z4338,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1181,Z5123,Z1181,Z1181⟩,⟨(R u124 Z2274 124),Z6136,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3323,Z7132,Z3323,Z3323⟩⟩,⟨⟨Z471,Z4635,Z471,Z471⟩,⟨Z1369,(R Z5287 u84 84),Z1369,Z1369⟩,⟨Z2479,(R (R Z6496 u30 30) u94 94),Z2479,Z2479⟩,⟨Z3579,(R Z7258 u104 104),Z3579,Z3579⟩⟩,⟨⟨(R Z695 u30 30),Z4834,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5594,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2912,Z6747,Z2912,Z2912⟩,⟨Z3826,(R (R Z7567 u30 30) u94 94),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4136,(R (R Z7726 u30 30) u94 94),(R u65 Z117 65)⟩,⟨Z940,(R Z5008 u76 76),Z940,Z940⟩,⟨Z2125,Z5982,Z2125,Z2125⟩,⟨Z3220,(R Z7017 u104 104),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z320 15),(R Z4410 u120 120),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1267,Z5167,Z1267,Z1267⟩,⟨Z2342,Z6184,Z2342,Z2342⟩,⟨Z3395,Z7162,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z518 15),(R Z4726 u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1397,(R Z5428 u120 120),Z1397,Z1397⟩,⟨(R u49 Z2546 49),(R Z6544 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3635,Z7299,Z3635,Z3635⟩⟩,⟨⟨(R u15 Z726 15),Z4879,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z5647 u120 120),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u42 Z2971 42),(R (R Z6807 u30 30) u94 94),(R u42 Z2971 42),(R u42 Z2971 42)⟩,⟨Z3879,(R (R Z7634 u30 30) u94 94),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3994,Z7662,(R u1 Z18 1)⟩,⟨(R u79 Z753 79),(R (R Z4924 u76 76) u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1912,Z5738,Z1912,Z1912⟩,⟨(R u127 Z3063 127),Z6843,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u100 Z180 100),(R Z4204 u84 84),(R Z7776 u104 104),(R u100 Z180 100)⟩,⟨(R u86 Z1052 86),(R (R Z5051 u76 76) u120 120),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u42 Z2150 42),Z6032,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u127 Z3252 127),Z7063,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z379 u24 24),Z4494,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1303,(R Z5231 u84 84),Z1303,Z1303⟩,⟨Z2383,(R (R Z6307 u30 30) u94 94),Z2383,Z2383⟩,⟨Z3488,(R (R Z7216 u30 30) u94 94),Z3488,Z3488⟩⟩,⟨⟨Z590,Z4760,Z590,Z590⟩,⟨Z1491,(R Z5529 u120 120),Z1491,Z1491⟩,⟨(R u113 Z2745 113),Z6628,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3710,Z7360,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z35,(R Z4050 u76 76),Z7687,Z35⟩,⟨(R u79 Z787 79),(R Z4962 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1971 u104 104),(R (R Z5804 u38 38) u120 120),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u63 Z3126 63),Z6896,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z244,(R (R Z4242 u84 84) u120 120),(R Z7828 u104 104),Z244⟩,⟨Z1141,(R Z5093 u38 38),Z1141,Z1141⟩,⟨Z2230,Z6102,Z2230,Z2230⟩,⟨(R u63 Z3274 63),Z7117,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4544 u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1337 u94 94),(R Z5260 u84 84),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6463,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3524,(R (R (R Z7241 u30 30) u94 94) u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z657 79),Z4814,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5563 u120 120),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u63 Z2824 63),(R (R Z6720 u30 30) u94 94),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3763,Z7430,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4108 u76 76),(R (R Z7708 u30 30) u94 94),(R u65 Z68 65)⟩,⟨Z878,(R Z4987 u76 76),Z878,Z878⟩,⟨(R Z2028 u104 104),Z5859,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3182,Z6981,Z3182,Z3182⟩⟩,⟨⟨(R u86 Z289 86),(R Z4358 u120 120),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5140,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2300,Z6146,Z2300,Z2300⟩,⟨Z3352,(R Z7138 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u42 Z478 42),Z4678,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1376,(R Z5298 u84 84),Z1376,Z1376⟩,⟨(R Z2504 u104 104),(R (R Z6510 u30 30) u94 94),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3595,(R Z7272 u104 104),Z3595,Z3595⟩⟩,⟨⟨Z704,Z4851,Z704,Z704⟩,⟨(R u100 Z1751 100),Z5604,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2932 49),Z6754,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3830,(R (R Z7578 u30 30) u94 94),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4146,(R Z7741 u104 104),(R u65 Z128 65)⟩,⟨(R (R Z965 u84 84) u115 115),(R (R Z5023 u38 38) u76 76),(R (R Z965 u84 84) u115 115),(R (R Z965 u84 84) u115 115)⟩,⟨(R Z2133 u106 106),Z5992,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3227 u94 94),Z7029,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z335 79),Z4424,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1274,Z5179,Z1274,Z1274⟩,⟨Z2347,(R (R Z6192 u30 30) u94 94),Z2347,Z2347⟩,⟨Z3433,Z7168,Z3433,Z3433⟩⟩,⟨⟨(R u79 Z551 79),(R Z4736 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1405,(R Z5473 u38 38),Z1405,Z1405⟩,⟨(R u49 Z2550 49),Z6551,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3644,(R Z7336 u104 104),Z3644,Z3644⟩⟩,⟨⟨(R u15 Z731 15),Z4897,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 Z1859 100),Z5655,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2987 u60 60),(R Z6822 u104 104),(R Z2987 u60 60),(R Z2987 u60 60)⟩,⟨Z3885,(R (R Z7638 u30 30) u94 94),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4002,(R Z7669 u104 104),(R u65 Z22 65)⟩,⟨Z758,(R (R Z4929 u76 76) u84 84),Z758,Z758⟩,⟨Z1919,Z5743,Z1919,Z1919⟩,⟨(R u124 (R u116 Z3105 116) 124),(R Z6863 u104 104),(R u124 (R u116 Z3105 116) 124),(R u124 (R u116 Z3105 116) 124)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4210 u84 84),Z7796,(R u1 Z200 1)⟩,⟨(R u86 Z1059 86),(R Z5060 u84 84),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u42 Z2154 42),(R (R Z6058 u30 30) u94 94),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u127 Z3257 127),(R (R Z7096 u30 30) u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4517 u38 38),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R Z1314 u30 30),(R Z5236 u84 84),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2390,(R (R Z6408 u30 30) u94 94),Z2390,Z2390⟩,⟨Z3495,(R (R Z7227 u30 30) u94 94),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z621 15),(R Z4772 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1497 u94 94),Z5537,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2775 u22 22),Z6654,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3733,(R Z7378 u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4062 u76 76),(R (R Z7691 u30 30) u94 94),(R u1 Z39 1)⟩,⟨(R u79 Z794 79),(R (R Z4970 u38 38) u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1975,(R (R Z5811 u38 38) u120 120),Z1975,Z1975⟩,⟨(R u63 Z3140 63),(R Z6910 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4314,Z7835,(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1153 u24 24),Z5107,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2240,Z6120,Z2240,Z2240⟩,⟨(R u127 (R u124 Z3296 124) 127),(R (R (R Z7121 u30 30) u94 94) u104 104),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4592 u38 38),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1341,(R (R Z5265 u84 84) u120 120),Z1341,Z1341⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6472,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3542,(R (R Z7246 u30 30) u94 94),Z3542,Z3542⟩⟩,⟨⟨Z669,Z4820,Z669,Z669⟩,⟨(R u88 Z1650 88),Z5577,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u127 Z2852 127),Z6736,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3773,(R (R Z7438 u30 30) u94 94),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4112 u76 76) u120 120),(R (R (R Z7714 u30 30) u94 94) u104 104),Z87⟩,⟨(R Z889 u22 22),(R (R Z4993 u38 38) u76 76),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z2040,Z5883,Z2040,Z2040⟩,⟨(R Z3200 u30 30),(R (R Z6987 u30 30) u94 94),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z295,Z4374,Z295,Z295⟩,⟨Z1241,(R Z5145 u120 120),Z1241,Z1241⟩,⟨Z2319,Z6150,Z2319,Z2319⟩,⟨Z3372,(R Z7152 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4694,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1388,(R (R Z5304 u84 84) u120 120),Z1388,Z1388⟩,⟨(R u49 Z2514 49),(R (R Z6518 u30 30) u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3615,Z7278,Z3615,Z3615⟩⟩,⟨⟨Z712,(R Z4856 u120 120),Z712,Z712⟩,⟨(R Z1788 u36 36),(R Z5619 u38 38),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2947 113),Z6760,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3854,(R (R Z7586 u30 30) u94 94),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z141,Z4168,(R Z7750 u104 104),Z141⟩,⟨Z973,(R (R Z5028 u38 38) u76 76),Z973,Z973⟩,⟨(R u42 Z2138 42),(R Z6002 u104 104),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u63 Z3233 63),Z7041,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4448,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1283,Z5189,Z1283,Z1283⟩,⟨Z2352,(R Z6206 u104 104),Z2352,Z2352⟩,⟨Z3439,(R (R Z7177 u30 30) u94 94),Z3439,Z3439⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4742 u38 38) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1421,Z5495,Z1421,Z1421⟩,⟨Z2700,Z6566,Z2700,Z2700⟩,⟨Z3651,(R (R Z7343 u30 30) u94 94),Z3651,Z3651⟩⟩,⟨⟨(R u15 Z741 15),(R Z4906 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1871,Z5694,Z1871,Z1871⟩,⟨(R u124 Z3004 124),Z6828,(R u124 Z3004 124),(R u124 Z3004 124)⟩,⟨(R Z3907 u84 84),Z7643,(R Z3907 u84 84),(R Z3907 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4018,Z7674,(R u65 Z26 65)⟩,⟨(R u15 Z762 15),(R (R (R Z4934 u76 76) u84 84) u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1955,Z5749,Z1955,Z1955⟩,⟨(R u124 (R u116 Z3112 116) 124),(R Z6868 u104 104),(R u124 (R u116 Z3112 116) 124),(R u124 (R u116 Z3112 116) 124)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4220 u38 38) u84 84),Z7803,(R u65 Z221 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z5067 u84 84),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2189,Z6078,Z2189,Z2189⟩,⟨(R u127 Z3261 127),Z7102,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4522,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1323,(R (R Z5244 u84 84) u120 120),Z1323,Z1323⟩,⟨(R Z2397 u106 106),Z6448,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3505,(R Z7231 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z632 15),(R Z4779 u84 84),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5551 u38 38),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u86 Z2788 86),Z6659,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3739,Z7388,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4078 u76 76),(R (R Z7696 u30 30) u94 94),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4975 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2001,Z5828,Z2001,Z2001⟩,⟨(R u127 Z3154 127),(R (R Z6921 u30 30) u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u86 Z276 86),Z4324,Z7848,(R u86 Z276 86)⟩,⟨(R u88 Z1159 88),(R Z5112 u120 120),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u42 Z2246 42),(R (R Z6128 u30 30) u94 94),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3318,(R (R Z7126 u30 30) u94 94),Z3318,Z3318⟩⟩,⟨⟨Z459,(R (R Z4612 u38 38) u120 120),Z459,Z459⟩,⟨Z1357,(R (R Z5280 u38 38) u84 84),Z1357,Z1357⟩,⟨Z2475,Z6488,Z2475,Z2475⟩,⟨Z3561,Z7252,Z3561,Z3561⟩⟩,⟨⟨Z689,Z4825,Z689,Z689⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5583,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2882 u24 24) u52 52),Z6742,(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩,⟨Z3813,(R Z7446 u104 104),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4130,(R (R Z7721 u30 30) u94 94),(R u1 Z92 1)⟩,⟨Z922,(R (R Z5003 u38 38) u76 76),Z922,Z922⟩,⟨(R u42 Z2084 42),Z5960,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z3209,Z6997,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z308 15),Z4404,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1261,(R Z5160 u38 38),Z1261,Z1261⟩,⟨Z2330,Z6164,Z2330,Z2330⟩,⟨Z3380,(R Z7157 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4706,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1393,(R (R Z5311 u84 84) u120 120),Z1393,Z1393⟩,⟨(R u113 Z2536 113),(R (R Z6531 u30 30) u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3619,Z7286,Z3619,Z3619⟩⟩,⟨⟨(R Z720 u94 94),(R Z4871 u38 38),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u100 Z1800 100),Z5631,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2956 113),(R Z6772 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3873,Z7618,Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z155,Z4176,Z7755,Z155⟩,⟨(R (R Z995 u24 24) u52 52),(R (R Z5033 u76 76) u120 120),(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨(R u42 Z2142 42),Z6011,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u63 Z3238 63),Z7047,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z357,(R Z4458 u120 120),Z357,Z357⟩,⟨Z1288,(R Z5214 u84 84),Z1288,Z1288⟩,⟨(R u42 Z2360 42),Z6228,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3455,Z7183,Z3455,Z3455⟩⟩,⟨⟨Z579,(R Z4747 u76 76),Z579,Z579⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5512 u38 38),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u113 Z2727 113),Z6584,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3668,(R (R Z7348 u30 30) u94 94),Z3668,Z3668⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4912 u38 38) u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1896 u38 38),(R Z5721 u38 38),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z3035 63),(R (R (R Z6832 u30 30) u94 94) u104 104),(R u63 Z3035 63),(R u63 Z3035 63)⟩,⟨Z3959,Z7647,Z3959,Z3959⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33615 ok33615)
