import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s36139 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309867) (lf 76972793987084) (lf 57349)) (node (lf 1269911) (lf 117658683621440) (lf 990899676335702084) (lf 1269911)) (node (lf 1564847) (lf 927843783054671916) (lf 1564847) (lf 1564847)) (node (lf 1585337443753263136) (lf 860290894061338662) (lf 1585337443753263136) (lf 1585337443753263136))) (node (node (lf 110511187435657) (lf 3424599) (lf 7748542328248197529636) (lf 110511187435657)) (node (lf 1333122666856742920) (lf 1116971880478507024) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 57730333810761) (lf 7896125296833490157620) (lf 57730333810761) (lf 57730333810761)) (node (lf 1925323) (lf 122608163618876) (lf 1925323) (lf 1925323))) (node (node (lf 44531361882121) (lf 927848735286345744) (lf 828755795830571050) (lf 44531361882121)) (node (lf 33538930286629) (lf 7527082313574408159256) (lf 33538930286629) (lf 33538930286629)) (node (lf 131405532717255) (lf 8855355999663247949896) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712114357) (lf 630578719991365640) (lf 16712114357) (lf 16712114357))) (node (node (lf 10330573015638421454856) (lf 109962102112300) (lf 882806689014251576) (lf 10330573015638421454856)) (node (lf 136901614297241) (lf 7527082315773431414812) (lf 136901614297241) (lf 136901614297241)) (node (lf 1108007568553853078) (lf 105012487913480) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056383) (lf 738667310608580620) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1597579) (lf 3506487) (lf 7305676355290286866468) (lf 1597579)) (node (lf 4362346521) (lf 1080973874818842696) (lf 9002956974950468698186) (lf 4362346521)) (node (lf 11953940561512800755778) (lf 1080973869248479276) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1925351) (lf 1098983323579875366) (lf 1925351) (lf 1925351))) (node (node (lf 11476787339) (lf 3260771) (lf 6789167522324991524902) (lf 11476787339)) (node (lf 33538124898341) (lf 7600959357463881646096) (lf 33538124898341) (lf 33538124898341)) (node (lf 99740291233316286277107722) (lf 7527172402059630149686) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584211023) (lf 107764958167108) (lf 7584211023) (lf 7584211023))) (node (node (lf 5570453523) (lf 89620398735384) (lf 990885382684540970) (lf 5570453523)) (node (lf 134702859493557) (lf 927825091357048856) (lf 134702859493557) (lf 134702859493557)) (node (lf 7583965261) (lf 1117002667073142856) (lf 7583965261) (lf 7583965261)) (node (lf 9150697582724241866934) (lf 6936723444023752441864) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 6107389979) (lf 107214061174830) (lf 1098979471933505592) (lf 6107389979)) (node (lf 103916399648923) (lf 1116978477548437532) (lf 103916399648923) (lf 103916399648923)) (node (lf 67626206978123) (lf 1004403881369075724) (lf 67626206978123) (lf 67626206978123)) (node (lf 8657969217) (lf 7305676342096147333132) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 11074117765) (lf 3227973) (lf 6936804524210208047140) (lf 11074117765)) (node (lf 1466531) (lf 113262784905294) (lf 1466531) (lf 1466531)) (node (lf 98531217785703672605851654) (lf 1080983764853276716) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564517) (lf 122606955855914) (lf 7852564517) (lf 7852564517))) (node (node (lf 81000834017453136398098442) (lf 3342709) (lf 7305739406784581795878) (lf 81000834017453136398098442)) (node (lf 16040452263) (lf 927820696397660176) (lf 16040452263) (lf 16040452263)) (node (lf 1679437) (lf 102262903406650) (lf 1679437) (lf 1679437)) (node (lf 1657386792662138960) (lf 1004423676739420234) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1482899) (lf 783715955829489692) (lf 846774592386596914) (lf 1482899)) (node (lf 135802102669479) (lf 8855355973274968883224) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430134419) (lf 8855401038958056620110) (lf 14430134419) (lf 14430134419)) (node (lf 140754200477880) (lf 8117396129536604045320) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10478020867438799962124) (lf 1116999922052169780) (lf 891816087292264508) (lf 10478020867438799962124)) (node (lf 35738222026797) (lf 8855364982673246896156) (lf 35738222026797) (lf 35738222026797)) (node (lf 9224371956933029675162) (lf 1004396186398179364) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244301) (lf 828739304229896204) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355901063) (lf 3359055) (lf 846766896878944292) (lf 13355901063)) (node (lf 127005338427527) (lf 7600743184681767469072) (lf 127005338427527) (lf 127005338427527)) (node (lf 44535120453701) (lf 837768491032854580) (lf 44535120453701) (lf 44535120453701)) (node (lf 15503777959) (lf 1004410481391730744) (lf 15503777959) (lf 15503777959))) (node (node (lf 1171471) (lf 3506559) (lf 882796792335859750) (lf 1171471)) (node (lf 100617462112403) (lf 819738698689380376) (lf 100617462112403) (lf 100617462112403)) (node (lf 14832738501) (lf 981896874993221696) (lf 14832738501) (lf 14832738501)) (node (lf 16577880243) (lf 120959097602136) (lf 16577880243) (lf 16577880243))) (node (node (lf 5838659591) (lf 981874339434151964) (lf 1098976173398622258) (lf 5838659591)) (node (lf 66524816023607) (lf 810733698323677212) (lf 66524816023607) (lf 66524816023607)) (node (lf 1761367) (lf 1004392885984198664) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672658288700) (lf 891787499989942280) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14832345229) (lf 107214598537270) (lf 1098981670956761148) (lf 14832345229)) (node (lf 68723570810925) (lf 900818886352863276) (lf 68723570810925) (lf 68723570810925)) (node (lf 121510733389981) (lf 945860936114782244) (lf 121510733389981) (lf 121510733389981)) (node (lf 3391773) (lf 882782499758440460) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359023) (lf 6789149506826970382372) (lf 77978150488493595035746308)) (node (lf 1237135) (lf 131952334995520) (lf 107759119564868) (lf 1237135)) (node (lf 11806492703664705601568) (lf 109955995140140) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 942181) (lf 1004411579695415334) (lf 942181) (lf 942181))) (node (node (lf 900803497552822404) (lf 3391835) (lf 990882084149657636) (lf 900803497552822404)) (node (lf 25841543503883) (lf 7379508356586416799760) (lf 25841543503883) (lf 25841543503883)) (node (lf 110514274869385) (lf 8855364995867386429492) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846250187) (lf 990896933999181884) (lf 16846250187) (lf 16846250187))) (node (node (lf 10035389081661512712200) (lf 1080971122617221136) (lf 7453331375972059414570) (lf 10035389081661512712200)) (node (lf 11363716799950966136882) (lf 810731504132325400) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1071978770998050958) (lf 8043708267617806041160) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8121147479) (lf 6789140484234552836104) (lf 8121147479) (lf 8121147479))) (node (node (lf 10330573028833030774792) (lf 113262784528428) (lf 909828285167910968) (lf 10330573028833030774792)) (node (lf 1116994424628740248) (lf 7527091322972686172188) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 5973401625) (lf 122604674023432) (lf 5973401625) (lf 5973401625)) (node (lf 1958111) (lf 6567788564747913576460) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1089541) (lf 3473723) (lf 8117333094534983532580) (lf 1089541)) (node (lf 532513) (lf 109964250021960) (lf 120953259130960) (lf 532513)) (node (lf 11953940561512599404548) (lf 963882476215304236) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990891) (lf 1004403883382341674) (lf 1990891) (lf 1990891))) (node (node (lf 13624500363) (lf 3211625) (lf 7453250308979743342630) (lf 13624500363)) (node (lf 1351104630041640972) (lf 9150485859658302554128) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 113813212455051) (lf 8855337975369133785142) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175194347) (lf 1004413780866187334) (lf 16175194347) (lf 16175194347))) (node (node (lf 1466515) (lf 918823944382414872) (lf 990885383489945642) (lf 1466515)) (node (lf 16443220149) (lf 1116976278525181976) (lf 16443220149) (lf 16443220149)) (node (lf 62127843385361) (lf 9150512914241415659596) (lf 62127843385361) (lf 62127843385361)) (node (lf 66528306077785) (lf 747672311913824264) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12550643867) (lf 981880387217866798) (lf 7305793462074738245692) (lf 12550643867)) (node (lf 138001394393243) (lf 7896107269240841109532) (lf 138001394393243) (lf 138001394393243)) (node (lf 67626072694811) (lf 1004411577950584844) (lf 67626072694811) (lf 67626072694811)) (node (lf 3162371) (lf 8117333081340843999244) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221798021) (lf 3162439) (lf 828752496758816804) (lf 13221798021)) (node (lf 6778363941) (lf 1117010368419266646) (lf 6778363941) (lf 6778363941)) (node (lf 113812943986823) (lf 136347764326444) (lf 113812943986823) (lf 113812943986823)) (node (lf 1876133) (lf 1004410480989077554) (lf 1876133) (lf 1876133))) (node (node (lf 112709673787531) (lf 3449251) (lf 828753596807315494) (lf 112709673787531)) (node (lf 1425552) (lf 9150566924451595370512) (lf 1425552) (lf 1425552)) (node (lf 51132458688581) (lf 918836586887086138) (lf 51132458688581) (lf 51132458688581)) (node (lf 1974511) (lf 122609640030288) (lf 1974511) (lf 1974511))) (node (node (lf 12147957893) (lf 837759151358033948) (lf 7305793456577180106802) (lf 12147957893)) (node (lf 135801968320663) (lf 8855364980474223640600) (lf 135801968320663) (lf 135801968320663)) (node (lf 8929206034056095482002) (lf 1080977168588996686) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389615675) (lf 7453331357280361742344) (lf 8389615675) (lf 8389615675))) (node (node (lf 10478164998020239958028) (lf 100066497396790) (lf 909830484728037436) (lf 10478164998020239958028)) (node (lf 33539064504349) (lf 9150566931048665137180) (lf 33539064504349) (lf 33539064504349)) (node (lf 6241869901) (lf 1004403882979688484) (lf 6241869901) (lf 6241869901)) (node (lf 3490065) (lf 846753701128798220) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1677795335) (lf 3490127) (lf 882795692287361060) (lf 1677795335)) (node (lf 1035927981061849222) (lf 702640709660016656) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933703852103) (lf 918833285130879028) (lf 48933703852103) (lf 48933703852103)) (node (lf 8121032805) (lf 105015709204536) (lf 8121032805) (lf 8121032805))) (node (node (lf 5301985295) (lf 878287698908119056) (lf 91266445082662) (lf 5301985295)) (node (lf 6863008549520194945170) (lf 918817891967926296) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 990904631520952460) (lf 1080977167783411776) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007157) (lf 134153237332056) (lf 2007157) (lf 2007157))) (node (node (lf 12282175639) (lf 1116999920441557020) (lf 7305757431078695960632) (lf 12282175639)) (node (lf 4362543157) (lf 900805692213264412) (lf 4362543157) (lf 4362543157)) (node (lf 65426915254343) (lf 1004396184519131144) (lf 65426915254343) (lf 65426915254343)) (node (lf 1056879) (lf 74773770731528) (lf 1056879) (lf 1056879))) (node (node (lf 270363) (lf 900827140340645946) (lf 7453376426261984362564) (lf 270363)) (node (lf 103916332548252) (lf 98964368425004) (lf 103916332548252) (lf 103916332548252)) (node (lf 1827031) (lf 990896932388569124) (lf 1827031) (lf 1827031)) (node (lf 3408159) (lf 9002902897670079692812) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335429) (lf 3162419) (lf 747687703466000420) (lf 1335429)) (node (lf 1826959) (lf 13087244352) (lf 108857557385286) (lf 1826959)) (node (lf 581699) (lf 119852807749676) (lf 581699) (lf 581699)) (node (lf 876579) (lf 122606687223846) (lf 876579) (lf 876579))) (node (node (lf 1812045835) (lf 3375457) (lf 9002956954059747770404) (lf 1812045835)) (node (lf 90068884532267569981440010) (lf 7379517363785671557136) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 110514207752328) (lf 9150566944242804670516) (lf 110514207752328) (lf 110514207752328)) (node (lf 16175112397) (lf 1099000917242314812) (lf 16175112397) (lf 16175112397))) (node (node (lf 88520417976457) (lf 878287699444989976) (lf 846770195413827626) (lf 88520417976457)) (node (lf 12416622771) (lf 8855256894083166552088) (lf 12416622771) (lf 12416622771)) (node (lf 62127843434573) (lf 8043744296414825070664) (lf 62127843434573) (lf 62127843434573)) (node (lf 16712130791) (lf 7453223270889304653832) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805780617) (lf 119859854393388) (lf 101160975990840) (lf 10805780617)) (node (lf 1531963) (lf 8855274910680699322396) (lf 1531963) (lf 1531963)) (node (lf 8120901705) (lf 1099000913752653832) (lf 8120901705) (lf 8120901705)) (node (lf 8658067577) (lf 7305658327697637818380) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 2483134469) (lf 3408193) (lf 7231925407792333471780) (lf 2483134469)) (node (lf 88521156264080) (lf 1080976071694614604) (lf 88521156264080) (lf 88521156264080)) (node (lf 15369576645) (lf 112158508154924) (lf 15369576645) (lf 15369576645)) (node (lf 1990819) (lf 1004411579963850794) (lf 1990819) (lf 1990819))) (node (node (lf 24740957921293) (lf 3441009) (lf 765703203097755686) (lf 24740957921293)) (node (lf 25841409253391) (lf 8043699229632225706000) (lf 25841409253391) (lf 25841409253391)) (node (lf 120410416439435) (lf 9150503894947532996662) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943823) (lf 122608834773062) (lf 16040943823) (lf 16040943823))) (node (node (lf 12013756563) (lf 963877532842246168) (lf 828760193340211250) (lf 12013756563)) (node (lf 31339772796967) (lf 7896107267041817853976) (lf 31339772796967) (lf 31339772796967)) (node (lf 63228026216531) (lf 9150548943038434689100) (lf 63228026216531) (lf 63228026216531)) (node (lf 113643749955258445950812216) (lf 765686708812726280) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12550627467) (lf 107214061666350) (lf 8117450201319434911804) (lf 12550627467)) (node (lf 138001260044443) (lf 900805695703154716) (lf 138001260044443) (lf 138001260044443)) (node (lf 121510733439179) (lf 122604942458892) (lf 121510733439179) (lf 121510733439179)) (node (lf 3252619) (lf 7748434228663000907788) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4765048839) (lf 3293511) (lf 828752498369429540) (lf 4765048839)) (node (lf 125355399856260) (lf 119859854671962) (lf 125355399856260) (lf 125355399856260)) (node (lf 118211393151111) (lf 9150395804158429397038) (lf 118211393151111) (lf 118211393151111)) (node (lf 1892455) (lf 105015306551346) (lf 1892455) (lf 1892455))) (node (node (lf 112710479126669) (lf 3219847) (lf 7231970444888118886438) (lf 112710479126669)) (node (lf 1466419) (lf 7379400274593406222360) (lf 1466419) (lf 1466419)) (node (lf 44535388872717) (lf 918844280247222336) (lf 44535388872717) (lf 44535388872717)) (node (lf 7852679251) (lf 12818645072) (lf 7852679251) (lf 7852679251))) (node (node (lf 1286277) (lf 900827138327379996) (lf 7453376416366379712562) (lf 1286277)) (node (lf 9076653869361651826838) (lf 9150548914451132366872) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16443400389) (lf 1117012562677792858) (lf 16443400389) (lf 16443400389)) (node (lf 16846250203) (lf 846751503716155400) (lf 16846250203) (lf 16846250203))) (node (node (lf 103914386186381) (lf 963870386754863158) (lf 103359999246396) (lf 103914386186381)) (node (lf 68723570860061) (lf 95661806960684) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718605853) (lf 882810541331480612) (lf 68725718605853) (lf 68725718605853)) (node (lf 3408153) (lf 846753702739410956) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4899086345) (lf 3244369) (lf 882795693897973796) (lf 4899086345)) (node (lf 7046750245) (lf 7600761199080276983824) (lf 7046750245) (lf 7046750245)) (node (lf 48933166964745) (lf 7527172400960118521908) (lf 48933166964745) (lf 48933166964745)) (node (lf 8121032777) (lf 122607895380024) (lf 8121032777) (lf 8121032777))) (node (node (lf 13892722831) (lf 878301992559493136) (lf 990883184466690086) (lf 13892722831)) (node (lf 8929061901273685835922) (lf 1080947480969183256) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 44535523139599) (lf 117656066375744) (lf 44535523139599) (lf 44535523139599)) (node (lf 13724936103172250681444) (lf 134153237332072) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12282159239) (lf 98966985670700) (lf 8117414170323392626744) (lf 12282159239)) (node (lf 8120639541) (lf 981870486713892892) (lf 8120639541) (lf 8120639541)) (node (lf 12618104419557713788950) (lf 860290892048072712) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2105595) (lf 6567779557548658819084) (lf 2105595) (lf 2105595))) (node (node (lf 221199) (lf 1116994973108994106) (lf 891820485338775620) (lf 221199)) (node (lf 103916332548252) (lf 918834384642424876) (lf 103916332548252) (lf 103916332548252)) (node (lf 6241853473) (lf 1098983323445657636) (lf 6241853473) (lf 6241853473)) (node (lf 3227941) (lf 909804097522712588) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335431) (lf 3391797) (lf 9002758795676143108132) (lf 1335431)) (node (lf 2214830097) (lf 927851487487967304) (lf 1098987168514900038) (lf 2214830097)) (node (lf 1630403) (lf 918844280247222316) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 990896932522786854) (lf 1925349) (lf 1925349))) (node (node (lf 9597722763) (lf 3490145) (lf 990882084955062308) (lf 9597722763)) (node (lf 1053944579064422562) (lf 927820693310537744) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 50033081294923) (lf 900819985864589366) (lf 50033081294923) (lf 50033081294923)) (node (lf 16108044492) (lf 945863679390810175) (lf 16108044492) (lf 16108044492))) (node (node (lf 720655664502898824) (lf 878300893584719896) (lf 882798991359115306) (lf 720655664502898824)) (node (lf 134702322573477) (lf 7527109335172172431384) (lf 134702322573477) (lf 134702322573477)) (node (lf 7583965263) (lf 9150566955237920948296) (lf 7583965263) (lf 7583965263)) (node (lf 16577880247) (lf 738665112659066888) (lf 16577880247) (lf 16577880247))) (node (node (lf 828750302635278472) (lf 13087244332) (lf 945857082723811384) (lf 828750302635278472)) (node (lf 67623924949035) (lf 918820090991345692) (lf 67623924949035) (lf 67623924949035)) (node (lf 1794139) (lf 1004393985764278284) (lf 1794139) (lf 1794139)) (node (lf 8658034801) (lf 747674509863337996) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1122437) (lf 3522881) (lf 7748434241857140441124) (lf 1122437)) (node (lf 417827) (lf 981897981551394894) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 113258019799084) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 105014769680426) (lf 7852597349) (lf 7852597349))) (node (node (lf 42334217805837) (lf 3539313) (lf 7748434242956652068902) (lf 42334217805837)) (node (lf 11745452199) (lf 7896134284241535614992) (lf 11745452199) (lf 11745452199)) (node (lf 8043708269824413548682) (lf 918836583665762362) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040714415) (lf 1099000917913403462) (lf 16040714415) (lf 16040714415))) (node (node (lf 12147957907) (lf 1116999920173121560) (lf 9002839868166017318962) (lf 12147957907)) (node (lf 101717107957927) (lf 900803496679899160) (lf 101717107957927) (lf 101717107957927)) (node (lf 12470512451469747699730) (lf 981896877275037772) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 140754200477940) (lf 6936804508817045258248) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1286173) (lf 963877534721294388) (lf 891816085681651772) (lf 1286173)) (node (lf 9224227824150619963546) (lf 8855355975473992138780) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138003407855819) (lf 1099000914021089292) (lf 138003407855819) (lf 138003407855819)) (node (lf 3482023) (lf 7453313345080875483148) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355786375) (lf 3260747) (lf 7453331372673524531236) (lf 13355786375)) (node (lf 3691372583) (lf 684626311150501904) (lf 3691372583) (lf 3691372583)) (node (lf 8486430125394151096454) (lf 6863008549512073887796) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911047) (lf 122607492726834) (lf 16040911047) (lf 16040911047))) (node (node (lf 918813498284261508) (lf 3506557) (lf 846767996390572070) (lf 918813498284261508)) (node (lf 92487031301390908245950482) (lf 9150287705672744402968) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 13758980293) (lf 1080973869248479296) (lf 13758980293) (lf 13758980293)) (node (lf 16846332147) (lf 1004423677276291154) (lf 16846332147) (lf 16846332147))) (node (node (lf 1237015) (lf 918841536836894748) (lf 97862441107506) (lf 1237015)) (node (lf 3825655861) (lf 9150666008041444212760) (lf 3825655861) (lf 3825655861)) (node (lf 1810629) (lf 14966128703) (lf 1810629) (lf 1810629)) (node (lf 68727732084797) (lf 882780299661443080) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12684894365) (lf 1080971125167358006) (lf 945859281747066940) (lf 12684894365)) (node (lf 35738221912093) (lf 95665833492524) (lf 35738221912093) (lf 35738221912093)) (node (lf 68725718491165) (lf 909832139095752740) (lf 68725718491165) (lf 68725718491165)) (node (lf 3522841) (lf 882782498147827724) (lf 3522841) (lf 3522841)))) (node (node (node (lf 110510650499207) (lf 3277139) (lf 891802892078989348) (lf 110510650499207)) (node (lf 3825508361) (lf 918813493921415184) (lf 3825508361) (lf 3825508361)) (node (lf 44535120437257) (lf 8855337974269622157364) (lf 44535120437257) (lf 44535120437257)) (node (lf 8255266891) (lf 1004410481660166204) (lf 8255266891) (lf 8255266891))) (node (node (lf 13892706439) (lf 900809545336029200) (lf 6936804527508742930474) (lf 13892706439)) (node (lf 64325255864371) (lf 9150368770466037219352) (lf 64325255864371) (lf 64325255864371)) (node (lf 61028197556239) (lf 136347764326464) (lf 61028197556239) (lf 61028197556239)) (node (lf 16712114419) (lf 6272523563778688778248) (lf 16712114419) (lf 16712114419))) (node (node (lf 1253401) (lf 4295327779) (lf 7453367412465659838520) (lf 1253401)) (node (lf 66524816023577) (lf 7527055294175667142684) (lf 66524816023577) (lf 66524816023577)) (node (lf 135804116066455) (lf 891817738707189768) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105535) (lf 7305649320498383061004) (lf 2105535) (lf 2105535))) (node (node (lf 1319063) (lf 109964249595968) (lf 909834882774548548) (lf 1319063)) (node (lf 516151) (lf 100063880069164) (lf 516151) (lf 516151)) (node (lf 5973352481) (lf 860285396503117862) (lf 5973352481) (lf 5973352481)) (node (lf 3162407) (lf 945832893468000268) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 90117) (lf 3326251) (lf 990868890815528972) (lf 90117)) (node (lf 1269903) (lf 117660831105088) (lf 107759119499332) (lf 1269903)) (node (lf 11806208975238779568160) (lf 1080966172666970156) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1585337443484827680) (lf 1004406082137194534) (lf 1585337443484827680) (lf 1585337443484827680))) (node (node (lf 684626317392527492) (lf 3490135) (lf 909817290588504100) (lf 684626317392527492)) (node (lf 1333122668064718856) (lf 79173159059472) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 48933703852041) (lf 8043699249423435006004) (lf 48933703852041) (lf 48933703852041)) (node (lf 1925291) (lf 1004418178241675324) (lf 1925291) (lf 1925291))) (node (node (lf 10035172900632860393480) (lf 963877532305375248) (lf 828755796904312874) (lf 10035172900632860393480)) (node (lf 64325524332597) (lf 7896017195049270280216) (lf 64325524332597) (lf 64325524332597)) (node (lf 113813078204559) (lf 9150503904843137646664) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443547829) (lf 630578721601978376) (lf 16443547829) (lf 16443547829))) (node (node (lf 10330573028833030774806) (lf 109964249595948) (lf 891813886658396216) (lf 10330573028833030774806)) (node (lf 136901614280857) (lf 9150395794262824747036) (lf 136901614280857) (lf 136901614280857)) (node (lf 9076798001593970114710) (lf 122604673957896) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023663) (lf 8117306059743079727116) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1335443) (lf 3359035) (lf 7453250307880231714852) (lf 1335443)) (node (lf 270361) (lf 1117002669690388552) (lf 1098989367538155594) (lf 270361)) (node (lf 11953832472922519257092) (lf 1117002666804314156) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1990887) (lf 1099000915765919782) (lf 1990887) (lf 1990887))) (node (node (lf 13624270987) (lf 3309923) (lf 6936741474914936373286) (lf 13624270987)) (node (lf 24741897609229) (lf 7896107262643771342864) (lf 24741897609229) (lf 24741897609229)) (node (lf 99740291233317385788735498) (lf 7600959378354602573878) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584210991) (lf 122608700686404) (lf 7584210991) (lf 7584210991))) (node (node (lf 10109185075051814371347) (lf 107212584779800) (lf 93465468338218) (lf 10109185075051814371347)) (node (lf 12416622757) (lf 963853888912883736) (lf 12416622757) (lf 12416622757)) (node (lf 5436448785) (lf 7896134317226884448332) (lf 5436448785) (lf 5436448785)) (node (lf 2039929) (lf 747672310303211528) (lf 2039929) (lf 2039929))) (node (node (lf 85232590957988797898440714) (lf 900815593925050414) (lf 990893080071340088) (lf 85232590957988797898440714)) (node (lf 138001394393267) (lf 85770228989980) (lf 138001394393267) (lf 138001394393267)) (node (lf 51133398212635) (lf 860290892316508172) (lf 51133398212635) (lf 51133398212635)) (node (lf 1056833) (lf 765688907835981836) (lf 1056833) (lf 1056833)))) (node (node (node (lf 13221601413) (lf 3260741) (lf 7231952429390097743908) (lf 13221601413)) (node (lf 1351717) (lf 981902379597906006) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 119855089664044) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6778560549) (lf 1004403883919212594) (lf 6778560549) (lf 6778560549))) (node (node (lf 81000834017453136196747268) (lf 3252619) (lf 7453313359374526644262) (lf 81000834017453136196747268)) (node (lf 131403384971407) (lf 8043744265628499492880) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535388921925) (lf 7527172404258653405242) (lf 44535388921925) (lf 44535388921925)) (node (lf 1657395039200723024) (lf 111063493050442) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 10537345157) (lf 878300893853155356) (lf 8117414167024857743410) (lf 10537345157)) (node (lf 135802102669463) (lf 9150503878454858579992) (lf 135802102669463) (lf 135802102669463)) (node (lf 16309248211) (lf 9150548944137946316878) (lf 16309248211) (lf 16309248211)) (node (lf 140754200461496) (lf 828737105206640648) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 10478164998020239958042) (lf 98966986260532) (lf 9002902924058358759484) (lf 10478164998020239958042)) (node (lf 35738222026781) (lf 9150512887853136592924) (lf 35738222026781) (lf 35738222026781)) (node (lf 9224371956933029609626) (lf 860285396368900132) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326221) (lf 9002839847275296391180) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13356032135) (lf 3408207) (lf 9002857874867945439268) (lf 13356032135)) (node (lf 819750800901554310) (lf 7895891089861657165840) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933166964805) (lf 9150422829054728552500) (lf 48933166964805) (lf 48933166964805)) (node (lf 1108016365720617126) (lf 1004411580903374904) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1140973575) (lf 3539327) (lf 8117450189224807006246) (lf 1140973575)) (node (lf 133602945179827) (lf 837753097467297816) (lf 133602945179827) (lf 133602945179827)) (node (lf 121509793800333) (lf 1080976068271767616) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846315731) (lf 122610311200856) (lf 16846315731) (lf 16846315731))) (node (node (lf 5838921751) (lf 981891931620196380) (lf 9003001997752602951730) (lf 5838921751)) (node (lf 3825655833) (lf 819740897712635932) (lf 3825655833) (lf 3825655833)) (node (lf 48934106587207) (lf 860278797419986952) (lf 48934106587207) (lf 48934106587207)) (node (lf 14020102025499227422780) (lf 74772696924168) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 14832607389) (lf 102265520652346) (lf 990895279094595644) (lf 14832607389)) (node (lf 68723570810909) (lf 963869282075574316) (lf 68723570810909) (lf 68723570810909)) (node (lf 14832738461) (lf 1004418176631062564) (lf 14832738461) (lf 14832738461)) (node (lf 3490077) (lf 7748524300655548481548) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1106053) (lf 3408175) (lf 6936723459416915230756) (lf 1106053)) (node (lf 1564823) (lf 131954482479168) (lf 1098986069003272260) (lf 1564823)) (node (lf 11806492703664705568800) (lf 112155286831148) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 876647) (lf 909832139229970470) (lf 876647) (lf 876647))) (node (node (lf 900803498022609030) (lf 3490139) (lf 90166933454884) (lf 900803498022609030)) (node (lf 58827026571307) (lf 7527082309176361648144) (lf 58827026571307) (lf 58827026571307)) (node (lf 13490503876) (lf 9150512901047276126260) (lf 13490503876) (lf 13490503876)) (node (lf 16846250155) (lf 1004423675799896124) (lf 16846250155) (lf 16846250155))) (node (node (lf 79724190736521) (lf 1116999919636250640) (lf 846770193803214890) (lf 79724190736521)) (node (lf 11363716799950966136868) (lf 819738699360550936) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1071978770998018190) (lf 8855365006862502707272) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8121147447) (lf 6936714436824497684488) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268893321) (lf 117658683621420) (lf 909828285704781880) (lf 10268893321)) (node (lf 1116994424628740248) (lf 837755296893321244) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 66526426882121) (lf 1004423672310235144) (lf 66526426882121) (lf 66526426882121)) (node (lf 1958079) (lf 6789149493632830849036) (lf 1958079) (lf 1958079)))) (node (node (node (lf 872488965) (lf 3506491) (lf 765702103586127908) (lf 872488965)) (node (lf 10805813401) (lf 927853684363739212) (lf 134148204068944) (lf 10805813401)) (node (lf 13758963909) (lf 981896874993221676) (lf 13758963909) (lf 13758963909)) (node (lf 1925315) (lf 860290894329774122) (lf 1925315) (lf 1925315))) (node (node (lf 7453250302387237781643) (lf 3260777) (lf 765703201487142950) (lf 7453250302387237781643)) (node (lf 1351112876580225036) (lf 900799098633388048) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 129207314784459) (lf 9150485880549023481910) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194343) (lf 108864469598278) (lf 16175194343) (lf 16175194343))) (node (node (lf 1728659) (lf 918841536568459288) (lf 6936804531906789441586) (lf 1728659)) (node (lf 16443154597) (lf 83571205734424) (lf 16443154597) (lf 16443154597)) (node (lf 7583965201) (lf 927853681746493516) (lf 7583965201) (lf 7583965201)) (node (lf 66528306077753) (lf 6936741458422261956616) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14698127515) (lf 1080971124630487086) (lf 7453367414664683094076) (lf 14698127515)) (node (lf 102816351084699) (lf 8043681221830785957916) (lf 102816351084699) (lf 102816351084699)) (node (lf 12765696388745191374922) (lf 122604942393356) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3187075) (lf 765688909446594572) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 3211591) (lf 7748461263454904713252) (lf 1105927)) (node (lf 88255274414894044026257412) (lf 117660831416406) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 127008023060679) (lf 6715425586424339398702) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443547845) (lf 1004411580500721714) (lf 16443547845) (lf 16443547845))) (node (node (lf 112710479093899) (lf 3506553) (lf 8117396146029278461990) (lf 112710479093899)) (node (lf 1966254) (lf 981863891926204432) (lf 1966254) (lf 1966254)) (node (lf 42336231399437) (lf 9150548933142830039098) (lf 42336231399437) (lf 42336231399437)) (node (lf 2105585) (lf 12818514000) (lf 2105585) (lf 2105585))) (node (node (lf 1253509) (lf 878304192388087836) (lf 882803388868755506) (lf 1253509)) (node (lf 7010591510958326464662) (lf 9150512885654113337368) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832787653) (lf 9150566962934502342742) (lf 14832787653) (lf 14832787653)) (node (lf 8255135803) (lf 846751502105542664) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537361549) (lf 107214598045750) (lf 8117477222917199183932) (lf 10537361549)) (node (lf 68723570860085) (lf 981870488995971100) (lf 68723570860085) (lf 68723570860085)) (node (lf 8389369947) (lf 860290893927120932) (lf 8389369947) (lf 8389369947)) (node (lf 3522833) (lf 7748479264659274694668) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1140924421) (lf 3539279) (lf 7748515306650433257508) (lf 1140924421)) (node (lf 8486322024707295297670) (lf 702640711002193936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874311) (lf 963869282075672628) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642313) (lf 122607895248952) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9731956875) (lf 89619861700624) (lf 990883183661350950) (lf 9731956875)) (node (lf 8929061901273753084066) (lf 927825091356885016) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1695823) (lf 1117005965339246656) (lf 1695823) (lf 1695823)) (node (lf 68727597867123) (lf 134155384815704) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14429659287) (lf 89620667662364) (lf 7453331383668640809016) (lf 14429659287)) (node (lf 35737953542169) (lf 918820090991181852) (lf 35737953542169) (lf 35737953542169)) (node (lf 48934106488855) (lf 860285394489851912) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007679) (lf 990866691792273416) (lf 1007679) (lf 1007679))) (node (node (lf 270359) (lf 927843788759089210) (lf 891820483728162884) (lf 270359)) (node (lf 12685099188) (lf 837769590141796396) (lf 12685099188) (lf 12685099188)) (node (lf 1827023) (lf 1004423674189283364) (lf 1827023) (lf 1827023)) (node (lf 3440927) (lf 909804095912099852) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597573) (lf 3227955) (lf 747687704002871332) (lf 1597573)) (node (lf 8191210140627507527822) (lf 918844286085726280) (lf 108858631127110) (lf 8191210140627507527822)) (node (lf 614467) (lf 131948912050220) (lf 614467) (lf 614467)) (node (lf 942147) (lf 1004418176765280294) (lf 942147) (lf 942147))) (node (node (lf 2885787659) (lf 3408225) (lf 990882084149723172) (lf 2885787659)) (node (lf 102816082649227) (lf 9150404794865009737744) (lf 102816082649227) (lf 102816082649227)) (node (lf 13490503816) (lf 981883683135504436) (lf 13490503816) (lf 13490503816)) (node (lf 131957100675276) (lf 1004411581708681284) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 9731940489) (lf 89620398571544) (lf 9002857878166480322602) (lf 9731940489)) (node (lf 134702591025331) (lf 9150404799263056248856) (lf 134702591025331) (lf 134702591025331)) (node (lf 44535523155985) (lf 8855401035659521736776) (lf 44535523155985) (lf 44535523155985)) (node (lf 16712130775) (lf 738665111048454152) (lf 16712130775) (lf 16712130775))) (node (node (lf 12416458905) (lf 136350381572140) (lf 990893079265935416) (lf 12416458905)) (node (lf 33539064487979) (lf 9150422815860589019164) (lf 33539064487979) (lf 33539064487979)) (node (lf 5973286937) (lf 860277698176778252) (lf 5973286937) (lf 5973286937)) (node (lf 8658067569) (lf 7453232280287582666764) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4630618117) (lf 3440961) (lf 7305712384087305895972) (lf 4630618117)) (node (lf 303139) (lf 1117004870861127756) (lf 303139) (lf 303139)) (node (lf 13490495621) (lf 963883575726948396) (lf 13490495621) (lf 13490495621)) (node (lf 1597603) (lf 1004413778987139114) (lf 1597603) (lf 1597603))) (node (node (lf 42333143965709) (lf 3457393) (lf 9002776811174164250662) (lf 42333143965709)) (node (lf 61026049810471) (lf 8855355968876922372112) (lf 61026049810471) (lf 61026049810471)) (node (lf 129206509461643) (lf 8855364996966898057270) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040943791) (lf 1004423676470984774) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161240211) (lf 981891931351760920) (lf 7748461271151486107698) (lf 14161240211)) (node (lf 65424633258023) (lf 8043681219631762702360) (lf 65424633258023) (lf 65424633258023)) (node (lf 50033618214931) (lf 963882478765523020) (lf 50033618214931) (lf 50033618214931)) (node (lf 113643749955258445145505848) (lf 765686710423339016) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14698111115) (lf 107214463828020) (lf 882808888037507132) (lf 14698111115)) (node (lf 7010609527555859234970) (lf 7600977378459460927516) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138003542139091) (lf 1004423672578670604) (lf 138003542139091) (lf 138003542139091)) (node (lf 3285391) (lf 801717706465624076) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9597689991) (lf 3162443) (lf 9002839860469435924516) (lf 9597689991)) (node (lf 1026919682161262724) (lf 1117024662070427760) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 127007486173319) (lf 7527172397661583638574) (lf 127007486173319) (lf 127007486173319)) (node (lf 7047274567) (lf 122607492595762) (lf 7047274567) (lf 7047274567))) (node (node (lf 112710479093893) (lf 3375485) (lf 846767994779959334) (lf 112710479093893)) (node (lf 32439284441139) (lf 7526974227183351070744) (lf 32439284441139) (lf 32439284441139)) (node (lf 51132727140365) (lf 927851479636181056) (lf 51132727140365) (lf 51132727140365)) (node (lf 7852679219) (lf 14966128720) (lf 7852679219) (lf 7852679219))) (node (node (lf 1482909) (lf 918820090991108124) (lf 7748524321546269409330) (lf 1482909)) (node (lf 9076653868811560468630) (lf 963853891463200792) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728709) (lf 122606552866852) (lf 1728709) (lf 1728709)) (node (lf 16846250171) (lf 7305793433487435923464) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506572230797) (lf 963877534855512118) (lf 990895278289190972) (lf 121506572230797)) (node (lf 35738221977645) (lf 900815587817930796) (lf 35738221977645) (lf 35738221977645)) (node (lf 8389369933) (lf 1004410480049553444) (lf 8389369933) (lf 8389369933)) (node (lf 3424537) (lf 9002857861673805905932) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4899151881) (lf 3293521) (lf 7453376408669798318116) (lf 4899151881)) (node (lf 3825524745) (lf 9150287701274697891856) (lf 3825524745) (lf 3825524745)) (node (lf 57729259986953) (lf 7600959377255090946100) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751488355205487820872) (lf 1098983324787834936) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 11745222795) (lf 837759150552727568) (lf 1098969576328986662) (lf 11745222795)) (node (lf 1482805) (lf 1116976278525018136) (lf 1482805) (lf 1482805)) (node (lf 61028331806791) (lf 1117012562409111616) (lf 61028331806791) (lf 61028331806791)) (node (lf 13724918087124272316468) (lf 134155384815720) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 14429642887) (lf 107214463729708) (lf 846777891995222072) (lf 14429642887)) (node (lf 66524279119897) (lf 1080949679992438812) (lf 66524279119897) (lf 66524279119897)) (node (lf 12618104419557713690646) (lf 1004406080123928584) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2105591) (lf 6789140486433576091660) (lf 2105591) (lf 2105591))) (node (node (lf 188431) (lf 102265521143866) (lf 9002902928456405270596) (lf 188431)) (node (lf 12685050012) (lf 927841584031383596) (lf 12685050012) (lf 12685050012)) (node (lf 8657805393) (lf 1099000915631702052) (lf 8657805393) (lf 8657805393)) (node (lf 3260709) (lf 76971720179724) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1597575) (lf 3424565) (lf 6789167521225479897124) (lf 1597575)) (node (lf 4362346525) (lf 963880282359513160) (lf 1098987168515031110) (lf 4362346525)) (node (lf 1663171) (lf 927851479636181036) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 1004423674323501094) (lf 1990885) (lf 1990885))) (node (node (lf 10403029131) (lf 3514795) (lf 9003001990056021557284) (lf 10403029131)) (node (lf 1053937981793255562) (lf 963849490866372624) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 58829979639883) (lf 918834384642506806) (lf 58829979639883) (lf 58829979639883)) (node (lf 15705342156) (lf 1004418178778546244) (lf 15705342156) (lf 15705342156))) (node (node (lf 1204243) (lf 819744752580083736) (lf 882798992432857130) (lf 1204243)) (node (lf 16443154611) (lf 9150422813661565763608) (lf 16443154611) (lf 16443154611)) (node (lf 5436465169) (lf 981894678251782216) (lf 5436465169) (lf 5436465169)) (node (lf 16577781975) (lf 9002749773083725561864) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269787) (lf 878300895061114926) (lf 945857083797553208) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 927827290380304412) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398278219) (lf 1004396184787566604) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056889) (lf 747674510937079820) (lf 1056889) (lf 1056889)))) (node (node (node (lf 11074084997) (lf 3547567) (lf 801730899531415588) (lf 11074084997)) (node (lf 1351843) (lf 1080977173353726030) (lf 1351843) (lf 1351843)) (node (lf 47834058006599) (lf 1080981565829988396) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047258181) (lf 122606955724842) (lf 7047258181) (lf 7047258181))) (node (node (lf 80999653353768227677749252) (lf 3178869) (lf 9002812839971183280166) (lf 80999653353768227677749252)) (node (lf 11745452175) (lf 8043708236831480463376) (lf 11745452175) (lf 11745452175)) (node (lf 8634004080183119200394) (lf 927843783054721082) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8855513644349823500462) (lf 122609103142986) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1253523) (lf 89620399226904) (lf 7453331380370105925682) (lf 1253523)) (node (lf 101717107957911) (lf 7600977376260437671960) (lf 101717107957911) (lf 101717107957911)) (node (lf 12470512453668770955282) (lf 1080976069077368908) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1153058410315284664) (lf 7231952413996934955016) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 33537051025421) (lf 981883685752750132) (lf 7748524327043827548220) (lf 33537051025421)) (node (lf 9224227823600260169882) (lf 9150503880653881835548) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138003407790235) (lf 860278799299035172) (lf 138003407790235) (lf 138003407790235)) (node (lf 3211529) (lf 828739302619283468) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208351879) (lf 3293515) (lf 846766895268331556) (lf 11208351879)) (node (lf 88859811120685952352403462) (lf 6641512492847125954576) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8486466154191170060422) (lf 819754092523339828) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911015) (lf 1099000916571226162) (lf 16040911015) (lf 16040911015))) (node (node (lf 918820095555379338) (lf 3539325) (lf 9002857875967457067046) (lf 918820095555379338)) (node (lf 92487031319405306755432466) (lf 702645113075236888) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 112713566560397) (lf 1117002666804314176) (lf 112713566560397) (lf 112713566560397)) (node (lf 16443662547) (lf 122609640210514) (lf 16443662547) (lf 16443662547))) (node (node (lf 3691192343) (lf 927831143905607708) (lf 97863514849330) (lf 3691192343)) (node (lf 66524279136309) (lf 1080947481775046680) (lf 66524279136309) (lf 66524279136309)) (node (lf 2007261) (lf 860264503768612872) (lf 2007261) (lf 2007261)) (node (lf 68727329235005) (lf 882780300735184904) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14832378013) (lf 1116992774085738550) (lf 945859282820808764) (lf 14832378013)) (node (lf 68723839311917) (lf 819754091852234796) (lf 68723839311917) (lf 68723839311917)) (node (lf 12839492372788972978204) (lf 1004413778584485924) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 3244315) (lf 7748515293456293724172) (lf 3244315) (lf 3244315)))) (node (node (node (lf 84122371432581) (lf 3293523) (lf 891802893152731172) (lf 84122371432581)) (node (lf 7046897701) (lf 927820693310373904) (lf 7046897701) (lf 7046897701)) (node (lf 57730333745221) (lf 9150485879449511854132) (lf 57730333745221) (lf 57730333745221)) (node (lf 7181262891) (lf 891816085010505788) (lf 7181262891) (lf 7181262891))) (node (node (lf 13892968591) (lf 900827137522073616) (lf 7231952432688632627242) (lf 13892968591)) (node (lf 33538661834789) (lf 6715425574329711493144) (lf 33538661834789) (lf 33538661834789)) (node (lf 12322785372643846045710) (lf 7600977402648716738632) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 136905641320629) (lf 6789032397843495747592) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 48929945346057) (lf 10939269164) (lf 882806687403638840) (lf 48929945346057)) (node (lf 8120639513) (lf 6862999529118679597084) (lf 8120639513) (lf 8120639513)) (node (lf 1108007568553951430) (lf 1004411577682149384) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056439) (lf 7453223273088327909388) (lf 2056439) (lf 2056439))) (node (node (lf 1319055) (lf 112163272884288) (lf 8117477227315245695044) (lf 1319055)) (node (lf 516143) (lf 102258876825644) (lf 516143) (lf 516143)) (node (lf 1585337443753328720) (lf 1004400584578973734) (lf 1585337443753328720) (lf 1585337443753328720)) (node (lf 3424553) (lf 945832894541742092) (lf 3424553) (lf 3424553)))))) (node (node (node (node (node (lf 155653) (lf 3391789) (lf 1098955282677825548) (lf 155653)) (node (lf 1564827) (lf 119857706909760) (lf 945863679793578052) (lf 1564827)) (node (lf 11806492703664705601592) (lf 1116994970222805036) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 843877) (lf 882810541465698342) (lf 843877) (lf 843877))) (node (node (lf 7379382255801213173892) (lf 3539287) (lf 909817291662245924) (lf 7379382255801213173892)) (node (lf 1400875) (lf 9150368766067990708240) (lf 1400875) (lf 1400875)) (node (lf 57729796874249) (lf 9150503893848021368884) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943819) (lf 105015977639996) (lf 16040943819) (lf 16040943819))) (node (node (lf 10035389081661512728588) (lf 981874338628845584) (lf 9002839863767970807850) (lf 10035389081661512728588)) (node (lf 64325255864357) (lf 8855247886883911794712) (lf 64325255864357) (lf 64325255864357)) (node (lf 1071978770998051014) (lf 918844283468480584) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1117027414004498612) (lf 6125057697579801018376) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10330573028832560988168) (lf 112161125400620) (lf 891813887195267128) (lf 10330573028832560988168)) (node (lf 101717040857240) (lf 810733703155580956) (lf 101717040857240) (lf 101717040857240)) (node (lf 5973401673) (lf 1004418174752014344) (lf 5973401673) (lf 5973401673)) (node (lf 2023647) (lf 738667311682322444) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1597587) (lf 3391803) (lf 765702101975515172) (lf 1597587)) (node (lf 4362346513) (lf 1117002671837872200) (lf 6980042832) (lf 4362346513)) (node (lf 97926681079912863791333380) (lf 109959484866604) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 1004400584847409194) (lf 1892547) (lf 1892547))) (node (node (lf 11476885643) (lf 3342691) (lf 7231889380094826070054) (lf 11476885643)) (node (lf 33538124898317) (lf 8043681215233716191248) (lf 33538124898317) (lf 33538124898317)) (node (lf 120410416455883) (lf 7896107283534492270646) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449960495) (lf 1098986074036666436) (lf 7449960495) (lf 7449960495))) (node (node (lf 1237139) (lf 900809545872900120) (lf 93465468403754) (lf 1237139)) (node (lf 16443187381) (lf 981868287690801176) (lf 16443187381) (lf 16443187381)) (node (lf 7583965257) (lf 8043708269816829296716) (lf 7583965257) (lf 7583965257)) (node (lf 70926621122665) (lf 747672310840082440) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10537361555) (lf 900827139535339566) (lf 9003002001051137835064) (lf 10537361555)) (node (lf 103916399583387) (lf 7527172387765978988572) (lf 103916399583387) (lf 103916399583387)) (node (lf 67626072694859) (lf 1004406080392364044) (lf 67626072694859) (lf 67626072694859)) (node (lf 17249018097) (lf 7748398199865981878284) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1351813) (lf 3293509) (lf 7305739405685070168100) (lf 1351813)) (node (lf 3557138469) (lf 1080981571400237142) (lf 3557138469) (lf 3557138469)) (node (lf 118211393167559) (lf 1117024657037197356) (lf 118211393167559) (lf 118211393167559)) (node (lf 2007269) (lf 1004406082942500914) (lf 2007269) (lf 2007269))) (node (node (lf 81000834017453136398098436) (lf 3375481) (lf 828753596270444582) (lf 81000834017453136398098436)) (node (lf 8781505959233624260750) (lf 9150548910053085855760) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132727140427) (lf 7600959380553625829434) (lf 51132727140427) (lf 51132727140427)) (node (lf 13577380161132323209296) (lf 122609103339594) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 12147990681) (lf 819744752848519196) (lf 846774593460338738) (lf 12147990681)) (node (lf 100617327796375) (lf 918817895189413912) (lf 100617327796375) (lf 100617327796375)) (node (lf 14698569875) (lf 9150566958536455831630) (lf 14698569875) (lf 14698569875)) (node (lf 2056315) (lf 7231970428395444469768) (lf 2056315) (lf 2056315))) (node (node (lf 85837127663781805736280076) (lf 107214464319540) (lf 909830484191166524) (lf 85837127663781805736280076)) (node (lf 68723839311931) (lf 927827293467426844) (lf 68723839311931) (lf 68723839311931)) (node (lf 9224371956382669815962) (lf 1004400584444756004) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3375377) (lf 7231970430594467725324) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1122313) (lf 3440975) (lf 7305793448880598712356) (lf 1122313)) (node (lf 1035927981531652258) (lf 9150269686876188377104) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729259987013) (lf 837768495059386420) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121032807) (lf 1004413779926663224) (lf 8121032807) (lf 8121032807))) (node (node (lf 3154255887) (lf 878285499884830736) (lf 882796793409601574) (lf 3154255887)) (node (lf 102816485367955) (lf 83567179038744) (lf 102816485367955) (lf 102816485367955)) (node (lf 13758931085) (lf 1117004865827602496) (lf 13758931085) (lf 13758931085)) (node (lf 16846315699) (lf 12818645080) (lf 16846315699) (lf 16846315699))) (node (node (lf 10268893331) (lf 1080953531236483100) (lf 1098976173398753330) (lf 10268893331)) (node (lf 8120639543) (lf 837755296490553372) (lf 8120639543) (lf 8120639543)) (node (lf 65426915254355) (lf 1004393985495842824) (lf 65426915254355) (lf 65426915254355)) (node (lf 14020102025498824769596) (lf 74773770665992) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 121508719730829) (lf 107214866481210) (lf 9003002003250161090620) (lf 121508719730829)) (node (lf 68723570745373) (lf 1080962874132037676) (lf 68723570745373) (lf 68723570745373)) (node (lf 121510666272924) (lf 105014367027236) (lf 121510666272924) (lf 121510666272924)) (node (lf 3522845) (lf 891789697939456012) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138821) (lf 3457327) (lf 7231871364596804927524) (lf 1138821)) (node (lf 1826967) (lf 136352529055808) (lf 990899677141106756) (lf 1826967)) (node (lf 1597507) (lf 113254932676652) (lf 1597507) (lf 1597507)) (node (lf 942183) (lf 1004413778718703654) (lf 942183) (lf 942183))) (node (node (lf 900803498022609028) (lf 3244381) (lf 1098968476817162276) (lf 900803498022609028)) (node (lf 90068884478223274941366282) (lf 7600869285471334072336) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 110514207752328) (lf 927840487606960180) (lf 110514207752328) (lf 110514207752328)) (node (lf 15772246187) (lf 105015977771068) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731956877) (lf 89619862355984) (lf 846770194340085802) (lf 9731956877)) (node (lf 103916265447603) (lf 7379517368183718068248) (lf 103916265447603) (lf 103916265447603)) (node (lf 8781650092016033906830) (lf 9150512912042392404040) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986667575) (lf 7231862342004387381256) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416393367) (lf 117660831105068) (lf 909828286778523704) (lf 12416393367)) (node (lf 136351858475160) (lf 7379535384781250838556) (lf 136351858475160) (lf 136351858475160)) (node (lf 48934106505241) (lf 105012488110088) (lf 48934106505241) (lf 48934106505241)) (node (lf 9445859000902036996286) (lf 6936723446222775697420) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 6789203550022498926628) (lf 2483101701)) (node (lf 10805813393) (lf 927853686511222860) (lf 1098993765584666706) (lf 10805813393)) (node (lf 125907840344261) (lf 1080976068271767596) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925283) (lf 1004406082405629994) (lf 1925283) (lf 1925283))) (node (node (lf 1155085) (lf 3285391) (lf 7748398214159633039398) (lf 1155085)) (node (lf 1351112876580175884) (lf 7600977371862391160848) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 120410282221707) (lf 900819989354315830) (lf 120410282221707) (lf 120410282221707)) (node (lf 16175194319) (lf 122608834707526) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013723795) (lf 927848735823216664) (lf 7231952437086679138354) (lf 12013723795)) (node (lf 9002857885867424759972) (lf 7527172385566955733016) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 101553901283135817486237712) (lf 8043744298613848326220) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 66528305946681) (lf 7231889363602151653384) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12550627475) (lf 1116999921649516590) (lf 882808886426894396) (lf 12550627475)) (node (lf 138001260109995) (lf 8855337961075482624028) (lf 138001260109995) (lf 138001260109995)) (node (lf 12765696388745191374874) (lf 1004418175020449804) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3219847) (lf 6789203536828359393292) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617319431) (lf 3227975) (lf 828752497295687716) (lf 2617319431)) (node (lf 98967120789636) (lf 1080983770423492698) (lf 98967120789636) (lf 98967120789636)) (node (lf 118210990497927) (lf 6862999539014284247086) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547813) (lf 1004413779524010034) (lf 16443547813) (lf 16443547813))) (node (node (lf 86321394720901) (lf 3539321) (lf 828753597881057318) (lf 86321394720901)) (node (lf 16107552912) (lf 702645107706527768) (lf 16107552912) (lf 16107552912)) (node (lf 51132458688525) (lf 981886981670387770) (lf 51132458688525) (lf 51132458688525)) (node (lf 1990771) (lf 14965997648) (lf 1990771) (lf 1990771))) (node (node (lf 1482905) (lf 89620667170844) (lf 7748515314347014651954) (lf 1482905)) (node (lf 9076653869361651925158) (lf 927825094444171288) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16443482323) (lf 981902374833176662) (lf 16443482323) (lf 16443482323)) (node (lf 16846315739) (lf 846751502642413576) (lf 16846315739) (lf 16846315739))) (node (node (lf 12684861595) (lf 900827140072210486) (lf 909830485801779260) (lf 12684861595)) (node (lf 33539064438813) (lf 1116978477817331740) (lf 33539064438813) (lf 33539064438813)) (node (lf 6241869853) (lf 1004406082002976804) (lf 6241869853) (lf 6241869853)) (node (lf 3391763) (lf 846753701665669132) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1677860873) (lf 3178833) (lf 882795692824231972) (lf 1677860873)) (node (lf 3825524773) (lf 7379400270195359711248) (lf 3825524773) (lf 3825524773)) (node (lf 44535120453641) (lf 1116991671687970868) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121098345) (lf 1004423675531460664) (lf 8121098345) (lf 8121098345))) (node (node (lf 9731956871) (lf 878297594512916496) (lf 91266445148198) (lf 9731956871)) (node (lf 8929043885775664726162) (lf 963853888912719896) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535523139655) (lf 113258019799104) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727597867109) (lf 122610311299164) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 12282159251) (lf 107212853706780) (lf 846777890384609336) (lf 12282159251)) (node (lf 66524816023605) (lf 927827290380140572) (lf 66524816023605) (lf 66524816023605)) (node (lf 47834326425623) (lf 1004400582565707784) (lf 47834326425623) (lf 47834326425623)) (node (lf 974959) (lf 1098953083654569992) (lf 974959) (lf 974959))) (node (node (lf 270351) (lf 963877535123947578) (lf 7748524331441874059332) (lf 270351)) (node (lf 103916332548252) (lf 100059853537324) (lf 103916332548252) (lf 103916332548252)) (node (lf 6241853521) (lf 105014367158308) (lf 6241853521) (lf 6241853521)) (node (lf 3490079) (lf 909804096448970764) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138823) (lf 3309875) (lf 8117315080136474017828) (lf 1138823)) (node (lf 1318945) (lf 918844288233209928) (lf 9002956972751445442630) (lf 1318945)) (node (lf 680003) (lf 136347495432236) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 105014501244966) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 5033271307) (lf 3440993) (lf 90166933520420) (lf 5033271307)) (node (lf 129205167022219) (lf 900799095143661584) (lf 129205167022219) (lf 129205167022219)) (node (lf 13490487432) (lf 9150666023434607001652) (lf 13490487432) (lf 13490487432)) (node (lf 16108044516) (lf 1004413780731969604) (lf 16108044516) (lf 16108044516))) (node (node (lf 10805715085) (lf 107212584615960) (lf 7305793452179133595690) (lf 10805715085)) (node (lf 12685058227) (lf 837753097870065688) (lf 12685058227) (lf 12685058227)) (node (lf 5436465225) (lf 9150548940839411433544) (lf 5436465225) (lf 5436465225)) (node (lf 16712130743) (lf 738665111585325064) (lf 16712130743) (lf 16712130743))) (node (node (lf 12416393353) (lf 136352529055788) (lf 101162049732664) (lf 12416393353)) (node (lf 33539064422427) (lf 837755300919853084) (lf 33539064422427) (lf 33539064422427)) (node (lf 8120901657) (lf 1004392886252634124) (lf 8120901657) (lf 8120901657)) (node (lf 1056893) (lf 747674509326467084) (lf 1056893) (lf 1056893)))) (node (node (node (lf 4630814725) (lf 3473729) (lf 7453286336677250744356) (lf 4630814725)) (node (lf 319523) (lf 112163273277516) (lf 319523) (lf 319523)) (node (lf 15369609413) (lf 1080977167783411756) (lf 15369609413) (lf 15369609413)) (node (lf 8929278100447367282850) (lf 122606955659306) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42334217707533) (lf 3482023) (lf 6789203551122010554406) (lf 42334217707533)) (node (lf 11142328850567594852366) (lf 9150503874056812068880) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 129207314768011) (lf 9150566945342316298294) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040911055) (lf 108864469794886) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161436819) (lf 1080971123154092056) (lf 828760193877082162) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 8855337958876459368472) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 63227757748243) (lf 8855419052257054507084) (lf 63227757748243) (lf 63227757748243)) (node (lf 136905775554745) (lf 7305712368694143107080) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14698373275) (lf 900827139937992756) (lf 9002893916859104002108) (lf 14698373275)) (node (lf 9224227824150620029098) (lf 7896125283639350624284) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138003542139083) (lf 105012756545548) (lf 138003542139083) (lf 138003542139083)) (node (lf 3318163) (lf 6936804511016068513804) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10134560903) (lf 3195211) (lf 7231970443788607258660) (lf 10134560903)) (node (lf 1026919682161262724) (lf 131954482577520) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8486466157489772093634) (lf 7600959373956556062766) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7047274535) (lf 1004423675128807474) (lf 7047274535) (lf 7047274535))) (node (node (lf 702640716170477700) (lf 3391869) (lf 846767995316830246) (lf 702640716170477700)) (node (lf 30240126951443) (lf 7895909108658213191704) (lf 30240126951443) (lf 30240126951443)) (node (lf 51132458639373) (lf 963880277192015936) (lf 51132458639373) (lf 51132458639373)) (node (lf 7718199347) (lf 115461539430482) (lf 7718199347) (lf 7718199347))) (node (node (lf 1482885) (lf 918823944650850332) (lf 9002902918560800620594) (lf 1482885)) (node (lf 1515577) (lf 9150566928849641881624) (lf 1515577) (lf 1515577)) (node (lf 2007251) (lf 122608163479612) (lf 2007251) (lf 2007251)) (node (lf 16846119099) (lf 7453367386077380771848) (lf 16846119099) (lf 16846119099))) (node (node (lf 121508719730843) (lf 981884785264377910) (lf 103361072988220) (lf 121508719730843)) (node (lf 35738221977629) (lf 918829986595848236) (lf 35738221977629) (lf 35738221977629)) (node (lf 6241755165) (lf 891817740586237988) (lf 6241755165) (lf 6241755165)) (node (lf 3473689) (lf 7305793435686459179020) (lf 3473689) (lf 3473689)))) (node (node (node (lf 79791760533807327459983364) (lf 3162451) (lf 891802891542118436) (lf 79791760533807327459983364)) (node (lf 7046897703) (lf 702640715028725776) (lf 7046897703) (lf 7046897703)) (node (lf 48933703852101) (lf 7896107282434980642868) (lf 48933703852101) (lf 48933703852101)) (node (lf 1925227) (lf 1099000916973879352) (lf 1925227) (lf 1925227))) (node (node (lf 13892706443) (lf 89619861864464) (lf 6789203553321033809962) (lf 13892706443)) (node (lf 33538930286643) (lf 83571205570584) (lf 33538930286643) (lf 33538930286643)) (node (lf 61028197556295) (lf 1117024657037197376) (lf 61028197556295) (lf 61028197556295)) (node (lf 13724936101522781798452) (lf 6051162634893771505672) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 14429905047) (lf 100066497314860) (lf 9002857885863061717048) (lf 14429905047)) (node (lf 4362543129) (lf 1116978477548273692) (lf 4362543129) (lf 4362543129)) (node (lf 135804116164807) (lf 882810539452432392) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105583) (lf 6936714439023520940044) (lf 2105583) (lf 2105583))) (node (node (lf 10551816850932691550222) (lf 107214866972730) (lf 909834882237677636) (lf 10551816850932691550222)) (node (lf 532543) (lf 1080963973643681836) (lf 532543) (lf 532543)) (node (lf 6241787937) (lf 860280998456541222) (lf 6241787937) (lf 6241787937)) (node (lf 3309861) (lf 990868890010124300) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204363) (lf 3359031) (lf 6936741473815424745508) (lf 1204363)) (node (lf 270365) (lf 963880284506996808) (lf 111056580640842) (lf 270365)) (node (lf 1728707) (lf 963880277192015916) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 105014501376038) (lf 1876163) (lf 1876163))) (node (node (lf 11476770955) (lf 3539297) (lf 1098968476817358884) (lf 11476770955)) (node (lf 1053944578863022218) (lf 1116971880478670864) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 99739700883462732043010058) (lf 1080963973643763766) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16107995340) (lf 122608700555332) (lf 16107995340) (lf 16107995340))) (node (node (lf 5570224147) (lf 878301993096364056) (lf 891806191687614506) (lf 5570224147)) (node (lf 103916265447589) (lf 900803493190172696) (lf 103916265447589) (lf 103916265447589)) (node (lf 62127843434513) (lf 9150666034429723279432) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577781943) (lf 6272640657369000624136) (lf 16577781943) (lf 16577781943))) (node (node (lf 3959660571) (lf 837765199141748782) (lf 990893079266000952) (lf 3959660571)) (node (lf 94905178124558541550600218) (lf 963856087936139292) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 67626206978131) (lf 1004400582834143244) (lf 67626206978131) (lf 67626206978131)) (node (lf 8658034753) (lf 6936741460621285212172) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13221568645) (lf 3178821) (lf 8117369123332002562084) (lf 13221568645)) (node (lf 1368227) (lf 1117005968225271886) (lf 1368227) (lf 1368227)) (node (lf 47834057990151) (lf 1117010363385823276) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047258149) (lf 1004423674591936554) (lf 7047258149) (lf 7047258149))) (node (node (lf 81000833945388945089052676) (lf 3277173) (lf 6936804525309719674918) (lf 81000833945388945089052676)) (node (lf 16040452267) (lf 8855364976076177129488) (lf 16040452267) (lf 16040452267)) (node (lf 8634058123378647646346) (lf 1080966172667019322) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1974385) (lf 111063492919370) (lf 1974385) (lf 1974385))) (node (node (lf 12147990675) (lf 107212585271320) (lf 846774591849726002) (lf 12147990675)) (node (lf 135802102669491) (lf 7896125281440327368728) (lf 135802102669491) (lf 135802102669491)) (node (lf 14698602707) (lf 1117004866096398412) (lf 14698602707) (lf 14698602707)) (node (lf 1153058410315284664) (lf 828737103596027912) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 51129505521677) (lf 981891933230809140) (lf 891816086218522684) (lf 51129505521677)) (node (lf 1548349) (lf 918820094212669468) (lf 1548349) (lf 1548349)) (node (lf 9224371956933029675210) (lf 1004393987374891044) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178765) (lf 828739303156154380) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355835527) (lf 3342667) (lf 846766895805202468) (lf 13355835527)) (node (lf 100617059360903) (lf 684626312492679184) (lf 100617059360903) (lf 100617059360903)) (node (lf 8486466157489704943750) (lf 7527091336166825705524) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781959) (lf 860290895269298232) (lf 16577781959) (lf 16577781959))) (node (node (lf 918820095354028164) (lf 3359103) (lf 7453367402570055188518) (lf 918820095354028164)) (node (lf 92487031319406406267060242) (lf 783709901133545496) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 14832738507) (lf 109959484866624) (lf 14832738507) (lf 14832738507)) (node (lf 16443662515) (lf 1098993765584617535) (lf 16443662515) (lf 16443662515))) (node (node (lf 5838675991) (lf 927848736091652124) (lf 990889780731117618) (lf 5838675991)) (node (lf 4362543159) (lf 1116976278794076184) (lf 4362543159) (lf 4362543159)) (node (lf 2007237) (lf 1004379691844468744) (lf 2007237) (lf 2007237)) (node (lf 14020102025499227619420) (lf 891787498379329544) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 103914654638221) (lf 1116999922186387510) (lf 990895278289256508) (lf 103914654638221)) (node (lf 68723839311901) (lf 837768490630152236) (lf 68723839311901) (lf 68723839311901)) (node (lf 14832853197) (lf 105014366961700) (lf 14832853197) (lf 14832853197)) (node (lf 3326235) (lf 882782498684698636) (lf 3326235) (lf 3326235)))) (node (node (node (lf 110510650499205) (lf 3342675) (lf 9002902910864219226148) (lf 110510650499205)) (node (lf 7046733833) (lf 963849490866208784) (lf 7046733833) (lf 7046733833)) (node (lf 48933166948361) (lf 900818889842688052) (lf 48933166948361) (lf 48933166948361)) (node (lf 1958123) (lf 1004411581171810364) (lf 1958123) (lf 1958123))) (node (node (lf 1187857) (lf 918823943845543952) (lf 7453313361573549899818) (lf 1187857)) (node (lf 64325524299827) (lf 810731500105793560) (lf 64325524299827) (lf 64325524299827)) (node (lf 12322920481182758551566) (lf 7896125307828606435400) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16712114405) (lf 6936606350433440595976) (lf 16712114405) (lf 16712114405))) (node (node (lf 48932092846089) (lf 4496818220) (lf 882806687940509752) (lf 48932092846089)) (node (lf 101717107974297) (lf 810733699129049116) (lf 101717107974297) (lf 101717107974297)) (node (lf 999917328870719638) (lf 909832137216704520) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056431) (lf 738667310071709708) (lf 2056431) (lf 2056431))) (node (node (lf 1564833) (lf 113260637044800) (lf 909834883848290372) (lf 1564833)) (node (lf 1564859) (lf 900822184887795756) (lf 1564859) (lf 1564859)) (node (lf 1585317652275527712) (lf 860288695038050342) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 3162411) (lf 9002956940865608237068) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 155655) (lf 3506477) (lf 6272640672762163413028) (lf 155655)) (node (lf 1826971) (lf 119859854393408) (lf 9002956971651933814852) (lf 1826971)) (node (lf 96718788228421268288241696) (lf 102262903357484) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 876645) (lf 1004410480183771174) (lf 876645) (lf 876645))) (node (node (lf 900799099506311300) (lf 3359067) (lf 90165859713060) (lf 900799099506311300)) (node (lf 32438747504683) (lf 810727102059282448) (lf 32438747504683) (lf 32438747504683)) (node (lf 57730333745161) (lf 918833288352202804) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943787) (lf 122608163684412) (lf 16040943787) (lf 16040943787))) (node (node (lf 10035389081661512728584) (lf 981891930814890000) (lf 7231970447087142141994) (lf 10035389081661512728584)) (node (lf 64325524299813) (lf 9150395792063801491480) (lf 64325524299813) (lf 64325524299813)) (node (lf 999912930287337614) (lf 7896134315027861192776) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2023543) (lf 6272631650169745866760) (lf 2023543) (lf 2023543))) (node (node (lf 84628054252200188107210760) (lf 113260637044780) (lf 891813888269008952) (lf 84628054252200188107210760)) (node (lf 136351858475188) (lf 7379517370382741323804) (lf 136351858475188) (lf 136351858475188)) (node (lf 8120901719) (lf 105012487979016) (lf 8120901719) (lf 8120901719)) (node (lf 2023615) (lf 6272640659568023879692) (lf 2023615) (lf 2023615)))) (node (node (node (lf 7158066364012550996100) (lf 3440955) (lf 765702102512386084) (lf 7158066364012550996100)) (node (lf 270353) (lf 109962102538312) (lf 134148203937872) (lf 270353)) (node (lf 11953940559313576148996) (lf 927853678659469356) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892515) (lf 860288695306485802) (lf 1892515) (lf 1892515))) (node (node (lf 13624369291) (lf 3178857) (lf 7305676356389798494246) (lf 13624369291)) (node (lf 33538124849165) (lf 8855337954478412857360) (lf 33538124849165) (lf 33538124849165)) (node (lf 129206509478091) (lf 8043681236124437119030) (lf 129206509478091) (lf 129206509478091)) (node (lf 7449731119) (lf 1099000917779185732) (lf 7449731119) (lf 7449731119))) (node (node (lf 1269907) (lf 900827138058944536) (lf 1098971775352111146) (lf 1269907)) (node (lf 12685058213) (lf 1080947480969347096) (lf 12685058213) (lf 12685058213)) (node (lf 5436416017) (lf 8855365009061525962828) (lf 5436416017) (lf 5436416017)) (node (lf 70926621122649) (lf 8117315064743311228936) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 10537361547) (lf 927837191689322542) (lf 1098979471933636664) (lf 10537361547)) (node (lf 138001394393259) (lf 7600959364060951412764) (lf 138001394393259) (lf 138001394393259)) (node (lf 50033349713947) (lf 1004410478438940684) (lf 50033349713947) (lf 50033349713947)) (node (lf 17249009904) (lf 765688908372852748) (lf 17249009904) (lf 17249009904)))) (node (node (node (lf 1613957) (lf 3342661) (lf 7453313358275015016484) (lf 1613957)) (node (lf 3020201989) (lf 1117010366271782998) (lf 3020201989) (lf 3020201989)) (node (lf 127007486189767) (lf 131949717749804) (lf 127007486189767) (lf 127007486189767)) (node (lf 1876165) (lf 882810542271004722) (lf 1876165) (lf 1876165))) (node (node (lf 86321394720907) (lf 3424633) (lf 7748461264554416341030) (lf 86321394720907)) (node (lf 16174669969) (lf 963849493416689680) (lf 16174669969) (lf 16174669969)) (node (lf 44535388921869) (lf 900822188377571386) (lf 44535388921869) (lf 44535388921869)) (node (lf 1657395039200673872) (lf 1099000918181838922) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 1286297) (lf 878301993364799516) (lf 9002857882564526833714) (lf 1286297)) (node (lf 135801968418983) (lf 7896134288639582126104) (lf 135801968418983) (lf 135801968418983)) (node (lf 133605092909203) (lf 9150666037728258162766) (lf 133605092909203) (lf 133605092909203)) (node (lf 8389615707) (lf 7305757404690416893960) (lf 8389615707) (lf 8389615707))) (node (node (lf 10478164998020038606860) (lf 837769597188259894) (lf 7748542341442337062972) (lf 10478164998020038606860)) (node (lf 33539064504365) (lf 9150548916650155622428) (lf 33539064504365) (lf 33539064504365)) (node (lf 1810525) (lf 860288694903832612) (lf 1810525) (lf 1810525)) (node (lf 3457297) (lf 7305757406889440149516) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1140924423) (lf 3457359) (lf 7453367401470543560740) (lf 1140924423)) (node (lf 1035923583015338118) (lf 684626316519211024) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 40136939708425) (lf 900818886352961588) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274569) (lf 1004418177973239864) (lf 7047274569) (lf 7047274569))) (node (node (lf 5301739535) (lf 734172510832263184) (lf 91265371340838) (lf 5301739535)) (node (lf 102816619585683) (lf 900803493190008856) (lf 102816619585683) (lf 102816619585683)) (node (lf 14832738445) (lf 112158508154944) (lf 14832738445) (lf 14832738445)) (node (lf 16309182643) (lf 14966128728) (lf 16309182643) (lf 16309182643))) (node (node (lf 10268893319) (lf 1080971123422527516) (lf 7231970454783723536440) (lf 10268893319)) (node (lf 66524279136281) (lf 85766202294300) (lf 66524279136281) (lf 66524279136281)) (node (lf 48934106587159) (lf 860280996443275272) (lf 48934106587159) (lf 48934106587159)) (node (lf 1056887) (lf 945830694444744712) (lf 1056887) (lf 1056887))) (node (node (lf 8117414157133615939724) (lf 900822190994817082) (lf 1098981670956892220) (lf 8117414157133615939724)) (node (lf 103916399665309) (lf 1116991671687872556) (lf 103916399665309) (lf 103916399665309)) (node (lf 1827035) (lf 122606553071652) (lf 1827035) (lf 1827035)) (node (lf 3359007) (lf 891789699013197836) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204357) (lf 3506479) (lf 7453232293481722200100) (lf 1204357)) (node (lf 1564815) (lf 10939760704) (lf 9002920943954426413126) (lf 1564815)) (node (lf 565315) (lf 117653516058668) (lf 565315) (lf 565315)) (node (lf 942187) (lf 105014501179430) (lf 942187) (lf 942187))) (node (node (lf 1138699) (lf 3318163) (lf 945846087607533604) (lf 1138699)) (node (lf 90068884532266470469812234) (lf 9150395787665754980368) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 110514207752328) (lf 9150548929844295155764) (lf 110514207752328) (lf 110514207752328)) (node (lf 16175161549) (lf 122608163815484) (lf 16175161549) (lf 16175161549))) (node (node (lf 9731956873) (lf 107212048400400) (lf 8117414162626811232298) (lf 9731956873)) (node (lf 101716973740197) (lf 7527091320773662916632) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436465229) (lf 927851482723237960) (lf 5436465229) (lf 5436465229)) (node (lf 16712130803) (lf 7305649318299359805448) (lf 16712130803) (lf 16712130803))) (node (node (lf 101715094462601) (lf 119857706909740) (lf 9002920936257845018680) (lf 101715094462601)) (node (lf 136351858458776) (lf 7527109337371195686940) (lf 136351858458776) (lf 136351858458776)) (node (lf 66526426882073) (lf 122604674154504) (lf 66526426882073) (lf 66526426882073)) (node (lf 2105473) (lf 7231871351402665394188) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4630585349) (lf 3375425) (lf 6936777502612443775012) (lf 4630585349)) (node (lf 10805780625) (lf 963882483530252364) (lf 120953259130968) (lf 10805780625)) (node (lf 112713432342661) (lf 1117004865827602476) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990851) (lf 1004410480452206634) (lf 1990851) (lf 1990851))) (node (node (lf 24740152582155) (lf 3375473) (lf 765703202024013862) (lf 24740152582155)) (node (lf 1433647) (lf 7896125277042280857616) (lf 1433647) (lf 1433647)) (node (lf 129207314800843) (lf 8855355989767643299894) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194287) (lf 1004418178912763974) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161207443) (lf 963859940656201752) (lf 7305739413381651562546) (lf 14161207443)) (node (lf 1499191) (lf 7600959361861928157208) (lf 1499191) (lf 1499191)) (node (lf 1728595) (lf 8855401037858544992332) (lf 1728595) (lf 1728595)) (node (lf 66527500640313) (lf 7453250292487068925960) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14698111123) (lf 95668451377198) (lf 7748515319844572790844) (lf 14698111123)) (node (lf 138001260109979) (lf 9150485866255372320796) (lf 138001260109979) (lf 138001260109979)) (node (lf 12765696388745191309338) (lf 105012756414476) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3227907) (lf 7305712370893166362636) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4764803079) (lf 3260743) (lf 8117396144929766834212) (lf 4764803079)) (node (lf 125356406513826) (lf 1117012567442522202) (lf 125356406513826) (lf 125356406513826)) (node (lf 127008023109831) (lf 7527082325669036064814) (lf 127008023109831) (lf 127008023109831)) (node (lf 15369543845) (lf 1004418177570586674) (lf 15369543845) (lf 15369543845))) (node (node (lf 112709673787525) (lf 3187075) (lf 9002839861568947552294) (lf 112709673787525)) (node (lf 1966224) (lf 702645109048705048) (lf 1966224) (lf 1966224)) (node (lf 51132727140421) (lf 1116994970491748410) (lf 51132727140421) (lf 51132727140421)) (node (lf 8255348851) (lf 122610311200848) (lf 8255348851) (lf 8255348851))) (node (node (lf 12147990661) (lf 107212853215260) (lf 882803389405626418) (lf 12147990661)) (node (lf 9076653869361651925142) (lf 8043744270026546003992) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810643) (lf 1117010363654537302) (lf 1810643) (lf 1810643)) (node (lf 16846315707) (lf 8117414143935113560072) (lf 16846315707) (lf 16846315707))) (node (node (lf 14832345243) (lf 927841589735833654) (lf 945859281344397372) (lf 14832345243)) (node (lf 68723570860077) (lf 837765192095219756) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725718605901) (lf 882795691482013732) (lf 68725718605901) (lf 68725718605901)) (node (lf 3375385) (lf 8117414146134136815628) (lf 3375385) (lf 3375385)))) (node (node (node (lf 40133852274697) (lf 3211601) (lf 8117450188125295378468) (lf 40133852274697)) (node (lf 2617548809) (lf 7526974222785304559632) (lf 2617548809) (lf 2617548809)) (node (lf 57730333745223) (lf 98964368523316) (lf 57730333745223) (lf 57730333745223)) (node (lf 7584161865) (lf 105015709335608) (lf 7584161865) (lf 7584161865))) (node (node (lf 11745239183) (lf 878300893047848976) (lf 1098969576328855590) (lf 11745239183)) (node (lf 8929061900174174208146) (lf 981868287690637336) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 61028331806795) (lf 1117010363385823296) (lf 61028331806795) (lf 61028331806795)) (node (lf 68727597867061) (lf 1099000919389798492) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14429642899) (lf 95668450738220) (lf 846777890921480248) (lf 14429642899)) (node (lf 3825639449) (lf 963856087935975452) (lf 3825639449) (lf 3825639449)) (node (lf 12618104419557713788998) (lf 1004403881100640264) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 14093889000144529899582) (lf 6125057699778824273932) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 221207) (lf 981886984287633466) (lf 891820484265033796) (lf 221207)) (node (lf 12685099164) (lf 900819985864507436) (lf 12685099164) (lf 12685099164)) (node (lf 8657805401) (lf 122606553202724) (lf 8657805401) (lf 8657805401)) (node (lf 3178789) (lf 8117477196528920117260) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204359) (lf 3326259) (lf 747687705076613156) (lf 1204359)) (node (lf 2214830105) (lf 927851485340483656) (lf 108858631192646) (lf 2214830105)) (node (lf 1614019) (lf 8322023468) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 122606687289382) (lf 1892581) (lf 1892581))) (node (node (lf 5033517067) (lf 3473761) (lf 1098968476817227812) (lf 5033517067)) (node (lf 837765199679471754) (lf 918813493921579024) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1663051) (lf 1116991671956865076) (lf 1663051) (lf 1663051)) (node (lf 131957100675276) (lf 122608700489796) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 10805715081) (lf 878297595049787416) (lf 882798990822244394) (lf 10805715081)) (node (lf 12148170917) (lf 7379535382582227583000) (lf 12148170917) (lf 12148170917)) (node (lf 62127843434569) (lf 963880279742267464) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577880279) (lf 8117306057544056471560) (lf 16577880279) (lf 16577880279))) (node (node (lf 101715631349897) (lf 10939760684) (lf 1098979471933440056) (lf 101715631349897)) (node (lf 32439015923739) (lf 900805692213428252) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426767385) (lf 860278797688422412) (lf 66526426767385) (lf 66526426767385)) (node (lf 8658067521) (lf 7748380185467472363532) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 9463472261) (lf 3506497) (lf 801730898994544676) (lf 9463472261)) (node (lf 352291) (lf 963883583041880142) (lf 352291) (lf 352291)) (node (lf 8412634141899923931268) (lf 1117005965339246636) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 1004418177033715754) (lf 1876069) (lf 1876069))) (node (node (lf 24740957888517) (lf 3506545) (lf 6936777503711955402790) (lf 24740957888517)) (node (lf 11142328850567594819598) (lf 918813497142902800) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8634058124478226456770) (lf 900822184887844922) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040911023) (lf 122608834904134) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537345171) (lf 1116982327987077144) (lf 828760194950823986) (lf 10537345171)) (node (lf 93696104730989123407757334) (lf 9150485864056349065240) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12470512453668972421186) (lf 9150566957436944203852) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 141303956283577) (lf 9002812823478508863496) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 8043618171440365453450) (lf 927848737702264884) (lf 7453376421863937851452) (lf 8043618171440365453450)) (node (lf 9224227824150620029082) (lf 8043699236229295472668) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003542139035) (lf 122604942589964) (lf 138003542139035) (lf 138003542139035)) (node (lf 3326211) (lf 7231952416195958210572) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208302727) (lf 3244363) (lf 7305757420083579682852) (lf 11208302727)) (node (lf 1368103) (lf 136352529088632) (lf 1368103) (lf 1368103)) (node (lf 7896134315035445444742) (lf 900815591307804718) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6912794663) (lf 105015306682418) (lf 6912794663) (lf 6912794663))) (node (node (lf 7526974222789667537028) (lf 3416479) (lf 8117414160427787976742) (lf 7526974222789667537028)) (node (lf 92487031319406406334308386) (lf 8043483061248158040088) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 12249052440094493458444) (lf 981894675969933376) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16577896691) (lf 122609640079442) (lf 16577896691) (lf 16577896691))) (node (node (lf 810733705035399300) (lf 918820090991370268) (lf 9002920932959310135346) (lf 810733705035399300)) (node (lf 35737953558581) (lf 981868289972715544) (lf 35737953558581) (lf 35737953558581)) (node (lf 16443482309) (lf 122608700391487) (lf 16443482309) (lf 16443482309)) (node (lf 1130536563082215610) (lf 882780299124572168) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 10805813389) (lf 981891933365026870) (lf 1098981670956695612) (lf 10805813389)) (node (lf 68723839311925) (lf 1116988373152940076) (lf 68723839311925) (lf 68723839311925)) (node (lf 8389369885) (lf 1004411579561197604) (lf 8389369885) (lf 8389369885)) (node (lf 3490073) (lf 7453367388276404027404) (lf 3490073) (lf 3490073)))) (node (node (node (lf 84122371432583) (lf 3227987) (lf 7748524313849688014884) (lf 84122371432583)) (node (lf 7046750217) (lf 900799095143497744) (lf 7046750217) (lf 7046750217)) (node (lf 57729796874309) (lf 8043681235024925491252) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449960523) (lf 882810542942093372) (lf 7449960523) (lf 7449960523))) (node (node (lf 11745222791) (lf 107212047908880) (lf 7748434245155675324458) (lf 11745222791)) (node (lf 31339638579237) (lf 783709902341521432) (lf 31339638579237) (lf 31339638579237)) (node (lf 43435743043599) (lf 131949717749824) (lf 43435743043599) (lf 43435743043599)) (node (lf 13724936103172250566708) (lf 6124949611188743929864) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 7896026202252887867526) (lf 102265520603180) (lf 7305793459875714990136) (lf 7896026202252887867526)) (node (lf 8120705081) (lf 85770228826140) (lf 8120705081) (lf 8120705081)) (node (lf 118211661586583) (lf 1004410478170505224) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105567) (lf 7231862344203410636812) (lf 2105567) (lf 2105567))) (node (node (lf 1319067) (lf 109962102112320) (lf 7748542345840383574084) (lf 1319067)) (node (lf 516155) (lf 1116992771199516716) (lf 516155) (lf 516155)) (node (lf 8657772625) (lf 1004396186532397094) (lf 8657772625) (lf 8657772625)) (node (lf 3326245) (lf 76972793921548) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335435) (lf 3424567) (lf 7231889378995314442276) (lf 1335435)) (node (lf 2214797329) (lf 981894683016511560) (lf 990902974870585418) (lf 2214797329)) (node (lf 1613893) (lf 981894675969933356) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 122606687420454) (lf 1876131) (lf 1876131))) (node (node (lf 13624254603) (lf 3162467) (lf 6567806593440074252326) (lf 13624254603)) (node (lf 8633913991695749628042) (lf 7527172381168909221904) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 99740291179273090748661770) (lf 1116992771199598646) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1957999) (lf 1004423676336767044) (lf 1957999) (lf 1957999))) (node (node (lf 5570256915) (lf 837759151089598488) (lf 909820590197129258) (lf 5570256915)) (node (lf 12685090997) (lf 918817891968090136) (lf 12685090997) (lf 12685090997)) (node (lf 5436448841) (lf 1080973870054113352) (lf 5436448841) (lf 5436448841)) (node (lf 16577650871) (lf 6789149491433807593480) (lf 16577650871) (lf 16577650871))) (node (node (lf 6107144219) (lf 95668450885678) (lf 101162049798200) (lf 6107144219)) (node (lf 103916399648939) (lf 1080949679992602652) (lf 103916399648939) (lf 103916399648939)) (node (lf 51133398278171) (lf 860288693293219852) (lf 51133398278171) (lf 51133398278171)) (node (lf 1056881) (lf 7231889365801174908940) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1155205) (lf 3195205) (lf 9002812838871671652388) (lf 1155205)) (node (lf 1400995) (lf 1117005970372755534) (lf 1400995) (lf 1400995)) (node (lf 98531217821735768226848834) (lf 117656066375724) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852564549) (lf 105014769811498) (lf 7852564549) (lf 7852564549))) (node (node (lf 81000834017446539126980612) (lf 3309941) (lf 7231952430489609371686) (lf 81000834017446539126980612)) (node (lf 11745419407) (lf 9150512881256066826256) (lf 11745419407) (lf 11745419407)) (node (lf 8634058124478159274122) (lf 1116994970222854202) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657395039200723048) (lf 122609103208522) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1286291) (lf 89620667007004) (lf 7748479285549995622450) (lf 1286291)) (node (lf 101717107859607) (lf 8043699234030272217112) (lf 101717107859607) (lf 101717107859607)) (node (lf 16309215443) (lf 8043744299713359953998) (lf 16309215443) (lf 16309215443)) (node (lf 136905708437688) (lf 828737104132898824) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 51131384569869) (lf 1116991674574110772) (lf 8117459208518689669180) (lf 51131384569869)) (node (lf 35738222026805) (lf 7896134290838605381660) (lf 35738222026805) (lf 35738222026805)) (node (lf 8191345281055680184474) (lf 860280998322323492) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3195149) (lf 8117396131735627300876) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11208417415) (lf 3391821) (lf 8117414159328276348964) (lf 11208417415)) (node (lf 127005875364007) (lf 7526956208386795044880) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646665) (lf 7896026217641687826484) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 1004406083345154104) (lf 16577781927) (lf 16577781927))) (node (node (lf 918820095555379332) (lf 3383707) (lf 882796791798988838) (lf 918820095555379332)) (node (lf 102816619602099) (lf 810731499300421656) (lf 102816619602099) (lf 102816619602099)) (node (lf 13758980237) (lf 927853678659469376) (lf 13758980237) (lf 13758980237)) (node (lf 16577880275) (lf 1099000918718709842) (lf 16577880275) (lf 16577880275))) (node (node (lf 3691175955) (lf 963877533110681628) (lf 97863514914866) (lf 3691175955)) (node (lf 35737953558553) (lf 783712100156801052) (lf 35737953558553) (lf 35737953558553)) (node (lf 134155184259268) (lf 860277697908342792) (lf 134155184259268) (lf 134155184259268)) (node (lf 14020102025499227619388) (lf 891787498916200456) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 12684861581) (lf 100066497888310) (lf 103361073053756) (lf 12684861581)) (node (lf 33538661785629) (lf 98960341893164) (lf 33538661785629) (lf 33538661785629)) (node (lf 14832853149) (lf 122606553006116) (lf 14832853149) (lf 14832853149)) (node (lf 3375389) (lf 8117450174931155845132) (lf 3375389) (lf 3375389)))) (node (node (node (lf 110511187370117) (lf 3359063) (lf 909817290051633188) (lf 110511187370117)) (node (lf 7046897673) (lf 1080943082922672144) (lf 7046897673) (lf 7046897673)) (node (lf 57729259970569) (lf 7600977391653600460852) (lf 57729259970569) (lf 57729259970569)) (node (lf 2056427) (lf 1004413780195098684) (lf 2056427) (lf 2056427))) (node (node (lf 44531361898505) (lf 927831143100301328) (lf 828755795293700138) (lf 44531361898505)) (node (lf 64324987412517) (lf 7379508360984463310872) (lf 64324987412517) (lf 64324987412517)) (node (lf 12322920481182758518798) (lf 8043699260418551283784) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 136905641205941) (lf 7305541231908302716936) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10330428900450345598984) (lf 13086752812) (lf 8117450199120411656248) (lf 10330428900450345598984)) (node (lf 136901614297269) (lf 7379508363183486566428) (lf 136901614297269) (lf 136901614297269)) (node (lf 1108007568553951382) (lf 1004413776705437704) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056415) (lf 7748371178268217606156) (lf 2056415) (lf 2056415))) (node (node (lf 1826977) (lf 113262784528448) (lf 107758045757508) (lf 1826977)) (node (lf 1564855) (lf 918836583665713196) (lf 1564855) (lf 1564855)) (node (lf 1585337443753328672) (lf 1004403883113906214) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3244331) (lf 990868890010189836) (lf 3244331) (lf 3244331)))))))
set_option maxRecDepth 524288 in
private def p36139 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb6611c82d8a5fb0f341ec8cbea5f72c341ae8b1ca5f3192412841cf8f0e1e140e74199845e066297bc0e5056d0ee61fe83b8a5eb1a34054829ca5e708d4026825aa5e31adc3598634a5df08dc049828ea5db2a7c5d280b118314bae975920908e647ba975c47f08ce485a974c47f0c76109a8fdc4d309a2131c8fd52e7808a055a972c77b0ee21d0269acd350b9634ea971c16b0afd2006209867b10024b8611b8097051d2116447884484a707dc10081988093193c0248252849b010412652df8c8a1c1296ec04904a14b6e31086230ead4b6630c861b0ead49263309248a5af1e043be877b04be0d4c10482c484c31e043be826105891ee63cf86a30f7110263ca83f504520f6c20452d58f2e101a969c79f0a561802429c23b0656214a968c4190bd617a422e52cf858a028c07d84baa59b233c40852cb84760c8c42952c9845e4b1e0788118a58b04d42a4433587f20cd2961c02f084a01d43d8c7b1107d4a5e1fa9296a58300bc21252bf8832017407d845c84cf08f403182c104cd12e604f84b8a57b06ac0d384b8a57717a434e8027034a084a95cc52b0a322ab295bc82f1013237c40452b583fa083c08c52b391264ac646b87e0a4b705ac0cc40dfa4b6218206dc0db001a037a957c23d04cd4ab604f84baa49308f492452ab83e20412954c19f0b5d4a9e35186c48a1317ac07d8508a54b027c25e52a38d021a5a950c229252e4a7e300929d906e226644d8898a5370104128529987f20d7494bc22908154a561178119013e00fc0928026a51f1d2c0d0839a8ea70ff43a986a90f194a2e2f383fd0eaa1e32942c047086d214e02282528ffb1b9c09a82ec8f770dd41b18c9a8f6b195c02884428f6323443dd410b8216467a3d5c83d084d1d0e27691908e7f14bc2af461381fa0b32214c7430ee61cfa210c87f11be1f3a148c2772191042e0858f3f0c9209f4826410ba51619148d082910da644d436891990c26183c085808f003a003431b861d0c3639a473587fd233a1ec49418421107a21143d587b510a61fd42148fbd013e026c04c809d2316440425085990c924a3c2a4904d252245bc0ef8315024e05ac9424429a32213442145289909220f293dc4c323211ff632291a105221b442a791988f631354264928885230a44260864722fa042c00687b11f7a027c089918b01be13240f0919c8f630a44323917d09a24642148c64722fa103c324904d04664a3c085808f002a003432291a10c6e187430b8e691cd64a0c93e883d108a1eac3da87fd10a6227c3fa84291f7a027c04d8099013a462c88092910cf645bc30a849f0caa13ac8648653230a117430f86170226020c133816b055e084c14881dd07220fba214c6370216191c8be928324fa21143da87f510821ec43e08649209a4a3c00a9295231610a441e87ab0ffa19248268233011e005430f8617054619ec138828d24f6432294ac233011e00740068e691cd602a405380a322020a8c061824b03720bcc93c8156a50b0644109527d881e108293dc2af04cd042e32291a1250a1924826927b02164a2a93dc61f0c3a0bfc89a80390252009a085c10b0fea1ed44228649209a00d4207863724fa109a085c10b09821924826803504664a1431b824b24f644041518fbd252700dc08980d8821700e4324904d006a4a1432291a10c6e187c30e8027022221143da87f5021610a693d9100821700d42148e691cd64a448b782a302163ef2214c23304960bfc214529184660c1c150824a885304a489a4111881e10a2085c11103be049408580d4a51f1924323904d006a45f2942d28f250904460ee811101a94a3e02b928d84e24322945c64722f949ee30f861704e249ea944d18b013e3ef23d9c7b3117a1bd2943c71f02ea0d3a942c64920994a0e93e919ea50311dc8cf527f90a6233c41e527d88ee464293dd0c90572099a93cc1910316084a93bc71f02ea15fa93ac21d03ea17fc3f388df112149ce42988cf0f7949c60218436a4df057438481870e6649b63eb889b119502361fc815b0e160cdc399881d11be2312045c08d0016022a934c41b24d149ae0928213031a055a934c68d015212ea933c7530769499604e82b90535049e0ab801d024a045406a4125824e049410952638af21c82284c6b90a1149862f586b90a19497e0308026a47b090418d923ca4bb17ac2844851911e214292dc8df115d4966467885290931eac4245257919e1ff2425c84b10a949560b5821290f31ecc43c48a98ca611023d6c7ad1151212e3d6884aa4a708ec191824c90b7215c46188769003127c42d8800a4a308ec126485b8f6a216a128c23b04a11fe646787f8a49f204c3ffc8c30ffd095611d8254a49b225c3e3c8b50f8d1a760b78173004d1a6634e86190d31492e0b8816d004d05960b38165004d49260318268a48f179c2528508a48b208c46f88d2a4870fd420447b9912e1ee445986c2a4830c4409482eca47f02c4081523d82521b74176523b83f208040f35239968616246985237845605a40cc41db834e06ac25e41cf839e076c109523583f6080c0f3514788ca11fc23d8f5e87130ce41c4512ba46a44ac91b906305ee451a91ad23506060bd4180903ea46f0be4182902ea25744ac91ad23505fa0c1c8165235a0a60bec89c512ba08244ac17f9174a46714ac54f52318a462a9a211c40f0845) (ReplayFast.packedGroup 6 0x4e1645286c4a6e31e8c9b85383894a322a9c0c09f01b94dfe0e292b30c014df628785211916325407886ad0a1631b4222934925f94dee41c88b8a6f31ea441e53758b26088c03983bd26ea31b29bbd3690c054dd61ba88b303124dce3eb8836a63b4c74300537186ea10129b7c7490ec54db635086c4a6d718049b4c899116d1f2e3e58106a6cf21843e253658d4e0ada9b1c87910854d863a385aca6bf132c834535d89ce036a9adc7470ec54b3e3569351259e49729acc15d03054d5e324824ea6ab06ac6485341814202a492e532b80a60154109531781a24c5c08c80eb01da4ca60a8931f827e009a98ec89311461d8a98bc42b022601e403e84e9027e12b4013531188561252986c1f5113d1f2e3e588b8a60f1ab42855303802a020a97bc63f26894ba613f9094a5ab11142c052cf9922125c961c74725514b060738106a54300ec92852998f2a4a562eb85fea52304d437382eea4df106c94a526584824c0a3d5c63f0f55049e01f8126a47f08f49834b13881e4b0a471c41b259d23862c7926e91bf08f49a048dd847a4c42046c3670119235e1fa92a091ab086491f48d18bce4ca2467c02f25d1200604b880091934c7498648c3847a4c5a45ec3fb25ed22d698f8b1291670fd496a48ad881e4b02454c4111151226e3209290911f1e8c94c488b8e221ce241dc23f24c9102e1fa840a856b0fec15a428f846e0a3a146c2370519128e20984a2887f104421f44438822110a19bc3f9066d096e11a825a856f0fec15b449f8826127a125c23304950b7611c82dc85b708e416d42d784720b5a203c3f5080d10161fa840488070fd42014425881e109229cc4150a71110620884408a6f105429b4839907620e23ecc83b0fb11f2e41d87ca83eb226c0fa47e391361f8a434c89b10d120b644d888a8f93226c3e447d791361f5a0d1c82d0345002641680088fef20b43fb47c3905a1f0a40bc82d102d21ce447887290f7223c43d48a5916a22ca433c8b510cd203645a880c9037232440d488191922202091c8d70245228e46b88d49113235c444485f91ae217a412c8d71049206646b8818900b235c40247ed91be1fb23e6c8df0f99221e46f888690ff237c43f486191be2182411c8df1045207646f881c914322b445e47b791861eda446c8c3111921c6461887090af230c42b47c191861f02437c8d110dd1fae46787ea8f53233c3d44875919e21d23b7c8e30edd227e470876e8fdb23743b74615914218523f5c89f0c291f9e45286148fbb228c30a41f58fda07d23edc7eb03e91f363f381f483471f740d147b78fb6068a091c7cd024500263db80088f5f1ebc00447a98f5200223f0c21d0c02224c46b87e126550e6e1fb839a873b0fdc1ce449d88261272250c413094114ee20a853a857708fc15d533184524cc2980c23d26014b8e2f492e2849b08ec12652d3844e4b4a94bc7a3252d4b8633d92e084c303dc13052bd88364af225cc41b09714b1637392c4a54b106c952528f87ee4a3a956c41b25591ed620887b4a50b105c9425271882e49c2933c3fd24cd4d4e0229252858b1004162424f8476093a286c5eb0a190a5e11f8296853708fc14d4299847e0a6221bc417086d16f62f385bc897f106c25f44b7883612da920c2412481141e2f585068a0b17ac282450b8bd6142a1a6c3ff06990d461ff835086a70ffc1a943bb87fa0eea1dac3fd07690ece1fe83b284d308f41344265847a0992135c23d04d50a7611f829c85d3090417442ed84820bb22a4c41d0a91098e11e826288b7106422d45838bd2160a2c0c5e90b0115fe2f4857e86970ffc1a5434f87fe0d3a178c24105e10bae12082ea85df0904177429f847e0a7a22ec41908b9116620c845888ab106422a44578832115a25dc41b097512f620d84bc8af717a42bd457d8bd215f29a8c6ad248d17162f385c48b83179c2e045bf8bce16fa2e1c5e70b85076e20d81daa677106499d533387024cca985c64925354bd611f92f48c6718cc98548538c9a214a024c23b009149de2f492768ffb09043fe528787fe4a1a9a7c8910c014d360c1934b912a1f4e46487d284cf198413347e98fd207d29a4c589191d204640888cf11761bca3fdc8c90ff54d1e0368f089107226c441481f9192207a9a1d3430de54d1637984272687211445f42bb8576028414d534180b64ce4957533f8cbe1cea99ec05700c6124299dc0630cc2117299cc0f701e6009a213c40f084d4cde009861d04a14cd6312801b255d4cce1ff871502d20d3a998c7a30bfd4ae629092b8a5f74cc41ba92faa6632c741b18c98a65f185c128532d84360f0c995c19d03854ca60d980eb04254c9e10e889d03861f9641d87e4a5fb08a497e53258d561aa431a532387fe05a41a55321912a231e46488c6a63f0dec1b2837716154c761bd837712454c6e02b93198072020a98bc2b905314b7656c8b1b079a2bca327c64f25b9327e966883c9627327c5894c05980a4c565d08b9307822dd2989c5e90e36112c2c053118bd24924980871b0b014c3e5948b1b07822bca986ca0d06ea24e297ec7a30bfe4a749214c05a5fa30541e18c04a617189400d8268876f0ff41db4803905a200a64fc37506c6327a589cb1306ba2ca2984c0130036020a983d2ff26014c1600b8082a6070bc4013829303620ee2980c05704d14bfe32f865b0f19)) (q (ReplayFast.packedGroup 6 0x16aa98fc0f9263d4e0e64a92ab17064b3c28d8c8b0d5a149c63d84fb138226fc91a81e726aa3f3c28581a5034e0404224802700723d3a64acc95277e2a3c9c18c8b170608b496792ab09f627044df85210a4a321463d80d1258e079c9e7c03900f2503a9c1c51925554b3e9678be7192d4b3e64b8c6d1706171c3cb822927ce1d1c2ef8c90a5874f3c2054be798da0f6c5f34c8f87fa5002631c0392656009a628c19500724cac0414b83992e31b43d18b8304364aac1ee93b30bae20c46288c850a4232549c180ad285e505c0cd941c98a32e0c636821b276620dc3f183dd0bae314405681c898a32e0c636821b276620bc40484fb18c6175c1ee8c8f25563f3c9618c8b0a3232541638c5117ce03a49ff82a326ae417a961cb83191e31b410d93b3106e20b49678c7b0bae318c96193dea59f175c95585250a2a32549678c8aa7eb1f4c419840a98c7171c5c18c6d043613ec64b83dd0f2e4ecc41b87e328523214a158c95270602b4a0b93f50336067c6318c910eaa0ee4a17c09d191e4aac2878c8b058e0434356829b0d1a4972a16c65d08b54e0e5c18c6d07ba50b463d8c8f2556143c645937d270550b628f92aaa85750a46428521255550a65c18c6d0436325c9d988370fc60f742e385dd1922509e0cf81c2a59f03c49674c8f992e323c54753df885613a2647cb8318da086c9d98837105a22641fa92ab138226fc29585270a36148c2eb9331192a31ec6458c85259e1ab496180e1040614142228c8f0856509464885dd27be13a401b8494a84b20b40cf874703ea159c2d65423a5620712a0dc27d23c54fee9248492a77f14ac955d2ab277e044c6368be709f6325c1ed941aa77f325c6368be7277e08a49fd542181a21a62a0fc64d049d4efe9df8c96a83b1e5c27d92b111464fd43b18c630e8a0ee2a0dcf4b23aa093413e905aa77f2e0c10e8b83254e227441c93b318d94ef64408894a71b112428552ab97ce2a3c64b8c6d044a1e5c1ed92ab015a4efc9c58c5101ce322c284938d0ba6172c9de8c84a5572f9c64b8c6d151e08949fd92aa9e473d9478982711e454aae64b8be7151e2e0c05892ab18d9506608287c7112e4a9aa0bd243282b0714a09c7e3106d4fce0738104a5572a3c10c93b3106e1f8c3e483dd27e604149558c5101ce17642e88c8b190a4e746485411a7aa109a95dc0cd25754fb60ce93eca81f06940d38026a7db0f449f6540d82b6061a27ec213068a0b1206fc0df09f9502e301934b0311502621c84fea80f22bc36153fb8f464feaa02c7170f19500e24c86a709f950063a783b70dc31b843c653ff8d4e0ad29fdc3db08124e349fd93fd906e226430153fb89f6171c91d93550b9607dc1158c91160e162464793f98a7a17049fbc77b0afd4d5627d85c70b964d540f353f5833a0f0c0e253b387ba4eca9f9c0e502094fc63c182c4a54f175c3ca8600917b225c45287c71122202407286a3254e22f413b8106a7df06749f6c74907394fae3418298a4ab17a492a53e98f2e4f9e92193e58ec64f8e4518830a7c3050c09b8026a7bf4d4425280f901ea16fc2a28026a7bb22042b947bf8f5a1efa9d1c1ab27454f6e114938ca7b34ddc36153d78c064d2c0c353d58fee211a9e9d24d0c054f4620393cfa6e6061a9e6d24b06a14f2e07484fea7931d542e253c78e1a4f160b18572a78714ac9c653c182d20d3a9dfc0e52717490c9c98104a6eb1f9446d534983421d2c1ce44fb877a325c3ca8c6d04524d241f99391271a20dc2e385d30b9622643e48869190a324430181ab26ea2a3c1f587550b86170424b84a50a7a322c64780e709f61614083843918f60194215848ca6eb0fcc64b83bd18da08a49a4938d0b9632442e98c850b8e27044df822d262e31ec0a39375160d4d2664b9349277e32149c58a8f0a36322c9e085cb19224d4407d82c8a7834e2c547851b1916149c63d93bf190a0ef46368229272220c44518837105a0fcc64b87950b56142416445ab892e129464887470b561d8429786e90bc610ac2af53a1834216ba9c5d3bf190a0fcc64b89c1137e08b41f583fd03524f042e385cb19224e2c9d053c1845a0ef46368229272220cc3e993c100ca043c2f18147160e0e3c1ba817f1cda056410953c181a208b49638c8b0a2a4c4463d53bf992e4d241de89bf0a3e148c2e9850f18f62a3c645937d0bd61ab40788b0707d6142c92e808107fa112493753bd894a3242961c497094a4b0c64853bb82d20d429dcc057255d4aae95581c4a76f4e4c92153b582ba061a9d9c79724854ec60d585c2a75f198422d53ad840604629d5c19f0ba24ea63a385aea74f20b446c53a5815213a29d1c4a50b854e0e583808125911b0633786c0a6931a6464a83bd192e1e4c1f98c6d0452490c41a88a526924e342e385cb192206ac64b879307d61d5436185c30d424e0a9d0d31718f54d261de8c6d192a325c3c98229248620cc3e989c1137e1494295851918f62a3c64580d1045a17ac07892c700ca020403c807d160e0dd41f582cb07fa06a428482130952056495d9349030d4e7e25480aaa73b1294284539b836a1d542e15399888a142c363c7830b011b0636387690d814e5e10d93958f42490a9c9c7c9106d4e463d19242a71f00ec12a52b3a56607129c6c7a3253e490a9c5c5250a2a3254645938981e24d429c3d3770d89) (q (ReplayFast.packedGroup 6 0x9aaa55c3fd07fe3a94a558e46a987119423f94c2a993027414f54c7812602faa62d4991ae9530ea4c8d78a98352646b354bf87fa100434680a9053d52f67399455167952ee0058436a54b19ec24f4ee59686386670c8cb09ce715842c392389c330d7c1b38ce49c2b124c942484f888614e443c884e9c1f17245aa4ac5958a16245324e058ef20ffc3c38e049c1703a40fa4e05871a37f61c287010e7136ee1ff84010cc2018c1354d979b2e36ec774872b1dc936ee397872d1de1365e7348e6f0e5239ca625c621002a09aa3f8c681254907960f28e191c1d07966fe8dbb18960bcc0f28e0f0ab23814321803504961fd44228e150ab238143f88e0f09a2130c6cb8e0b007e07849c047f18fe2130470781e51bfa36ec62582f30c8600d412587f5108a385621284751c293886a08824a9c03016422d4df5812e19ec25041e59bfa36ec1fe8e21295e38046fa82a31b2e07941f754b987a22feaa5bc3fd07fe04d437382f0a96700f421b54b18f8202faa50c4e5086d493e0018005051e493c16d4e219bfa36ec15094b08c9b19341284dfda61637f270ec3fd080252826fecc4b064e312c1958e011c42365ca5c94b31bfa312c3bc87871c3a1cec39583fd180a52dc0a28af2a9730a94a5854b787fe52d660a835f17ed52ce1918c4aa96337d4a57c3fd08024faaa56c1df07d152ae36e82eaa9530f0c63247f18ab238123e0c7c10fe12dee5be8b7b078a2e12a53c3fd07d5528e39480d2a943027414b4df98daa048429c4c4b9896526c6fc4d6384961bcc3f9c8a10fe5312ea508dbb07fa0ffc2008c4b05ee0bec6fe8e01070a06541f481df256a0b22625c3ff0802358c62583fd18b22f6c14393eb1be95286a0f8e2107fa0ffc9b394a31bf20be46fe949da9420e1a70cce190bda38526b1c3ff293a0e140ca8d62a94b1b4c3794d639ac63874a52827d1b755276a4e87790f0e1cf470a8e0f0bda156c70c54a590a65284a4ed49d07fe034c1c383651bf9528e71083ff1c3a528406983870e5637f2a50c7790f0e1ce2a4ed49b1bf20ff41ff949d1b760bdc17d8dfd1c02527e1c2814707d95276a4d8df90ef20ffc3c388531c420be46fe8739070d526e1fe83ff26cd52661ff8401292f015c13154758b1e51d2a4ac3d71165524e1fb87490fd9524640e882ea71708949c54aa790721dba550caa70a5614645504aa7954e146c685548f8a4e145455c548d8a8e160a370c6e50dc1522e068822d03cd1ec63d88422a4bf084c097925ea91306d43aa85c0a817088c03785272815521e07580ed004d06960d381a5290b01ec03b802691ab2354a41d393081552060ce8749073551fe38e8352a8fb1e542e58600a8f7172424c850f243d4fce113851b27e551e63868163066d4fbe1f2828727dd51de2eb81c4a8eb057438485708f571fac3d554738c86109aa38c5cb1a6d51be925802705c20d3a6a3cd470a4a1464686546d8a4a14545e0546b8a322eb2959d2b30bfd51a610e85d7263951761b3815b0e160cda5a8cb5128b9519ea338c430b9a2ddaa33c5cb0bae2dc29b6c66d26d95196a3294670b0e34642e58d20a8cf2ea42eb8d16a8cb16442c28d4b0b96353a5a8c59316a1518e0ba8582a7af088c9eb4adb8b962b6aa30c7472639517e1118186a8bb516c68a85951661516e2c38589166d516611193b496a316442c28b50a8af1c2439854558b2a48e2097c133025e084aa29cb5d0b0e2d4a5e5c5d30baa17245e554518a7a15eaa27d44f0ba6175c569544f968a175456d544d862a4f02a25c79b044616549eb544984420f5c3cb836b080d2afe291850f157d173e3cb87470b9e4f9aa23c3fd0352084a9c6c0f90d5a4e32a22c1a907712b266a2851b1591351e68e85151a8d510e35c80fb0a1551060d3939f81ea4e7a91ac163246950fe1e08287269150f60ec8124a8770bcc9b3912aa86f0e74a1b9242a87308a49c8c28707821d2c0d09391073a50de4128830a86b0274a19c683053550c61149390a7431d2c9d0542fa85e2afc28a8aa8a85f149c28d8d0ca857143c291851f1541501e3f69406a853039c10c851b283149369268104a83b04ec0a58026a80300dc06a53df8a7a15fa9dfd3bf035e0ba29dfc7fd277e0baa9eec68b0539321664281c2a79f175c2e98bbaa77f1b942e0486790ce225a9c1c15d03e94df6169839aa6cf04a4174535582ea160298fc16b0b014c763ca931ca59f107420d85bea5571b7496f526f83e6041a91ac70d066921969ee88649d1306bc1094c97a6ce041a64ac5c304064972648d375038932163f1882a98f71d1c95493a70ec531b601f80d48fc3175c3f04be782d64b525c1c2030b852c1e29e9276951f10944e0c0bf137f1f0c42344fb8f5a20fa069cc9717ce325c95580d31382322c0788c950d5a142c92e85eb259e13ec4df8a8f190a174c28f8e8918f611249be8b07010249ba547c0d31382322c0788c950d5a497424b8b83259e13ec6368229272220dc416822d01a24d440f393551922066c9d449c1970608b495592cf09f627044df85150a1e31ec64280d10b5748d40f393cf0231034e64b8a8f01a607ec2d58c6c81a74aac5c18a8f0a36322c2918c85138226fc9c180d3019631b498f85aba5562e0c64a8227272220c44518837105a1e5428d8c8b0d5a149c63d8523190a4d4492e8c910b96) (ReplayFast.packedGroup 6 0x36a49d6c05908ad1d963ca8764a723020416753638eaa06d41dc532f8f2e4b863a393e69de316542e98731264217fa768c063275d2b6ea36946b174d2b5e56d8ad69d871e943a04eb583ee4eb2562c59515893aae1c8829c8487025426682429d4b522425f4e578efa16f2003c539000e110a723c307054e092a71fc6830d3537c634186969bd30ae4a194de18d0212ea6eec7290ce5376634684bc9bab194c239804f08810796329847303c9370e19c82689b7f1c7ca314dbb88aa117402c84949b6b00d41254c5982420bec16d8c590495364e17994a69b1b4d8c0884d5f805a09c47504ccd87fa0c841f54c59a59a1fba62ac21b282d313609086d50a75204e340869a8fff00b420082711abe0b22304c3c517bd16c641c88cc85eb0c646e88d9305ea18242d88dcb1b8e370c3ff881307263152409cdcb05fa37c43c083fd040a15542ad85c11bd2204c0a3885b07fa0f5c1f18b8a90b733342e68b9490270ffc1c247ff87fa18246e583191b8637446c982f50b6238746df839307fe3164016840104b231322d8cdc318aa371c1928df10da618fc1798dcb0b6200140908de10ffe1bd445f88450222054c6e5839307fa153c6f485d517291ffe3ad854f1bd116c61c986d305b6205440992cd10f61ffc45d86f50eb637a40f0885b25c2376413585990b6214ec6f047e785b6205c3f34d81919a20e42054c4b8f3a102a42dc3fd10b62e541ed8b8a90b70ff41ec83e519811fc61ee8c068c130c646e882f51b8e0c7ca5342f59b8600b41988d930f02081462586090c7e37c470e8dbf05ea15546f0855b0242216c6f485c105b21fc440a8dd910f6166c29d4c4b9b86364c17a8d811be2312c6f08d8d1bb9312e369802d066204846254d81805a0cc42aa8de1024236046ee42f587fa0bcc17a94ad1b9536362a78de90bda3792625cc4b05b136062aa855b1bc237a46f286d5099e11d416c8d5b993e49f2625d2cd11761bcc3968de48633312c6be949b06320c6c6f84c559c3a36fa18ccc4b1afa0c646c9949b1ba2533c6ad94b71bc21b443148c551b7e331442dc4c109ce137c6f48dd9012e19ec2cd853b10b612826add4b71bc21b441798005062a372c6ad884311421bd43ad8de909ce33126bec3fd07fe0c5c9b34319863218e431f8ea08633312c6be863b1de218ec1fe83ff0dba0bac18c8dec9afb0b446e894ab06323a92625cc4b29b135e6007801d01b1359e00a80d89897312c6da8d5f805a09bc0898d8c9ab704442608cc58c3618a434d4c5587fa1004a644c4b84e200b2454c72b0de509ae26f87f08487166c25041e5809e3312016d4d5005a13940f29499256a5362016c1e51abe00b46ea8d5b03ca312c45482a3298100b64548c5504fa00b4121802d1152315431e94d5098207946dd87f5108a09aca6281e484d7530c21242439152315431e824303ca09ac1254d5f83ca52640168d5f03ca312c4548c550c7a53542608dbb29ba109441e92591baa35e46b384df1afa360404b867b09da127a6eac8a904fa31526afc1e511523154a4c827d1ae900b645481e5006a00c40168dd51abe53126eacd5b03c9357e27294d49ab752646ad4cc589da110262ac1e5293207946dd8eb51152090ca6a878107fa1e2c1078205080236340168dd51c7e139427384df04d63a842e1850d1d863aac768848f1abe13b462a8d0919a6331442382290fee4e441254e3f9152090ca6a84e529b537566c68db51baa181c72b4dd59b6a4cbc4548d8d005a090ca6a81e51c8e375471f867b1d8613641358ea104964f546af532f915207941518c4b1c7d395e0f28dbb1d6a013c454824329aa130430294db09b23b44761846d09da025442584409c8f36d44548d8d005a0794723824b04f20bcca658e5705f6527a723c1e51b763ad4a6a84c10fde1fd492c88451abe3a8426c8ed11d8613b404a849e9abf22a401694d50982539421248a983ca526472388a9265e357c0158d929c8f4cbca6888a929aa538c2728dd09bab312c0f248a99c8e535426081e51b760ff41ff840104c60994a4c804b002a188414f932f1bda37546af8dbf1ba211cc2728d93012613646ee8dd909da19ec454884b9096127a997d32f03c9391e0f28e47265e37b2723c1e5265e10040f283ff04ca194431d94d5098236eca4c94dd084a20fc3d68d5f04fe371ca7386bd0ce61c8c7238386a9cf100416554e583ca36ec755c46708f23aaaa71c035005e357aa70c8510fb9537e1b3837917d94cbe1ff840104c6002c1ff8401265e0992a6ec46508fe35e2625c3fd07fe100414c8c4b052d536ea6d863d0c763742a6dcea10c8637b2a6cc4010591535e30b86210d2d53560f283ff08020994a69c6170c421a6aa68d49903c9533e1fe83ff02520bc2a66c15d28ae4ab693681829cef1a049564e47829a0ffc45a838d1b8d35ae380873a84d70ff4179826b1ad6374472382fb07d639da6b5c2f304d635ac6e194cd1b8e52746b58de51b763754a4c8d5f009e00bc6f684650ca6533c41e8555109237842b18442a99b0bcc1fe82f507d6372a6b5c2f31ad60bec17b94cca99f36ec213847d25d55336a4c949f87fa0ffca668e8d293e39baa66c3fd04fa0fac6b84d6b84d6395c13e94991ad552761ff949ca9970ff41ff840104c6005c178862304c909ae1fe83ff08020bac1748623002e)))) (q (q (ReplayFast.packedGroup 6 0x127406184a1017e183c07e821901ce14ec08e811f103237be0df8d8b1cda386c6aac195263520666aa830910321fa26dbc0ad0c8a13a471f4d8f8c8636d269fc00f2609344e34084be809b01347734c8b8a32344a026cd3f1dda156c0264b138bce2a6e27385e494cf183c25045f980a2195c220404d8bf23a8c02684c1282e531476245f99da6013426085f91b6e131c58945f9809a13042f385eb09723b1426285591dd901367738a670bf23a8c02687770f0a1ce42728c8a94cf17e47518a671dce1e143bb873927fe2a6c762804d09b2322e0bc85e928a92a6e53e8eb7009a2a6c776854b1db6158c64584ed1da5322e2f485eb169f16546a14a9b8b36154c76d4a678eee1e1477387391b1e36dc0268179042217a40ff8ed30232040456245f99dce299c01a8def006636dc779863f0eee1e142fc873924fa210c4508a9b1ce21cb472c830319162d3a72cc6f301a61b4c18b8e58a937088ca29c79b0bfe4c8699087329d1f1374a0b4a6794ce01342ca8ee694cf3bcca2986d127fe18fc08888431142211c3e186f10de6299c7474b4f85e601340bc82f9060a2d3a747ceed29361d1c0268e8f1da6085c0cf83e303863b9c3f188d90bee1d8aa4dc04d02f21ddc2f487851dce1ce491c4e8f85e6139c26e8db71d8a025406183e11d1e39060f183f294cf179c2f5859b0ba23b145a9941709be1a0425f8e411b6e023c53380c2a8a74ffc779863f0222210c45085e90bce3b6c20e92c51cb21b4c2a78ee71dda514ca47c5cb0de1514e2ca804ca7ff01343bb85e90f0a179c77387390b2a16246a5534d82ba088c2c48795269a17fa470c37b11c14b8602c92d09917077c7474a7d8bd217ac645404d809a36dc2f392e11dda139c0f085e48f671ecc42145f9a7fe118c75b44f99a66157a026c04d09f2155476d44f989f2156c2ae8ea3006629f47628eed099a17e410685e90f0a17ac2cd814d1dce158c75b933b27fe108c41e8875189a396491e86dd06a20e0496f4c8b80b2122422b404da5c201347764ac989960442026cef314fa3b1404a84f90bf21ddc3c285e70bd605340a585590a9e3a8c76d8ee70e72132c019863f0ac6044475b883d27fe013429985871a3212540408ac91da501362f585e90bf2158c75b933b1c3e08d443a86d114fa3b1420984f90a761ea4025804d25a2363c30b8651032a1fac12a8e71093637bc39683051915356607e82c896b704449ea8db496a7179c2f580a90d1a12fa53ed41709ba29f2533c2a505463a3ca318dee8a6313dc27a930c89f33b9c5ad8a7d09c22d6c53e85e30982299c2e385f91ab21ddc3c28ea328a63bcc5a987390c7e1d1c97387950b0e161456c893924fa067c10e8843114214c437983e30a9e3b6c2b3856503861f7c44387cd0fda13e42d745318bd2179c29886d31db64b1472c54538ab629f29ffc5e90bd6117c23e845700b2363a5adca7d0bf24ffc2ad8b5aa7ff3b9c53e94171d8a156c9ff52e78bd64b9a9ffc5f90eee1e142f593fe969b13fc3b4860094cf179c2f58a67282e3b145ab8b4d09322d129ffc73916a61264973c58716952d4e2f385f90eee1e14773873916a52d6e3bb87851dce1ce47394a6794fa3b4c27382110eee17a40ff87850bd62d3428d85150a32299c59c8b5b02321a4403e8af504a23b9c6f79453048a1ce43808b08a5c33b9c69fc5ed1da529f653e8ed29a6717a42f3949a977f13540884b538b0e2d5256bcad70b9a175c5ab4aef95de172c57a4b4f9cb24b9c6f74b13a82e3b12563c0e927fd2b0e2f485e71a5a172c6994a9b806a4d4c6f745f99a7e3b4ca5b85f894fb2d4c77645f996263b4c9708d3f262236dc5898ed325c234fc2f48b4f0bce3b9c03f92f91bde17b42fc8eed0bc62efc5618a7d158e0a9c9978a9a977f17a42f5851b186602c45df52e18bd617a4a478aa30a36341a589cd3f169e08442f481ff0bce17ac7698b131b6e046403d808100ee3b9c97c84571bde3adc2348d11183a335468b85ed0bee17e415392e0962703f426085e90bd6044c272930b1b1e3a8c6f784790c862c4c026804f1c3e4cec75b4d3f969e08442f481ff0bd6530c69f8d2329823b4c28a8cfd0102123c6c7811926764c2c70f826f1bdd53062f485eb1a463b4c28a941719fa193c76280811bde13b46c78eb704de4cec70f4d3f8bd2179c2f594171d8a530469f85c91dda53142ac8ea2a98b130c76954c39da617a42f594c3155e143c55c54c38bd217ac28d85231a4553062878ed2a70b4e142055369a6d21b12a5bcb5309ce3bb25a9c5ed1dcd2d3e2f48aed0bd2179c5a78b530b962c8c11483db265d4e169c28834a8db08a43d187470b960f5ca4a93afa7c61d826d8c5911dce36242428ecc8713107c1c48db70bd217aca3688531b423654138827d1b3235746d6c057267600e40ca8da5891602221c4cdb11b6e4ebc31d87770f0a36e439c872907120bcc6d69345006a36946ca4dad8bd2179c36686d11b5a527e09585489b4b0c8ca368da08713034c1c48da5060e527a1c4d46d1b420c746ca827104fa0bfc6cc8d5d1b3a06541c454ab8ce61af434a52e782524b9aa4fd3571b29526e20e92c4863b192418e824ea8db09ec13f8d951aba51ae01d92f89b5336a499d8d98a8c71924193824ea82f179c2f593e78d0212da9d7c5e90bd6117c23f84651aba) (ReplayFast.packedGroup 6 0x19543298cb59b7a4cec6eb41bd837a156c2ac804d0eee1e142f58739196a4d5c6e98df31bb6379c31d8033012a132c5648729108e30dc3e180bf0a36377a65acd3305e60c5c1888dd31be6378c6f385f10c7600cc3688a8f88f64d12454c6d1060a22a2299c4cb08f610920dec031009a18f40948559037a14cc188827104fa381c7068d650996025401c81951592055c42381b90f86030a392c2290f46102c94e93308a67013413d82711bfd06f6018863d046604a469982410ab202b410885e9040e179c2f5933b037a02ac13d827d0e4a39847338e651cc635bc20784cb08ca025401c8057084a009c41e8991131214cc4c6472586221dfc103833926ce39041dc41bd8bd617a499d82b92866023c00a826306720b2407e827b006218f47308e651cc6132c2328a8e823b17345d7402b8bce17ac23584ed1a11000608e80010056200c0de84cd0aa601343bb87850e721c945dfc5530bd22efc2cd8cb50bde10ac91c81470b9a2eea65ac48708de361453e8eae977f17a42f38d371a9610ac2c285ee8e4b13342f385eb1dae166c69b8d450856346428a8ecc837b000408e802b100613342a9804d0bd2179c2f88bbf0e521c9476b859b196a06f468a8d2d1a62180a68ac5e70bd634942768d151d6134c62f381bd06aa22543e98d3126b22cfa698c5e7028e06545db8d89037e3a1ca31827d1bcd06f60de8223176e051c59f4d15815a08440ff85e714fa3624766811902022ac265ac59b015a08440ff85e70bd610ac65a8d091a863ac453e8d891d9a04640808aa4996b01346d88a7d1d6211ac7664bbf9dd63b7c2cd85e90bce161c2c88d11085634b22f8c5f10e561ca473545f19dd61cbc73a45ef8bd2179c68c8d1528b617340a38bae8b4317a42f586550ca6383499d8ea8800f183c30580068a6714cc21e87a889eb146c073822727a6041a11ac5e90bd619543298e0726763a4a015c001023a01343bb87850e7200ac74a8ea71d3a1ca427a85a11c0e08d47038e9d041a17a43c285e71a96293c2af8589258a2d547248353032a32d41988e60846b195411a87290c72104c2cd8e9b109e34c4366861b0fd622ec379827105e617ba2d0cea71d3a1ca431c84130bd2179c2f5933b1d26194c2d0859b1d361074962884f1c9234c4366861b04721fac45d86f305e60bfc2f7d38f1ba5168610685e90f0a179c6a58a4f0abe1624962884f16aa188c0ca834f260113d60268ea71d3a1ca46ab87850eee1ce42f485e70bd635dc24382771c0e4cec74984911a1a346468a84f709ea17c42f785a30b4215ac2b4930c80571e1408e87770e720004026863b00662efc41e88491bde00ac39587291cd6396c73882771b1139c673882711bcd39c601c92529cb701342f485eb1c2e4cec2458e3b1c2e3afc7298d891baa350e2768ecc805700cc31d8bbf107e1eb46a1802a9c7717a42f58e1726763ac26f7c04d1bde195432982429bdf0134775847b006618ec5df883d107e1eb442487850eee1ce4015872f1cea157c42786230c3637bc21c8e3b1c464b2c6f9848b1ca6396613e8d909ca700e40ca8e4d80ae022271dc5870f6937be2f485eb1b763ae26a1c63b0c1a195432982430abe00cc2f485e70bd610749628bbf1086228437886f30eb6350c99d8e7d1c96518c17f8dd69a87380c6fd946305fe36f2121c5e90bd6388c99d8eb880571354019863b081e02b42f485e700563b1c7758bbf107a4964121855f083a4b1472d82390fd634c42748d369a6317a42f5849b1a8617342c48bc3028e4b9a427c5e90bce527a121c5e90bce183c3668243293e3b7a015c0330c762efc42188a10056157a39fc12905dd00ae31d85e90bce1074962812b0a921b34314861b0de60bcc127873f05fe00ac729473f8c76379c015c47b2955000608e804d0bd2179c7608eef0c7200040158e9f0e7e3b6420e92c50256395477185490da611ec394861b268a0bcc17f824f1bd51cfe760811d0e7e00ae0268eef0eee1e142a98ed90e723b8c394802b090e11bc6c58a7d1d6500ae2f485eb000a158c759933b14fa386c13b8d8a800b17a42f385eb1a9634546a1842b093234c2000cdb700020014019802b1d3e362c2a98a7d1db23b8c75986d10ac611bc4274db78bd217ac32a86531c364cec7594db58d061a5242ec63d0062092a42cc59b18990476026855d0aaa36d46db8093046e04747718ed91d823a7c20a867b0c7600cc2658111107a211c92b887510b2389472a81210daa14e400487eb0ac6012c32892d11d6521663bf820707220ee49779463054637aa08ec04d0aba15546da8db7023a200e75f85ed1d7504763bf82070cf6047474d859b0486217442c880310f231347248e2507220ee497794630546374a08ec67b099a024c31d8033022220f4423925724b21f0c1218def10a6378c151811d01860ca40dc83ec9c4b1b74094831b05dd37be3bf820707220ee497794630546378a6dbc77f0bd2081c2f58e2f1c6638dc71d8e3d0c7600cc2cd8ac9107a496443a8243189a183c71285370dba04a418d82ef0ac60ee47189463267637041388df69b6b15746db411d806218f441e884724b221d43e187f71b6a09ec138827d1032132c04a80c3017e03f46f78e8b1d06166c08e48199cfe0bec40c411d8dd2313408e88199c1a399472683392479047662684cb012a)) (q (ReplayFast.packedGroup 6 0x126e3eb8311025234cc00087890422179c1628b53093636647098e0d007e055c0f081df1c36380c2cd83070eb6324a24dc04d04e21f5a209c4130bce17ac37a8c93191a22ec24d87ea8faf0c440948d3306aa00ac6ab8001009a17a42f38d951be6378c01f826b1bb6233c42882850d06027414e839f1b9a20ec6de8d1502ae07846f5859b0eb6310c6a68b57055205742c4822303061f5c4034d15832a313613b8d60919f17a42f58d1490a3179c1358ddb1b8219ec11b86391a66378c3688415007e0c4409487eb0fba20f44538851189a077c0ab81951bce358439488cf0ce6374c35e84e50d3131362f3826b1bb600fc188877f040e0ee49b383391b7a09dc6b081950226020c02c8dd7037a377a015cd57000201342f385550056378c6ca826b0aba156c6ed8dd31bd618ec264927d107a1fe443a88591b8a389491e8c4d067236f432a8d2d0efe081ca1a8d110771369e04e829a9a5b48f419c8dbd065e0c6c12082af25e6096c6b0804b032a044c9848e44989b0c6c3f3c6dd0fcd2066341883a8fcf1ddc3c28c4c805701343bb87850fce0bcc01583890ab6206473682f71a5a395240ccd110ab63a2c17d8e55247a0ce41388e1a871300046bb8db280571f9c02680010bce15741c4826b1b4e00ac13d8e651a2209c440c4da785e615543bb87851b4e1d0473382f72556393a6d3c04d1a22155474182fb1c9e48f419c82711c2534460ef8d528057166c000855d07121f9c02685e90bce17ac6d38d1100564cec72f8e8104fa3622740c5ed04e23842015c59b0056158c2f68eac80573b340158eb09cbf17a42f593ac9b4f00fc17985e90bd6122c24a8419267636ec02c86271c8a397c6d381950226020a72fc1df07e5391601f877f041a081c3c281291c4a48f40138351013a06541dc81df02ad369e6d382f7060239126d3ce5f05f6390a6bfc5870b2a2c0a6a5c5631a950e261c48da68fcf0004026827b04e209f43f3803f0aba35fc6b28dff032a044c045808300b2122a6bfc55d007e17a42f5933b1afe35bc08980571a4935fe2ae85e704d60c946bf8d831ce30654089931a9aff17ac2f4933b1ce2044c6bd848f1afe13b46394e718bd617a499d848b1512146c6394e5ba676122a724c2f325bd38d63238043294138be2f385eb013e12fa25cc5e70bd6136c25c4e2988de119474e4d77871215646d347f786d6060c9b984068fcf0e242ae8da68fcb054c06d41618b923542071c1210daa1f9a061c04504a100062f385eb00022d4c3fb94170d02136425f800d02c2030c97c8dc08187179c2f58681097e023ca0b84d909823a3c02687e51bbe3b3c74b946301c63a0442387c301851f962f385eb0d0212fc00692f91d1e37ac2f68de6837f146c61c40c3854a06fc061476f8fca1dba6b4c4fb084935560f381568fef00c4026863d00022d4c2f385eb282e1a0426084d9097e003404780150fee0a8c1538e2f1c6a355442387c31c5206e405e80fd020235a46a18d769c5301345a98e2d1aa635de13d8e289a5b1b74626c74125bd1fde0009417098200c4026863d0fee211c6aa8c4c8fef179c00085eb0d0212fc00e8015011e0034a0b84d909823a3c018804d0f861fdc06180bf10ba09f40dc80fd04f609c41798d2d07e635da6d6c19502ad35de0dc8157032a362c0df8d729a5b17a42f58dff1ade4cec692c48b010d313600085eb282e136402685e904fa09ec1388d771cc236b470348a98252055a2fcc12105b506f627685f881c718ec6aa40018002156407181bd006205820decd57115231340268559037a153c6f18d2d03c6354c2ad8dc91bbe37cc69285f108ee1b449a282f305f20fc41cf8dc49a5b3134454854f1bc601342ac81bd1b9a156c6968df310861b444508e490de60f843784e498e52379a6a1c195010522a62ad82a7054631340268559037a34b44548e9103c6354c13d8e749153210c450804d0ab206f44548d431b63078c6a9c31f07e5350e122854f1d061b4442188a10de61ca474348a9809a15640de854f0eee1e1439d8d431aa63a0c4548e5e9aa7078c1f885f101a60c1417f8e29073e390a6a1c20d0f0a09ec138827d1c52397c6ff8d6f062a015c15c834f04c5313602685590eee1e146ab8dd3054e39e40f1855b1d4e1ce474e8729189a034c18f827b1cc1313617983f2837b18f40de40e3800215640268d4302c2038c0dec63b0c72374c4298ea682c300a401992f91ba5038e0008d430ab2361407184d109963aea071c0011a8636c44238559037a20f46c28843114221d40268d570f86156c207854f0b8e37146f98de31aa6376c11c81210daa313404a85a7001214e406180bf01c6058410c87cd1bce1f7c39481c305fa1bca6f7c683053936c62ac8db11a5a3a542638e969b63350c2ac804d1aaa36166e98d57808a4be26a1c54f0ab6350a6aac4251a8b11ec23b8ecc9a8700c4026863d0ab2350c7638ea7012a132c69688470f8602fc07e827b04e209f473a8e231aaa36426a1c031009a18f40de8d431a5a211c3fb885d05e60c1c17f8e411c89350e026863d046606f42ac8e951d3608d4724841302421b5417f885d0fde4b343f582db0cea19ec1c88e2f118609c47034d318cf61faa696cac90222134475d4d258bd217ac6e98df31bc6376c6e0840f0c7600cc3688ac9046e19ec41e87eb1a2b) (q (ReplayFast.packedGroup 6 0x38a611393c29c13190c7044e238e2e523270fc3d12901386e10d93b29c2f08749534e158bc24e8a709c7a30809384607893069c1b001470f4e09806a1092703ce071c1227cc1e1896a9c130f141ee89489c0f278c50783d11299380e235847720c937fe120823f1bf70fac6fbc3f303520eea6edc04309b64e025adc64316b5375e0a680829b8718c4317869d004e11342c045ab845a16aa6dec71f26a92aee2ef8aba9b6f1c2c19a4d7b8c02219c27f4abb8a7a36a2552cabb154a146c6844aa19af62a826d4c1ab0b812aee29385151575366e039836328bd366603084569af7149c2928515157935de32c84589ae701741094aad8a3e149c28a8aac9abb149c292851f1565355611680ed0425119e6b98d5508ce11cc6ae4d559ae635547ab846b1eb535ce6bb84671ae635726bbcd551ea535ce233848523d535961bf82649abb3574901446788f2119a6b0c46508ee41d2233c47f08ce484a6aec48508da47c26aacd551eca11947ae4d5588ee11847b04d51805a09c41368e6e9a9b081c10286e105dd34b62f580f1042534561108182926317342ff492f925e24c431a488d8e4639cc2ca8b3c8ed7161c3b545db8992166c42c85db111a21da65ac589148d3236358863498870394295924d25a5235e3d188d69793039c28e86a109fd2d6e01a8b5a977f027414e4b53845e2344a428a9b8bce3a22547c22d01a24b1a467c70108511f5e0cf87d690a308740e14807844e146ca3e47d7843a07123b5c79b28ad183644e8839252d17be2f38bab0bae346a015c55d0055152e2e58b448973174c6a6402b848638a4015449b8a32306a221c5ad0ed61f32208c6451b6908ce43f88c4809f191496f80078c521a52002ce17048611bc00280071c0e17a42f580011b32154c25c8e131c1a158c24d8d06800f0014121846f046a1ddc3c2863b0a9600046ab8d991b7a08cc0038e130a9e155470d8739100e17ba003c4110bd2158c50d8a1d084e20f44248875000e110c3f5804b009e1b4436a8d651c4637ec18d8e44800b090c21c80050915035600e800f01a9152e01a8d571b7900163eb8e0d048611bc3bb87850c1a386c2ab8739100e152c42880048faf3a3c3eb489b8b962ec2428c5631c25201e71187291c2d1f5e70d860d8bda384224dc4ed1c21090e1218d57082717a42f58cb48487226c121849a851f185c31086948487397c22f802b051e189c3128621046a17a42f582430c721f5c24d933b14fa016472f8e3b1c0e117c3948d57082636f4306803505fe4d12209c40f0002355c2098dbd007204a47178233006a009c7068427013a20f46988df68faf17a42f386d10da6201c962860c89371f5c24d8dd69077139434d48198672490224dc0010826382413d8e7109351f5e14786170b4300ec128428fa5c20a3c6ab8dd6851f1684306828f04f6126a2d0d2e11c12015c106878505a216841a782688ccf4b3411c87eb05b619d475545a1a5c21682305c0370226021a2d0ce09000239c420942358ca2195432982350b421f5c9708e091aae233c305860d0cce0bfc24d82431ca61f9e2ae848a8c17194432a86530b421f5c11a82f3051e126c30587e704850a3e970828e8b4309f42d04667846a0bdc2d0460d8bd217ac40c460b846a0c142d042358ca6195411a8e3a8c0b181430686670cca4d122d0cd57119d0a3e70480571b8508d632a865310a2201c3c28777051e1ce412187290c16179c0008d570826233c0a9883b046a156425c8db70b42166c5df8bc90bb2354241dc7290c0a183441d48518ca6195414782430e5218143068d57119e154c428428f8aba0a3a44dc27d0fad0a3e11a847b051e1954329849b1aae09ec4674851846a20ee01a8a8e9033392c99d8dfa900f17a42f58e1326763aba3ebc5e90bd635ec99d8d648c171ba432986550eee1e1439c94a31c75126e2f485eb1cc64cec6ff428f873e00ac6ab8001009a194432a8653119e090c209849b009a17a42f5933b1032194c72582ff0bce09ac2d0860d0c161dfc10383bb1c62025c3eb8e7d07260a84147924f24ae1fbc44d47d7863e52b2209c5e90bd636a21cfc001009a17a42f584130caa194c6d4804d082619540158653048619443eb831102521ddc2f487850bd600fc403883b03be055c0ca8739073e382422a92d1002a4c4406e483b86221dfc10383b926ce0ce424d4807809a19543298651100e126e70492d100b21eaa209c04d0fae00ac209849b04e2388a24dc04d0672490431193011cb1104e3eb802b0eee1e1420983392482188c9808739073f0ce4920861b06224d9c2f585e9267634cc3bf82070bce0e7c1dc849b03be20ec54d855e9077139470a449b8002013413e8d5c873f0c4419c9367009a0e7c13e849a900f0ce492086291075104e3eb804d082606543d5449b9b12126c6b947ab84e209f46b2449b860e528a209c7d706220d5424d8d3302522144026863d0002201c3d5841290a3000402682711b311eae0948d330efe081c2f3803f04d6055c0ef83b905de1b34314861b0d3613944288e83082a1eaa428c5e9060e0a844288adf17c61d6c9a647ab8c7a08cc73f8e790cf600d43d54851860e0a845f444138466179c6cd8e37007e1b440ab81e103be38f471683070eb609ac2098e32900f04a400081ff040e1a0ca1a8299053635dc1cf800d1aa9) (ReplayFast.packedGroup 6 0x462235dc6590d751e2610082090156059214fc78b0f121a1c14f94f90142084a0f7cdb703de0e6a059c22701654dfe5468515151102ce05985d526fd3ade28d8cd28b6316c475b52958f22165494a54d586e6165470f53eda9aa4fb21e4c3c907962e8aa8dd40316a1515e2d89456aa3346543949196aa2f4644913872b24492a761148602950f228c3ae4a5b94b62a1c54e837314b92a1e1b5836d14c9296e0698a8706f2296aa8ad42b155a2a7a560c5151581544e78a846d20f12b160bc8ac4a98304ac2af45f98da617e2516d4c11432147c5165511a99a0d8448e550fa30a467c232917caa1b28341af89dc965f149459754f9814a53e2a85c2231ddd54263ce8406a79f4f3c5de83c5171d4f3e92983c3199105869e78d3d279e0582a83c65908b9541636e82ecaa0703c428355018b9a33caa7fc5410afd34ee69d85d71771484690894fda9fa12142358f5ea9fb3da42369216a4233d8c9088473244953ee114821d04462b3a63bcc7d0b9631daa7cc687053d53de7b191ff08fe489267bcdbd16a132f632c8454973f33dc5cf83d1197932960ae815b1949500ea309402877f0efc1ea83d7172953cea7994f58b22161c50e54f39492161451254c18a2a143c50a41c184360f54a6094130381505610d83d5282a5302a78c9f912a20f544da54ef81360264109523980ba116221dc709087648e42b954ed85a648d2a75c0a5042553a609c8026a9cf072c06e54e5883a105c2af54e38016005406e538fa71e337c28a8cd0a9bf27ec28789fea8ab05d4a2a8352a9bb17742de54db8f2216542e985fea9b34fbca6ad24526dd53462e985cb190549d62e6819f24e9533e20e948914a12cbe28c8b2ea8ef177ca3b54cd92460d9c4e554cb9b76122aa64c983130218d2a62c25928f1219e28a843b0c06219c9e554c38a4e4f4227fc0e90a2a13faa60c21b07aa101aa5bc2270a36180a956c15b0e164ab2a5ac36b01a552ae1a7834d02e24abaa51c3c517d52a9e3a48aa69c3f1e542eb8e1ea94352841a94aa78e122a9a071c23901c54d2e9a585fea94308041dd549f807e055aa48c67d0d293b8e11e82410699387e10b85ff112a224c3e992b11dc6060a642ce1f07a20674642548d8cfa1a5a646c6b5191952065b983dd188d51de2a18da8a8c3107420c857aa8b7537ca5a5455848210743738634922b244c48a8634932b264c4ca8634a89b074c06e541785c60d3a060c3610181502e0b48381033130f62c885851879500e34e85808a7f14fc97153ff8a7e15ea9ebc369292929ae10e8a6aa7a705ac9ef53d194f6145453b45fd843a17f444980b925621f5a9e1c0a1053534ae9e1851f0a2a34aa9e1cd050a1e343a9d9d22523fe11949084d9b82b6366a210c42128bd13fe0b184fea6eb1d1c0cf876126ea070a9d1d3a30a1e147c59753a3965a145459d538f8a1e147c66944ff88761c3427f5387903e0cd29c0c59326b31e549eb5355a6aa147c28a8c26a30746548c1846522f54d5660d850f18314d16451935aa64f1dd43c1876ea53f1e8c11085d3253e5122538c50f14e14ab69568730a6431e6c301530981662da2982c2df250d445e891847f222d4bce0ba8352a5df058c2b852eb832a1252973c7750f061ce2970d3270c014b16295851914f54aae02c85069ebb118483848658a4a3d7227fc86509fd4a9e6b0908a9a5b08b4696526d8842061a929c5d707ba3a026b0cd6120d1493e10083529c271e8c94f8e12a49b1c242b952418f3e180a7aec66b1eb938ee71d87cea47f207c19b523d96c60f745fc523983e613fa762d2eb1d89451e789906908fe422a7aec5911eb940de01a81109ec304940bb4f5d8f3e4e1a35dc4450d753d4e09882129de74dcc0bf4eef8b2a1e6c0c3926d0e613bb60ba83509dcf10ec908459785a644f2046c59701193afe2ca8ea29c77207419b4c9182623afa459c21b07ba22ca3b7c6fd0e7107ae0cf8c9126b5072676085c2838f071c0f481c883131dbc71d4185831207ac0c24ee383de070a3f0c7950fc113ee27d927c9db31e7476c4edf86f62c9a76dc05f04d13b6611093d09daf4a441a940c58f360312769c1b507753b3e03192ae99d314546744e9f80be3a7a749c79d04423a4a55ecabd0a1e2aca763c5b10e653b167b491471eb13b060da81ab07e13afe1d082ee9d73164c2ca8d1c9d6f1e4437787309d67003400a80889d5f015c02a83529d571e6c11185950c053aa684682f9206d3a2e7458bf706ae3052753c58715d93a8e579858918793a7e19f82689cff08a473f4e9b8136074406e4e93a8ba52442034e9186c22b82747c3a505393a2e1ad836d17d93a262c88ae69d0f04a41764e83824a055a740d331253a384a73fc7a327fa384a73ec12f0a9103162c893210c05030638587328007031400180c09cf3146c61a4e738b262b92603ce7307ae0efc6034e7397f60f2c60b4e59877251140d880dc9cab016422c4e4f82620bb220ac0150535038e20a80e298b31b5462c48d5844a2352725c58f2999370e38b8dc29b37164c6cd4605806a1812299c0330a6539162e594609c7b164ca054e3b843a51da71bc37d28991f861e587e09c67526491f48e38802238a6a6c1311a9924c610e89309887089c62147d78b9a1f5a718c113280138be3228694959300cc5644e0b87f6382a716c0e92805))))) (q (q (q (ReplayFast.packedGroup 6 0x1f4c68a55bd8e221c3c31a537386ea4dcaaddc6a10a3a1b0aa41c225290556e6384858f0e6556de1c093baab6b1c4c39c55b38e26111496a82090a1556c6112806d2907520c08342d585aa0cd29b9c06d28be4dcc94b524d82ba163c92655ad8f3e56b26c0c79b06da36043b555af888a510aad6c2270a56180a2d4c379252d15c635383fb106620dc41788811c161fb42d485709b2f365c06955ab87fe0e3445a8d511b8d56a689a91a105fe4132ad3c7130b01569660483771845568e22a8cbd2b4319743c6443b8b1610eaacfc143026e100499c8213034e4f82acec23d05894fc69f8835280bb017422b54cd844a490aa1bc799299910ee35087990cd61b1445888b7110210ea082d483020910ee434843aa7fb18ac30e869497bb2f7428253b7a72a4ebe5f08c0907ae30929cad39518ce0f6c63e539587a60f8466e51838d424a92084d3b7021126064c08983004d3b5e043805300b2142a5eec45b00ba4972304cbdd0c122fa2763c059010d33b6763840a83d708641f280b103d532ee1eb8797275e5122046c671011920960ba8dbd24ee3b3c76b480b8f3a08a494b859127f90ad61e082870f421a8c40582b503da07c4a1b480b90162024412882f073a07a49ca402b805601325cdcb9b19760f446765177a30645dc8c08461230d14ce31d8532a82f1c64a0b53ff8e2e4ffa9e5c6a7279551de3a694768a7f1c5c29f4eed8e3e3bb2767c6611d9d388e0b78e229baf05546eb525f8832497a98bc5df262d3bc63c88ef089fb100427e4ebf8d721ab416543659d7e0d941bb8c98a51b467c946904c9d7f32ac1ae8cda9d4f3a9c13d827520253a9e84a826d21d93a8e7518ebf1d4d562eace958b19c956761bb837b163d566e8ca90c504e24122accc79b0bfd565e2bb855eab2b3eec87f82a32091564e874826d2115405613a827b20295646867827120a5563e26a84cf1f75432e86591a304e2413aac6c5770a91562e1ba8b42996b003c00b8088926f562c65a8936ab1716542c3892eab1318d448a85891315561e61385191859561614187fb106554ee605953b16d551561388ff6a427515493b51eba42647ac2379202a42711ec2319212ab07149428f85151a4d56060088019011135de02c8d76aaff118c23d8475242547fe7f9921d099647fa873d08721ce09c4912557d888a36f2abdd0612af33f441519110aaef477c86a827120b955d67cf9025054a3df2ab8d0d32ae2416aab9c46108ee47023f9c7f30ded55c613891d4aadf061c9b98402aadb015caa94feb89923faaab5c2a322153dee7be84c31ef548367b782a5200d3e7e15382a11ed609c47d54f879f0e0a841538f9e9c4300d471050e38c7e49f286dd1e721b609c483150d1a1a2415413891b2a1bf41a486f827124053e3e7c78f7704e23f82837d0e320de09c490653d5813e137c06e4f179e2e4f5413e826f21e10a461488f3eaad3088c9b5465b8cb609929bdd37b2a69327664e8363164d4dae3cf936b0d85559eab2849b89363082ab2c8d71811558e7b48f2504e23c52ab0d1911e7e12148cf55239e7242f413b9172a6f74deca9152a5a54a4e52aafc073030d55765978b34aa6754cc68052a5a6f654c2886c0972549407e5c88c129f0f407c1528f769ed70a9c1508f869e4f3f3482e82a322193be61508ef89e2f3c9c78b82711ed5556e26a8b5aaab33e141378f9aaaab555477a9557854a3c1aa46c6472919555677b82a31e393bde77b82711e0550467c282771edd4f5684c82772029363e6c78643006a5042842c63f2139403e8428277201d3ca61bb836517d93c7e6c793d51c113c16aaa8f1f1e323c1413a8f089e3f3c7c13d826d1e513c7e78f8f42aaab555413f827304f2405aaaad555201209dc828555584fa09bc86655538cb64abaaa8c65b05824aba78fc2711e3d3cce36892f69e3b3ccc1388f1caa9f553c7a88f0b04e23c82aa7d54f20c209dc805554f84de09f486c527fa4fe127aaa6cf3f209a09bc864554b9ec609f48434a318a3e149451855499ec6421c13790e6aa8f33441ba8b2c9e47445c7915545a2f63cf423f91949a17143c685552daa5a09dc13e9006aa5b40ac13790b0a22f445c13b827d2021445e845826f21d13cb688b8f2d1e6611dc7985117a22e1214a965543aa863d447a284771e95550eaa1848508fe46b2aa1d1b308f24752aa0d541172e30241e68cb6a8b7516c5724ce399c614842928cd0aa8355041ec83c317f955065b483c1171954fe28793da9d23516c7488af2a2ef460c23b846b22ed54de3cf9536aa7b30bc2ca8ae8a7b31e7c11193d8aa770f0c1ec8bfe98070f3465c4b9198062dcc1e08b90aa73004400f80dcaa6f14849ec54cd8cd61b125e6d4cd179954ae0cf85cd10a133a6674952b19b133a62928ce8aa6b1e8420555338a3233eaa88c36106f22c3aa66d51106f25332a98c7a10d8554be6548519194554b623c911aaa57146466955298f3e4f62671cce30a3e3362a93c2292a4b1e8c301929d2861548e3d086beaa432bcc2c98c22aa3f12942834c0387b20f0c601551d8192033c925550d83f2082408c456f8e1215ba744c5951d1146aea8684cf098a46aaa86d1cb098646c2a7cc419082e12328c4c747033e17442d64ccf8442086c56c4bcdaa1a24e25c9cbcd078a0f745c94bcd979a0f0c6674db78996) (ReplayFast.packedGroup 6 0x18ec8d345478afe151c31a5257a32a13447e0521d9ee613448244ff3a0a21ca48294ee99dd2130c2658ff29dd348742688fec896712cc92e428d8066024c05f87bd0f86495c423828d0c0e1092770d27f017d3b562c7815d24da4932210c58706f60574210924c9d971ab4a834ebd8e261d02748c0f12bf53a16389857e9ca308742e686009c7355ac82d4e1d8a4217549b54de5a44a09ec8434b4d8a36039c5a64dafac1a56d26c9c2272641361e0b48eda94b3361c038807314b1361e53b806d15cd35f638f92f298b31114afc4bebab5a4cea5e7d30914ed2dee39186728fff1a242da84bc8d1b02a4346829a8247048c3f447f58da2358a228c7152b6d042611283d9016204221e4c3c3272d0cc635684510a15083e1af940c83fb07f4742820f294d092e5bd83bf07922e2a0fec24b1abe15641fe820f07fe4d9c72883311dd20bf41de81fd040a3b843ad8c6518de0e4c1e18e39170a38740f34331849615746af420f805a082c10781fd040a0cc47288d7d062237941368e6886630cc46f2824b0c9e357a198d62906623a143fa802d07fa0ffc2008393179e09645f547f5854258a2198c3271bca07f4102820b041e0c7c7348329066252bc71c824b1abe00b41518daf03be576c089826f1b0d0cc63c387790e7a0ffc0a68e9086331364409424b84964d5c18c824b295e38e4a318e85054a35f47288393005a082c1fe820f03fa08141ff832306610c66125930b1b5d092e3ff8319049636bc19494ac84970c646c994af1c723794151824b2ab63b82125cde5295e38e41518643006a092c3fa88450ffe2b2432296031d790c663ff8de50632394401a86431d0a589c7659629054e0e4c62c854d1da9589e6f283191ca23a143ff80350c8610046d794351c720e4c15096269d973b846f283191ca20bec153955a8fff379476587feac5352bc71c4ecb9dd20c6472882ff295e38e41518eca8fff37943ff8daea95b0ff4a56431987fa0ffc18c82f326cd0c661fe83ff26ce107c18c83151d0a0a9c765cb5b09a23b2a198cbeb066239a2b13c55518b23b527f2cfe508c23f72a02c5e9280958962658422ac470afc95756218af21172b0fc3a105e1391e3208e46abb300e4aec561d84020edaa75c797033e174462a4c97844a039c64b8bc885c71c641a8835305c60e3a059c523016510563c9936e879709941318621082907be1e581ee852f0a5c05094eaac370ddc94b56198e2a1d02b04c5930c05023612c808ca96b0dbc1bd80d2a8b70c441c7492b925624a401353f5a7ea52d45a153f586da0de45804185830a08849fa42d982420b629afcf9509863e4a83fd45b26be41faa2dc4c709a2419a8bcd1b3235a11ac8d44f619ec2084a7dcc62d2c1136de6db8fb71f76130c7dc4db79b6e45ec26391789b6f13446db4d1389a200cc21289bf937e02f2664cd1309d12ffe6648c31078a2ffa664c3db07823322748ce9128b5585ea30857f042604aca4350858c8618f48c047c18c76421205dc03104961f0405d4edf86ee3b7ab0acb5906ea33d2b09c37516b958468de91d109da4722349c62b0c3a1a4aacec23f2b3956b693b92489ea736f47678eec9d431abc3c64dd187fe05b47a98d758e2a0d3a170c2e10695357e6ba8d5f1ba135d66ba802d04ee3a826bad46b1ae94c362ca815d26e537ae0b483ff0f1a4eec1a9837d075e35326c5cd8b1aae37aa93fc9bf084517de2fb930c9ce3213c2af4e6d84e200aa6d9c4c324fe38226c5c04d04f609f41388e6d1b1600140008e711b6554562909514a5471b4429d435b8c8e4a8a0f7c35b05a61d243c886ef03de234c3af41ef903a208c0f7529dab5a4a74a9a560f8e2615eab06c6fd0df218d2959c21d256506be0d981aeac0b58143af560b8e9a1b6c2e155098a7a16fa9f1c76127c65422b04c61f0d35581e0da8755076d581646d88392485580e26e8812abdf1c4c96a54dd8d6a113c28546db88361914af746d7ab8e1b6c36b820b0afd514608984e8a7ff188c313844f2c0506be0d78026896b14f49ff94510afa1dec38d82010d3a18d425a85c4895712aca6e5603991a141428584af0412573431a5601845a4b1a9f2d3e5080d57fe34084bc97071414283877d170557f606884e8a79306d49e4474d8e9a1d4431a55fb8d5a4972afcc0f10a1557de02c95dcabeb00cc08855f385723b3aaf8c67f0d0216f2af7c6810c6921c6438884cabdb1224a5955eb8d921e3242ac86f10a957a63d295b4abcf01642448088abcb00f42448ec6abc7111470855d5807e5752af0c4df013f027c06c55df8da60bfc16b55dd8076022204cc099013e4972aedc4e501b557660958026abaf1c4c97155d583be4f5216cc6d505b14ef603b8198a48349049de8572aa2b1e7c30053418d5a4d04a194e138452384aa15d5152856146c67d55d387fe1c543c648e1843e01b44704dd981523762ae7c0632b9d5746389873aa61302d498455cf8cc21162ae6c71b0b014f761d393dc85d71b841754d638c82358aae5c06d15a11b7e37186df0f19572638b878d0dc6160a922c647086d0e76922839c953f2cb40368a9e908321c442055c78db21b5c3c65457844a1e74a2b840a838b08641f280b10389571611295c387b6490a9b2c13f02a24ce2735c0e926c939a67358e69042557060ae83790f4608a4adfc40b1066)) (q (ReplayFast.packedGroup 6 0x95420b8013083223246928081058e351c6f249f9a66636924e5c32907e5268620b9337134241b2408c63f0da6204416c49b78e2a0d323a1d3370e851ece3d9927c936706a41d94983882e10644bfd3b308c211dc90b47438e86105c20c897f130341b483c8461210d25fe3a1845f04aa006c00980890e8626044bf84171306268613d92089307260c20b841908c24eca4c1c41904f6485a4c0c19504a925fe20b84192a1d217e073885f136e59144cd494f89820efe30e862b0d35092e12583be924744d417f91a090c7178c2af485f81ca03a447785d9136d1d0e01080250036004c4f289808c67144c14d456d88361074841859b211d095620b84191d8a0952185c2df069a0d2c3bd961c84ab0954319856d0e8643b4139826f061642523a1c27d04fe09dc864885f202515b67928f6904e209d478a885f1e7d09563a182551ed209ec99b8f1484ab10647af94f9083a36fc50e8f670ada095479f837d06fe135c4938a2504421e749614743a9f2106420e8dbf143a095499b88630e860df41bf84d7124e2894110815d0f3a56fa3a1d4f910c6106420d918b230a553499a96450e862862431c27925d1217e30e92ca86171874965919e84ab53e412a885f10c626d4185836909ad0c2e20e8255082e0c2c374855f129e248c720905c861709541858923129f144c99a901304ee4252491c9b507ae28a2185c9b509ae0c2c40d8833286123de2e5934c90c73c5442fd4f9136a09144c142558c3a004c12a47e18ef61dc439e469393c236fc52545fb8b8e175c2e596668bb3106420d950289af28443ca85d9129e1f8428989a107f6272c34984d72c82281c2e5885f12fe2834b268a0310c61d7446c8899105a18042fd81e90b5b15942d648638a2626841fd87e113961a4c26b85d9129e590450385cb10be25fc506964d1406051c0a989231366088c9a683032639217e3ca8417083a1fb4469875d0dd2157a26bd1bf09ad1a4e26b8693141617644a78417083659b44ff851b11ee03442f184e889af1a4c50584d72cda537a26bc9fb0d26282c2ec894f09ae5904503841b2cda51ec4ff44d793f6174c3498a0b0a26268493a89f9015a59b44ff8e2d0932218c42f84d693f3105c20c841b23fe595424589f8a4eb17644a785df140d46fe2ec96568d271a4c2e391bf24ea144c4d086a32b6e55a449155b78bb2051c4a746938d7a17644a79641140e172c8df8417083657f434952758832106c28c966aa37f144c4d086a311ee089c295936a8fc3106c20e87492c9117664e585d9141a1e444bf851313420fec20d841d043a175c3f085ff1122226444f94932c91272e28989a10832106c34f86a70a0a27fa3f0c5870b2a280cb2889228bb31f843ca85d9140e272cb2a89f913cb105c20c848a93975934501851313420fec93a815d02c6248c4e58715266a56da3f0c5131342106420d80e501d259ac47b45d98bb2105c20c841b083a4f242ee85bd259e1df4101850d13fe1f84380855e8fc327941e885d70372106420d89b307da1f848df84ed2395176634984190836590c10e879513f6176428989a1083610744ff94df0c0222444498861114638b450393c92c962792b36c4190836590ab35d50313fd144e9fe82c70a255976a34965d12d959a62ef9640aab30d041345411a82209f4aac566791d25904483566589d21a5ab29c62f0c3a105c20e96530abd598e0128417002610742af870102ad598628d852b1475597e4a38dbf12bd59762e68a509df33bf477c8ef4acb716244885659a13640f417c904eac8f1a84a9454698bae172c4b1497f883210743858709139636fc50145138a261e54508451391ee59144ff965913f6144ca3485c7044e25fcb23860092ff23dcb2c89fb016a25fab2cd65928d323dcb2289ff0a3651a2b23c8970f8e4fcaa34c22712fe28443ca96471126228ca34894f2c82281c2e5935b07c2054c4d954698bae51a2b23ce1728fa591ab2cd64513fe23dc28d85c712fe2844a3496578bc6253aa34c2270f2a180444992b1083610741f281c503d651a40cd8a070e8a1712b2ac41d0b22164c2c28a0d1246575c501565382a61c12b28c419083a593e0b5857cac9b1c4ca30564b87a24dbab22c6b92c8959264f287472792281ab23ca072c82253ab22c419083603ec28656438d5a1412b20c1ab259d498607d92609aeb0b7c6ba563f860e40ea99fc715069a4cfca55563d8a424daaa54c5d31d014236115944684970f7412543bf84960efca54430186f60ddc59541d5a32e423418091d6836f003c00681d5036d58ee56f859317c158e62c8859515fd58de26e925ca7db0f449f64841908214b2760cec107524b6ab1ad63106a158ce16f838eac63197438f8e00a56706742ea83cd01724acab17c3c526dd58b632e87131c0135de3568d768cfb19f433f878cac5716540ad836728bd53561f194d4a4271c7c9095629864a0e3ab13d1ab23a646b426a8fc8973f14245f54b9197222e7a73cce7914fd4f160d58756a4db1c340ae926d278904d66be813524ed53fe38994feac071e0c3ba8740896703d425955ada12a1cac84b559f8b2a2bc2aadc22b2b3d52b620080f3014e084aa06c65d0e2611729cbc4d1006610929b3c1df293d4c8601989c0a61342cc39490aea5e71c541a94e7789be39da2a3c419089605bc2a3527f8c7e) (q (ReplayFast.packedGroup 6 0x481c18380310c821fcc7234123812a103420e80330996108c41e884324b22284250849d0c0e183c308843d09ee1bc43d48edd024519de1ea84d68387161420c841d10be025422180330996108c41e884324b221d445084a1093a181c30786770cf2070c8dd84ed239d070e10e85c70ac6159429d8e7b023e070c3ef855b0fda470c3ca86f08887105c20c841d235e158c8d441f383e60cd42e384d7088628dc41086678832106c33395031205199e714966d1489110e10c819f03e6135c2e385890b0a110c46087e9125a2864333890111930204a7c46678f46199c4c447e9ac8a17644768e292cda26aa221c5890fd223042c285890b8e105c20c841b08860384283892d143223244804567883210747e385631f95110e3d183f5043a067c9218419083a20dc41781f50886159c8dd47e98b1208742e380e50fd229044608e292cda29523f4c3f5284a1fa20f9c3350432171c0f984d691df122c49348c9810212320f9c417083207cc52585a50a2a22ee2458a1c8b4b0f743d1821d033e4b820f9c7a307ea08740cf8419083a1624460885f03e623248dd85670b4a1f3445d934e9193110c276934e83e7217c20c841d03e613dc2d291ba91830f741ea893d111305344e241f383e61e8c1fa821d033e22ec9ed47e9906e386a2d6c1f50fd2227c44485ac9177217c20c841d09da13bc27891bb03ea159444f485f8832106c20e91b70ac6471a410c3d913190cd620c841b083a36fca30857d2c9a5944383877b0f06056410082090b8a14345e688bb066a208440e882f118224e45278a3f119225a410b819f1c1626b442f85129193593420c841d0afa082420d94610f06143451f82010ef61714527965112721c1c0ac88bb066a208444c82230bc628cc52b850f28f9230610c8419083a36fcb26965128c215f45e6820908361e0c28682010ef617143178025003600840098595126624b446089110bc6054c495855b05da232448c48c1aca2165420c841d0afa082420d94610f06143449682010ef61714499870702b222ec19a881d105e208410e819f1c16230448b48c98932455c89d83072069230662585129177106420e96512c9a36fc48e859513b921de829910505463f0a42fc8b314ad216620d841d265a20444f693c91485205e3cb84049023086ca1347eb883610749e485df07d9195e317861d0c5618944978a4314961d1c65d421984320bcc1f983bf8bc60efa2c5c79526e908662ad81e30b8e08642c5831f0cae18ac312814d0c3a18bc49785950852292232bc55b03c6171c10c858b029a0c7c18a87eb2c9a106420e8dbf1022195c5e691391f5a1b4401992f70e5244da408d64d083210746df8417179a44b23f5c4170fd6118c234914a8fd7117c20c814d0036105c009914908fa022479a458b804a004c0ab9651137108661de862f004a004c20d841d0b160c54454894305de4f244de85851022067c20b8419083a26d4a7c808111de086442f81c30fbe110c3e685670fd647b2408c3f507f6144c4cd47eb883210747f1881120ed110e44385630ad6110a2c5c0250026162c3f5831f02ae26d40ca94f88fd7162c3f584190cae158c819912f22aa00d43968f328caf008420e90391f62195c89948118162363a2c5c7eb0832106c20e858b08c6454481991531f5e455432186d126862b223f5c417083210748a685632291199e0588c548caf363c13682a3217237a487b456d840e1e3211cc62f0c3a1c12004c00904aa009400982390ada1c8cb29456d864a36b211cc0090e4618bc724823913424cdc010862b083610742b69083211e424c26481210daa166c29d887d10ee205c42b82db1bea0e4414e90268adb0024391862f0c3a1c143a1825500420ca40a9856d054e195c7188ffe8caf054c32b8255003610742ed8dd702263fe232bc2550042106c7188fec8bb700d432185da8adb00d4321841b083a476442c91c884734cdc20b866680134cdc20b88c90ada002411c86570ccf41348be8643006a27e232bc255064a034cb2689b9032a2714b3189192c8223dc4de4239a9ca00262b68239266e0954010840d082e189420c841b083a156c501800920da420c8479079212e048431f88110de60cbc45d93012026195c3f586670cf6409a004c41d0ab6280c2b6823904aa0084315840d082e189420c841b001247bc8fc92052416048432086f311764b3416c82db065e0e44980829d21c2446432b8d308013190c01a841d140615b411c8255004218ac20684170c4a106420d898323de47e4902920b02421bcc45d88c1259a0b6416d832f07224c0414e90e1001244624c1c41d1406260c213883d108e4b344ff4a038daa1b4c91649ff8ada08e412a80210c56103431284190836107497b9223245a486409082d905b60cbc1c89301053a43bc893800980a2025c00449fba5fa135a2b6c743048a15b24fcc417083610748be91992316176c8ce4859a3ba176e2648d8d10b115b699b8743082e106c20e906d2106423c2b6905d07be0f8417e85db212e156c849456da66e232482682f304aa0094009856d032a078c0ab456da66e1074847841b2106379c20b906d0c5e1874010862b03fa424c2b684c910b221dc2af88571bea4b7c81387350e6e1a54a1993dd1d41232699b8ea70036189413482d104aa105c009841913f24cd4b22801b266e) (ReplayFast.packedGroup 6 0x51b440d896306124f24168894b26660b4c4a342198432127426b83d5111202ca10cc2190b0a008420b841d0472157c374833513ca28a21abc90f0bb2290219ac5cd043a162a11cc33504721e8c26b43358042539211cc239029a02ca11cc2190166008420d841d066a4f2496785bd047238940cd87450bae4ccc4e289f513c20b4c0b1870d07360d649c38826866b08642c289e5143d08e6374841b083a4f2496785bd1c4a066c3a2933310a21f7c3f1882311b21d844e289f526fa278210cc1230166008420b841b083a257c2af86e9029a26e410e82191496175c3ca83e326ea290c9e489ed1c4a321499982d313a50866059841d0042105c0a682390abd048e0a380b38246279405941238c5e187431586250b0a164c49740b3943a162449340218042048c4f280b30b12161449340b3843200844f281230166161426b814d015a08a43d18357066a102c41b966d0fc628b42f185dd12a253c43eb8a1e86af0da44da42198042279409180b3015a171c2c28a21029a086447d84d7066a106420d85192a06286219ac5c727b60784a78421998864b4c4d288972c8a1f1c9f98a1883770f74a7540218376105c20c848d043202cc0109292843308640dc96512c9a110a10cc4190166008420b81bb1c6212320ddc1f32ca2593419a89268247135c31586250c3a18bc091892f082e10642064123816602b42e3814d1372048c52481e112be08645254123829a02cc4dc80ad0b8e18bc012841b083a292c1eb8667146e06ec4e9933305de4f2452181e112be048c2d28515143906ee3338a3703760d5c50e85151c2508661eb86ef06da1e7420d841d043650549f1819b033e1d142e28a4282470f7433394f9146e0204a14890281674cdc4a784170832122c0598585043228a42ee8a1f0e8e178c4a8819f0ac253cc2c48927093a08743ca812305a24ccc4e6816307f2171cb3684991432146c3b188fb11b20b1c70589a4887b12048f843f9843210f41fc449d87ba135a21ec0b302460b4421e8499816616142e384170832122c2f185dd1452254424e8a1e887b161420b841908361464295848b1432540c21e43f98166048c16885c7082e106420d85870b12161452989351442178c2ee933314aa259c52689d90f2a08740cf874707f2058c24680811212127424c9660893b169426b443d8f3e16242c385c70832106c472890b2666178c2ee88f1121e23a448383f902c61c3410e8747033e10f448084998a0e1414070869f0b5910f63cf85190d4210f210cc0b30b0a279450a40b3843202ca221c4430b2a178c48844438bc625a210cd6512c9a07cc10c89e5066910f644f88991ca10cd62ca8a248433105c20c88ee83e7164cb28964d0b2224e20ddc667146e53e404089030a360d7470940b38c5e1874315862504320ef419a8a4929e6165449780b303c6257a059ca4b0f22106c20e81f3279217744f68a2f033a02cc0dd41f38b8e07ca19ac12304320ef42e3862f0c3a18ac31284d7066a054c4af814d10b224bc958883126e10cd626b822914960ef416885c713721fac521833505f252540f1883712be1f8ca9543359486292c32b946d26660d5c4e9421989ae0cd4524821912be171c317861d0c5618942ca892f087a28bc2ee81f329e510f610c895f14960f742e386672a7e28da19ac21912be048c2e384d714960b44317861d0c5618941ee8335137210f44e99333125e5124a098858887b0f7420d841d05a60d5c4f688b3279220dc52187e310210cd61ee8701065a0d5442c94131165086609185c70bc6177c5258a2f1486054c4dc84d708360f5c3338a370a1e126470982f720b1048e19a81230432257c2f18a2f1496171c317861d0c5618940a989b9028e24bc26b83d70cce4a7c2878a36881b164c45d421982460864206896d0bc628d2206c123043210f420681c3024608640a3843d804a006c01080132cb6178c2c4892a881b171c0a389590bba258c3a384d704524fa210cc5890432048c206843d02a6110c0a389188887135c1eb8147127910f62c4891112da070e26b83d7029a250a091c1230b0e070a206c85f0ace132c22141c382460cd42e3862f0c3a18ac31294f50b2a24bc0e18a2f0bba07ce521879b1496105c20c848d0102240c0f5898c838708740dc85c7083610742608a4b0bca4f2464289ec837723244814123866a171c20d841d03e6048c521821d279227b46428a4a824707cc10c8419083a161409185670376070c2b18f79060e156c7f441c39efe0c1c2ad8ffc837700843158417083a06ec2b18f7f1fb6363c1ec82a10a260a6c7d241bb804218ac20b84191faa3de46c782a107b218cc7d041238b0a105c20c841b083a070c091840d087a06ec8fb856323d110f620c841b083a41cc2b19080881b106c20e840d0ac64204183855b2441103620c841b20e60c1c2ad920e82471614091855b0ac6105c20c840d20ca47cc18382a700621fd2206c095083200cc2658423107a210c92c88a10942181c307840d20fa0a9c33b8e20881b4bdc1f186f08247161420b8419083a156c091921520ee47b418381bb854e363a091c0950376161410e841d0ad215ac091879507c60f9420680330996363c2119091107a4bdc92c8a66881b025420b841d20d63a6490380310eb2391c6b187ef0c1e496429884a28247105c20e812320d6)))) (q (q (ReplayFast.packedGroup 6 0x51c4ad47318de208ec11e959b047608f4ac946f1847608f4acd827504f64042349c9210b12280233cc0e7290519de215848a8ccf187c31686948caf4324138919e8c835624abb46338cde004a317c2252a6918ae4bd8a0f079e278a312c2a3223d1876a088ef71de91846482802111e518361e294cc8b4b0dd4ad8458381f61ae4ace45698b0626a4010856907d6054c3064583935e172c4d7899f0b061692307c5d1265d18364a089af0ad20fbc01089a9133e160c2e885a5a65e08a44cf4569935e160c4cf94311062228c3d185a51282090411f85d7003615a43a283b48b4b160c4b7823b0c3e18b411e82c9135e1a547dc86c901a2553c08785fb0b4a4d44b1b89a90b96417a2d2c5a505923ee4068801f134e14544d185e30856522c303c1ab199117ee11e85d91f1a09c47e845a58592160c11d823d0b4a416c869811304de3d2a2ecc23d047e0a8c85185c584e244422d2c58312de08ec11f8e390b4916b611492a48b4b160c7e4458baad63f222c1c96f133e0f6c4d7456ba3ca417c17f9142804306d40104569933a25044d7821b07861d249f445678d660b12298c79d2905050e004822f02864f84a4380c70231128e33684a28a2709542148715070913fe10e85d72b3113de10b85d719090b9e17383ba85073ad4032828289e71dfca2344d7876e0ecc3458da6894708a428c86a10025128613b827d202508ceadc823324990e6e2c4839a89330ae41654443a512109220dced12c624eea20cc52b0a4229e220bc7110cc50cd601e808686131e8ca41421987ae2ef2091c3f307650086120823f0eaa0eea00dc5d70ec5004e3d093848013002435e93fc80132794004801b0026135c25084191c220c240108417083612643928a2d0b8e514419a4009894624240048a2109ae106420d81230931002625189090012276410c83090042110c4648a45126a1c340b1945f0f9e1f4c40e883309e60cda251c9e5094513ce12c89ab111e144a251c013003603f4250c0870669127635384fe89330c2401083f884ab1e9439c400980260024010801b13ca09521fcc7a307f10cae38a8ec28013002438a83811d860cd4195939114410cae004838108320c2401084172a1d095604482548613135c114849d09320d5400480210656128449e830906d20d74a9289c513c20f040b48d7513e9128626b8229093a008420c841b07b6549497e85270a2a17ec2eb85cb2a062574b348a388247540c091449d893a008400d801313ca021c12a449d8932127425188c909422472251c49d139a12861ae84d6893b135c004849900421274493933308a20da41149335136a591416f8a1913d20b1c51085192a4a0f14514449d801212641aa88c906d2233c48c4499866a05e400d801313ca0222221d64d001110763ca85fe873b1c2c1b0873083d307a41ce440d844254d2203cf6b241907ce3ca83db03e64cc21fcc60d15390efe28c9646865700843a141238a2a149451d400986562664004832b138a295c1df893d0246008426b879d04420f4c3fb43bf80120cac52b89c50042135c1b682550e8606541e9814707e645ba184c3090a4a29521cdc15d1a290d5e11194da8657002419584d707ae0f6c4b9432b8656135a19ac02104a90cae004862f0c3a1c1401094e50b8e4bf2184c5152cda2902004c14d001108e6353886681670ddc9294009801202cc01085d70f2a08742ff889d1072386c26b41f3a68a224a059c0b302a62442059c0b302a625a2059c22300121e540108419083610740f987cf0fa621fc44a8eab0bfe171c0a980b328d24f2496785bd1706252c100877b12ba524c2c184f3249a257a0f9c419083a08e46df837b02a600844af815d03e6517a11cc37b044600840a9818302b6251a10cc02103e7019412a40098012054c4b6400988361074004819f033a29449e489f48013008449e822314ae1e6c00485c70bfe227441c8891127a048c52b822303e626c42d4851283e70fec3e680e501d20d5a004c00929c9048e20c841d02ba056c34940098042105c20d86e9001224f452b82230f36048c1df964114a207cc2ff85c9146a13a406893fd121e59b4a5b8a408247002452b879b127a088c374802112da048c2e385ff03e7225446381f28247048c28989b10432232c0f9c37b03e508663cd82230042106420d841d113224c452892cf0b7a2e0c0cd82010ef62904705858302ba292a0f9c79b0042106420e81f282471e6c1118021083210741bc812303e71cc43b5870b0d25048e01088cb119a226441c8931080e533c1e189f48167106420e87090e16597a004c55b001202ccb2087950dd2048c2e58a4f1266088c0f9837909ad07ce0108419083a392c9568a431b7e275a091c02113f502ce05983db09ad02ceb2086e90f2a0084317861d0c56189448a899104461d1c2e585ff004b2a1c44940098042106c20e874300120c6c194915d2282175ca3483cf2792252a010c025082e004c20c841b083a00840598dbf28c25934b28877b0b7a07cc2af812302ae0bcc194832b064a597410c8bcd22e245fc827864309ae0f6c710421981665944b26893d0b2a295a091c02101665934b2940b381660084317861d082e1074091855f029a1c120e1c3592989048e09180b30042105c20e82190abe0534374894312da070c26b841b083a08a49eb83691066) (q (ReplayFast.packedGroup 6 0x1b5a3b1c22925390b56556942a82bf057c16a449d8b0a12723afcdff00350b9e0d682e68e8f0dfc6ba47318cba5882198c0f906611906098961e8c5b190c3e0416782ce4ef2170c16d05c10d6e26c835a89671ac4259462b80120abc2b493388bfb17242fe461184463bc22fdc45f298508e62c282388bb30f8c70f45af9c06358220ec3791db1105610b929486670d7c74940c18f3a030215bc4d91d210ad60688fb8856708b411d823d0e623c8c88b810f0566006c18f8a0f00360ef41f58dff294e00840d4877f24f228143208e4485670d5400d83bd0f4608a4a18883310621f4c45182b107d637fca5381a90e8a1dfc93c8213071e0564289817f0dd21d7c49d42b1863e006a144c01b077a0a244cb897b27b6172c4c780210c210a26116801b077a0a244cb82b1286225ea158c569048208f46be897504b200b4318861f0c5a189c4198837105e1f4c41688091cd6261c35680f11d22316424b94c90a3e366c4c28915271249544c7819b0b964ea2144c28900360ef42b4898b12ea09640b1870d12f650c41ae923f10650a2600d83bd056225ec1149431106e22644cb89770512107401085cb131d0ac61c8861100350a260048241047a35f44c586310c3e18b431395890b0e206a0f4c52127b5071e11d823f205217b481341c581e249720d0c9db0b2a246a0c4d431256e0ada0c3c5cd2551006e2b482af059206840c4801b0562061c2b481c703d20a1c0e2866683d3175c4a441c78bae25320e2c2b1034206241598fb9003618ac0c38569286220bc4048823158e4e244f593ef12b5068631581870ad208ec11f81c5050e40747dc839701a206820e2cfb90ad2006c0c485c7055e20740d5948b059106267dc8569030e07a4144828b003607144f181890c560ac411d81c720be0a8c7e791e309ca137c06891d32362472c47984770a3636ca0f4c01b038a278c0c4862b056208fc8878fb9038f17844f78229265d071631581870ad208ec11f8287203a443c7dc84e7034317647ce4189803618ac15881870ad206244a68949050e1d243cb962f03d24fa20c4c189003618ac15881870ad206844f18287033a4fbc415882910461f8c40688d3038a105447a8a09056a0cca0d0c1870ad20ac470d882f101220c4402882327de068441b87e30b5e18ac0c3823b20be0a8c0e345af831217747dc42b581e24d447dc41a18312006c31581870ad2187c3168ac713d60aac34a8fb927121f7a0c4c187056218ac00d81890ad225344b089490e8e0a1ca1f81a1056a20ac414882312ca20b4406882f0b5e2b1c41084971d22256a0c4c01b0c560ac40c38569031228144f7879729b1062600d862b0562061c2b48747033e06244f1828727de20ac41488230fc620b440688d3038a16bc20a88f5092e28247488333958e27f20c4c62b0fe60ac200dc62b0562090411f802107661fac0d48189003627543fa89448567175c159401b83120ac43cb8241047e0ecc1da874503520084315801b0ec6236c41c835d102d006e3cb94311062228c00d82b38b9625820c4c7eb139217ec120823f076606a4a9c80ad129a0ac40108a050ba21fac4e4819b076a1d14315856907f608f42739143221e435c19982b30f2a06222fdc62b030e15a411d823d04b217ec805462b8562061c120823f07b60f9431589b312990ac60c38241047e283c15883c107b227cc4d9896a8563061c2b4823b047e209c12c89df0fd627cc14382b0904f209c4868187047608f411f900b21460a8c7c681132a9d209e2b482af1ab120863cb94cd1c36239a40dc4511329204642b910c8c8308a41118920872f15a415782c8850757e46644187903620442b482af0c62090430f862d047a189c4bd8997127e25dc3cb83c5045250c44198837105e1f4c3fd88090cce0b241168187005a42dc73589871c2203c486983971afa11144ba94c906ba0b4c6cd851f217a25c448a898524aa0e0c06882830ce2264a1cbc3970b8b2a3c7dc439780120064313845b0c6208ec30f862d047a02043204187847608fc0c382b18b8a40720c3c009048208f42b4825912ea35f44c586310476187c31686270566524c383870906a60d344ca815902d20d5415889132b120e5c0c3826f205d20764f985cb13dd206e40881b91c0e265c4bd89771c3606742eb88370fc62142158c56907f6090411e8259056225d46be845113164e0c4894811932e090411f83b3035224fc40883dd12f52046120823f076606a4010897b131e24fc3fac5d10fe7086c99747eb848208f411f83b507661dec92747e982ba1e541bd87091dde517c3ad934a8fbf252405888f28f533a9c94646c58cda1b123b5c6310482187c316823d0c4e35f43b5837d06fe24da3b5c241047a35f4318861f0c5a189c99189b7126d1d0e0b595a68c23054c1f545839f2a51547be45698b0615a4333823d058e08fc35782c5042207ec1018401047608f47918c510e61160e11e85690cce0b1c2c18019047600443a188ff11ea23ac287851504521e8c47e88f9121a0f6c2048831114618442f685cb120a008421584952aee020c0a683ea8c2358bc99786108e8708f411f85690cce1abc16280e1058e160c3a147618f2e57123a1c019047a004429185270a3628ac4c389fd142e1e8c988806501061d8451e8451139e0d743a1476180ca1e8c1bb874391aa) (ReplayFast.packedGroup 6 0x4c2c6c1827d1bbd200e34088029257002c6b344b98bd2179c2cd85630971249e31c863d1be524962e988d690b3354442c4921805a3a341388dca880f101c8518f8d0546402a48fc70d25dd247636595ea92371a3c34882dc9233174c70946ff8dfe1bec16e4917a42624567678dbc9227244c5a58587168d244e2c48b4e922303d4487c0f90de123c6478816f0af924360da875526c60edc34687fd2791242e05894188fef05743fb49099afa1172483c53d0af9241622e848a920701846b941eb8ba207aa480c5d32a2923fe058938a91fb227441c85a891f70d0439048f981f2009a47bc3d927b523d606380cd02c923ce76785092b9d23c62bd8dbd0e2e0bb2220d4e1088123be04d94e691db087470e41438f061dd439d4137826e050a475c5d32c791f2e10f806f0f9650da32cc6592b4116c61b685b129290026004955a91d300246d748e780125762472c0092c19237e004960a8e9b00243a648db80124ffa25ac009096906be00481ae91ab00249b248d380124aea464c009281d230600495bc917700249e648b3801254723c4c0090f1121be00494e890cf0024646485780122d4a2d5c0090b55209e0049484834b00240d247f58012521a3b5c00928dd1c1600493e08de30024a0e469d80124ca2349c00925e118d60048c628c63002446f462780124c5a2d9c009264913ce0049264884f00249254165801205921cbc0090d39009e004802685bb002431a42b79d4609146bf80d2856b1b8c2d98548856300cc21384d5137d02ee04982a301750a262a8857a804315a4157802105910a1e25281c48043004415880210ad20abc14382ca8043006c1de83e7004224fc4cb898f0fea25ea143c01b056a0fba11dc40f272e00cc9bc40238046288c2c38a1a804716442c28a468023006c008831f056100461cb80110ad20abc11d823d00460964143900906ba3c1480b80810de20b2c15b89f6850f0e5c11d823d104e044c78240238022090411e9323056208ec11f802309e6006c1de8569050e271c4ef83e7004225144ea87f51391008e0088241047a4c8c158801b0ad20a2414382a3138e277c1f3802100450a2611e823f051208fc138826d22050ac62b482af00360b2c0e382c8851342c413d90a0838f0ad41f941bb9c5e10a20d0c23d1e09008e4e489450376275200cc569055e090411e8627047e18c2008c0110562008a008c0230ad2071c14381a1003208ec11e80111e0a020c0898827047a08ec1448ea710ae1a4c1ae82dc851315a411d823d209a40243b5825905b9008e0118569055e0a2416442dd923616244e840238022006411e823b1e0a020c2b482af0596008c00882dc838f006411d823f002221bc0418113038e0a2441384f38e0a406a144c569055e219c1658289071d071e00d823b047e071c382831f2035071e008801910de020c0e385c705e6022422f8113034215a400d823f048e209c19088b304b209c4892876b09e61a4a459c241047a08fc85890b32612427c36992f7214a13847dc41c790de044c00d81c7063e209a0e3c23b047e071c812486f847a08fc11d952d1e3a3c1a433c3f30035217e110956e90af15a41578241047a189c11f89b7069652ac100877b077627c41bd891e8e0b08ec11e823f0e090686120823d1afa06841c28011003208f411d8f05010606842b482af00460b2c16ec2b502ad068611e82411afa15a415780190476004416e8f050106044c41382cb10a222d4826900904b20682382d00704ea40aa16ec23d048235f42b482af00360c8416e82ca8c630d2ca5582010ef60eea279c01b077a274448d858925f90b76af4838c856b0064008822d056a13cc04482891f72178c215810f0916054c313801925a2006c31880230c3e0fac3828021288e56342af42b39afa0e32144c2b502260a2415a84f30032004404482b310ae1e9422f86bd01fa006c31882410046007c11e885f063e0fac1c2839100420cbc6be87150a921ce42ae8fb919921304275852d10da21bc966883f10ce0b7412289c30b9626ea16ec23b05ba49f4444863b1f090b76120823b20d640c409086d505b92226019842290cf08ec11e906f1c12108c0198f8290bf178c7dc4857803208b400d8241004608f44db8113021e209c428817710ae511c46783ea90b300b46f682751b8d215e11d823d1b92383413a804c90a31c4c76144f3856a043c116801b10a205141f584f30ebd21460c582b4904f08f411f8827105309ec41542b7847608f4089823f10523a9c234847509020adc415c26d1f360a8c85842b78476187c313907b20e2395415b94b2905308ec413905109024132413c23d047e20862e2881d8546428440dc271220517167c582711f8115b6102856c856b051c00d823b047a3c1415a8fb901a254342e28817863e0e122e2c241047a4bca15ac2b50b8a08f4120823b1e0a0e346be862700321174247842b1f710ad6159801b0ad20fec1208019047608f431382b51e0a0d541c6838f1afa0f9c22d8b511c2253f44fb8a27142e288c50d89e70f3a4a5c3538aa6856b08b400d823b047a189c3d28f0506aa0ad4a868119258e48e440b84670aba0c7c39c877b0ebd205e4fb8925252e20cc3e995a70736286a306c7970c19128e1bb84a2901b0f6c40b47f381e258da3f5c51d192d1f7e01996248f83088cb0446d78bd2))) (q (ReplayFast.packedGroup 6 0x35e01f818b032222a438280d7039617c24c1c0a7097925ee1af8379196125de8f593b292eb1e34a71497387b231ba4b8c5892a6d25be2c9896d8a4e0fe24b5c3ff02d2084a4b4cdf7076923f647e8eaa92cf08b43a94965827205243154963845e03bc1094961abf23b5a255c53d0955257e225848a92bb14f42ee9488833f067c3c983e50ba24d6c9d393608e0b0084454803f0e0a035a4adc62b0589256602f805b0425076e10192bd03b61ac42854951822e084a4a7c039128925361c48724929703ec9834949814a084a4a3c2131192251209ac71f02ea209409a80270fea06c410949038f0619740e284588003000448146598002196248ec00112390bae00082ea928b00047414943800252b233ec0010cf924ee000908c80130004004493780023d8214bc001052d24d60009616926700046f5492d80023742493c0012b9122a600094ee8dbf000436f489b8002571a42dc0012b45213e00095d28fef000493c478d80023552370c0010dc11e16000925e8eef0004a1e47538002511a097c001025d18d6000863489fb000427e473d8002323a2f8c001265517be00092fe8bd7000471945e980021d4a2f3c00124d504960008124824f0004093459b80021e32109c001042513e600086df1cf912e601c8d428827230439e439f8002240c22c4389979624d2002c5631a4500061c480011b160784002438980020e2217cc8392c3508d655f8d290a362ad2108d4b110b908362c38c74840f088c384945283ff1ba439c412b99aa162458e411d8b1231d2026c49516a100ae531858714c900160008b131b150006015839f1aae104c0bc84b90b8e17a4002804d0002157c2158b511dd60c146f340019aae001402682f905e600042098179046a34cc095912b26ce3672026c0051aae08d42e381ff1b9239d42af82ff0b35001611a804d0be2355c25c84c10b8e00140ff8dc91cea398473886cd0d4d00161cf8235009a17c406981531aae104c0bc85c7041a17a408e8e71109e188ca0b8b5104ea001499e8268823b0e7c2098179009a12e42f485e708562d443fb811c83ff12e4215841302f208d4108820d0eee17a40ff82070f0a1d045a88e688827104c015c02b009a09c442d4413809a216c13d8413009a216c31e8235097213047308e75206e210c45084f91c860bfc36985f10de513e62e384f88b3734cc7214413897210ac2098a7d0f0a08d43bb873b10b601342f485f10b36034c0a68b510fee2cda2cdc785046a1ddc39d8553000201342f8859b060a17aa2cdc2350972084410681ff040e398c6d08e671cd2136c2cd8e6488271e1411a87770e76216c209804d1ade3644182872b01a605342f7485b9aae25122f7c2350eee17a43c2874116a236222f5c4b9085638d46dc4413809a09fc6ab804d046a09f46e4439f846a1ddc3c2874085f30be417b8df287272ccc2e58b3884870dbc1b48b1c846b0e4c12b8235048601320abc03902ad08d625c83930bd217ac99d86770469001e30d8006846b17bc11a83931ca6216c026841311520e7c13e889a9153179c63b489b9b220bfc6b645ef91360e4c02681531ca6104c2f7489b897210ac2f485eb1cb60e4a231c92d1671104e23784731b1108d611a8d850c9e251211ac41f0b8e226c738861b0c521a5425c84c10726095c20f85c7113639c430d92cb0826379c2318df30c7e49f441f87ad0d7a013411a8ddc91370e4c42dc25700550e4e1c98d571bce0e4c6ab894287270e4c02647f79d9a121423587f6872739b41c947f78fee362208ec11d1a31213e2e38e710d9a12e42608eeb1d3a1a9c6f345ef8bde173444d47ab8062358a3bfcdb505891bd62c885871a2d0e4e0268e0d04e2355c7068933009a249c6f989371ba60e4c0ef8dcd0eb61dfc02684b90982351493e839f1086371445082fd0de90e4e6ab804d1c1a24cc49b83931b9a213c0ca87aa909f0c7c01f820d0f0a22a41a98384872737cc49d83bd07251dfe36686d1109e378a1c9c5c70abe37343bf82070bce34cc4278dc5076e18a442d8bbf0726370249dc75b1aa6373249bc4b9085638d2499c04d04e200046ca492d8b12164c68b47f79cbe3ac23d5c2570f563132353c63f268640da2d8c2210fed15c611485870e1216c20c4c0e90d4e062225cc937129a12e42f385710a960dd44a34373a7ea339458f837318d115c62b8892d0972179c4a487010eee1e1439c492d929a12e42f3892d158616242a5492d926612e42f3892d26ae24ea446cab70b962ac22b8c4b90d3225344a78153045217a4446879b0e46179c2f59357071e37244a58c29184e30ac574870902ba4dcc53c82c717aa15c494b494b845217a4446879b0bce17ac12292971902320c63f8b010e12057498685711295253e25c85e7128d25360a389369297313c1638a8a929351c469e494799c2172c67349459bce250e2f68dde92830054043493d8d421624a94454b8a962cfa49dc2451bcd24e62c493d8926f12e42f38935926a2ef42e58bb6926b17342eb8d38926712e42f3892fa9a2321a496cc2b0b9630c22cdc5e90bce166c6a548038c8e1a5a25cc92d0bd6179c25c84b71d76133c4018e94925b132426284b91d2e200e323869a8973200c26284cd1b56132474b80430c4218a42f485e7125a35e406c8549002a3b249688ead09723b32496c04d0226) (q (ReplayFast.packedGroup 6 0x24ea27dc4fb0ce533c66298cd11a0a2b1c95b840899cf3e6c4388ff099cb0d9404088b499c311ac77f4917922e41d484384711e25337e85384ed2151335e06480cf1715335621594bc90ab13b429688552219331e11781471561330e1bd8375174132ee64f82d89973404c83c8097210532de82c809720ad32ce2ca949a90e306f42768870996304544e880010e61326e1bd837519b5025e33d809690970fcc1f7830d157d025e04b84ed109606f264bceb318c7109c5284ba384b232825cac58919f92e2e0928026922f544c24184691e1d1ec67f2846908ea3f5203acc63172a2e2c1e78ba2805f00bc3d880748bd31c7c48b85e91049323e1ff82dd14461b84a554c8d81a616545804c8985be0dfc380933e90b71e9439c878710b5321605280269907504477b485b8f4a1ce4af4885a953b1c7c0ba8351061e35f2022c045029a494242dc77b10b50d0e1a183ff14fa0e9454e43b187fe05d438f82130762166a640cd7d2b9e36f263fcb5119ee573c6be434387fe0a6414b868b068531de84a827f1e2931d613282630c2e52ea638cf0510b217bc1324c6b84ba009a5cac3c107b62e525ffcbff19720f3c6734c5598be31541db4c6387b20f941e68cc098bf317c66e83cf196d317e1ed83c1198d31569ca89dd05ca08b406687f50ea531469c783db1a5525ce1f2897287bf0f4c1ef83e11745313e33f869a989b329442f4c4b99fe314c668943919852b5ea7d8ad7163a4cbc59c4b19968a2c640f78b0e8ae333f46828c7119a215c468143679dca0d9ca888b1e86cf0d9c70c4c4394460d3a61eca23278130c60a38c2b829a0fca5edc0a51d1d2f36511835296270fcc58983ee979715042be4bc59b86151c7114a6786a61dec5334bbf977e0fca399c7990e6521be51d83ba8293052443745fd99a22e5c2fe8cd691df00fc4774bbf85be0fba5d5c0eb0d392e0e1fe859b147317a451c4b538f0e082c2c04b4f8282009a5a3d433141252bc0758212967f230439c41b7875216dc0db4b13861a0eea581c69b1c7e1a040554ac989863fba4f8c64513e12b1606388d294fb1a2c53e4ac39d722d642c88b34958304b44d74abf8eaa3b4a2d7c5af254e3d7483d4abd8e62122a558c8a901b92ab644d92de954f1aa450e4a0f802a283a54ec21306870d0c2cd4a878002117253ec3a70531299e1dd83ee94cb12a492e4a638af2140c1094a5d92b2098a52bca230b3529563bd83a3069d294e1bf86ff0e7525ee200859b0e3e25ea528c35106a6293e186838e949b4b9cb0186ff0709292e37f87389493175c9a64a478d5e0abc2b484010f4a23042cd4a4586fa4f02521c5ef04d129061a0859a947f08c41c6833f042523c63fe88f0947b1dec3b78a3b8cfe28e63a782dc946f501438d82dc83e7172c0f94a35965616246784a338bc60fba517c44b0cc528b628d8cde9457191c71f4a29844629724bdc4010cb24afa1b3c97b06ce326a512c65908b1288e38e871905b92886157856908020a4c1d28165042500ae562802a94374ae450d4a1f855e15a435b86b3143b239497346898d12166a50dc52315792866109940502ed285e39a87370b35285634182dc942310ac34c4a0f803a05da506c7291f85281e157856908020a741cb8a0694171ddc0ec81cd13c128261d280a51bdd281e1d28212937326e41094a058a2a2f12501c78d13b915e6030857893e319f434a472b93e21cac8f3872d23bd1cae395872f23c1280623d847723a127fe6af8d7108fe3a32232d1792ae6475423291b893fb0e5c6cc49f79c6a137c0e289f688e711cc7a889fd1e9511ce23991c108da4752239c47313fb11ac2428f4693f702e405a8a6c93f302c45cb447388e646e24fbd5cf08cd27d609e87f493e7459c8b584c322d927c68ba91730e5245ba4f7c67d0d3527b63248db493d7197caac49e9a216131c884434784ae00b4370834713cf19f416e409b81365132264d1ab099246b2456c2691192109c1094841908222b24f2c5151531278e8a389e31e1a121483849e388ee11e478c49dd93c627745cb49e387b60f645d8487190e214b224fd05913be0254263849e93c305dc10944c9a356474c26491c481b3010c27280d893bf4164276905693bb0f9466e4197832e063c45449dba0b6121478549d99d3e4abc3a994e293af534c9574443888606f24eacec30852191446049d39192084a4e8c115021a084a029c0532555273e237846b21cd273606889c6939326cc2c28afe938f1c041f949a78e9a269a4e2ce8b17b62f7c1b080d28bf717ec9e849c3ac72034a2e0c1af0b8126f698f8988936b14944da49bb8e9a16f24dcc12d02ed26d628a8cb28bf717ec28d8c1a936731ac581835f18bd083610680d28147029c05187f69363421c91382ff22b126be37082ec935b0fac0a983ee9317262c28a898b0a4a32224d5c6d1227d26a62dd89a78d1212fa4d2c5bb097d268eac2840a93433adc54a499f933626762938ac093372aac28d8d0e893b30fc6128c3917b212745fc45c38e9a170a4ccc62300ae015400b838507fe51fc42785f1075e0bba106c5910419265e5f48b6101662f7a4cac7f5004e15240648993835e12b40554991848a26224c7c3f32255263625685be931731e428c8c72931330f461185871839261e2eb85cb175526160d88705835a009a2bcc5792859) (ReplayFast.packedGroup 6 0x32646af86cb058e1af407e80112b563c146388ecf04c61dec53e8e110016005402f951b194e1d540688ad713a11d5600a8eb519921e343aa83ee994f130426e80e29933007c1c68c63a9a60b1c1328f04978b32c42494ba391de000449b4ad787520fba493ce9b1d6923be4778eb4803f008400f8927003e01ec695810f0fed25fe64c8cad265e329a4bbc4a91d2110f64bb843d12fe47bc2359208887b55fc234843c924f0ff4a53814507dd1ec65d18c5280ab16bc6c189770f620a8cabf8469222900a649395cd05b9007e08b86cb058e00a411e94991d9e4ee470886170c4217bc627801f09b2122c02a4a519f5a0a8c87a4a33a2063f04151905089f718ec27d49ada96a151c410c36906e22ca22a3c9ad01a506de88d82a31fc101567598cb5134a18d200fc2c70052526408b810f0d964ee42f7805704c608f436481130c2e313c00f8d95007a13a40db82131a8a3b3c03e84c114fa0ef435e80fd19ee360c02a80e3a202462c8c28855232101562f185dd19362b5c5994029821e045c36586c9058e015434786910052038c1ff80211446294448e81710a8e208403e8d95095a4b6c1d182b10699286613890af05463e62410ca5102da08041ff8eb30c6919ee8929001054642522a3cc8f05630c7c1c740e38042044c02a802909b20e34163868d116a325c26e810f022e1b2c36480fd01c601642a3807d056219ec013813f02820fca33dc0a7141e3622158c45f0d221a3c225891b0e2e1b5c5e28b830c5a023c1f781b90561151e071842380b20e5e01c808881c700a40898055058e1a3445a867701c50ac64108f730562413a071c38d0d923acc1cb8b5110424132014c0550d221a3c0878113022e1b2c36482c7003e00a401e80e30042288c63140e380520b9400880e285cb00f4af340e3916a0e3402a8029058e1b2436581170226043c00f943309821af407e839701c6117c66a8a1881c71b243658055058e045c089810f003e0e341cb88b51b222d448c289cf233d00a60108055022613a416386c90d96045c087801f1d221a443478029144629440b8842702ea01f422b8663170628ca014c02900f201f402a82c70d921b2c08b8113021e007c0138d85116a0e3427494331d221a44347848b084611743288c970bc60fcc1f782f305ca0e441fe812f1042411c816901b20a2412c33d863b01c5108e0b785470f0e084a014c113071a0b1c36486cb022e043c02a801f286622d464b84e91b4a01640448029058e1b2436581170226043c02a801f28663a4422b85610982178c1f783fd144a0ea41d182130aee566c6d38423107a21d4410902d1bf2412a6d3c4752501369645a838d22ee36426d0c6910d961b242da891b0e2e2e0a6c8c8b5071a0b1c36486cb022e044c0878055003e50cc35e80fd072e2d4450cd18b230a44046c89190872f0e5c00585b512361c5c473857a8b6b1c6c3314397872e500cae687171235007e348868f001a005400e801f1aea52bc5ed8a7d168e166c5118a19141e1c6c48d40558b6a191c4098055022e16d4323807d0912008403c810f02261b2ca698a2b0d3635d43148d95004e2f2c39095ab0cf92f2e0b78bca9b231c147de45b580aa01f403c810f022e16d41ff80211b2a3644053821302ea1a0434d86450c360074a6980790916117425885490abe36760f185e49b2b0ffc01384271b0a084a6c8ce910b6a015403e8079021e044c08b86cb0d920b1c00f94d31aea4fac1d889049b1742fc82182712301340e13a827b2019324613690f2935b0dec1bb8afc8c0b41fc7bd45b580aa1b2c36494d31b161a0434d861b0b6a378425e8c590e424a2c4d645b58226045c02a8079192222d41c68d8b0d021a6c32288770c6e325c22f810f0d7a364408585b524ae4874394803528e620fc3d68673048a18122dac0a7003a22d468184452b564f9c468853d0e62157c2da891c9b23122c02a4d8dab1e464c2688fbe8b8b17147b94d8b822e015403c8c9129a63ee403e810f02263a446ba80271b0a122c22e816f1b1356ac1094d85919206b41f74d75815623240d883ee99230b1c53e8c909a0705dca5e8e68992f43ec7db82a320851ece31687b299231b2c36482c7268252bc5a38abd0b35015602a841d8c8e52ca02ac039058e3acca1995810226045c03283bd0112016402a8e111bc235d41ff8c9705c617c438f8c9118fe360c20e8ee924124384138906c883b33f46818b2d19a2057420e4d838b5e25dc4bf87b105464462648c315192135d608982c7071a22d46db917718a632846818b2d1ac233420c4c259031135ce357956c9adf34ac4b54d6d822a04344e892551b31358e030816b08b9357eaa28d5f090a11e48c0461f8d561aa43d282c71d9e045c02c8d772a0e01f475e95e91ac6187c00d92131acf0c841c24d638f161bfc09a8a4c9ac309641994d5f9e7611dc7a14139871a0e1c1178139023135661f783f31aab0b7c1dd4d5186a258cc1a9439f9d6a04641cf86210575352e14d80a524aa3aca3dfc63d006219cc3df80bc99cf339c7fb4cf199e233ea6a2c201067e34e26a1c9dd0352317a0b2c42702ca0e3269cc38d045e2972699d00f1e211c162638854827304e402387f4852f08fc03b818f04260a5c05287049a6309c47ba4c979c9a325a695c077034a34964c283ee9a330fac1f9838f031e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15467b8c5f1e4d104e17682a726be3e3a0e7c2ed04e20a9c0e78ff685db41fc3028f76839f09c41538fe109863fc2071c10f0226045c365800f01c6006c0d281e7032a062c0e7874081c71b2c07183ff0e2a076e33e876f0d35038e0a9800f058e534c9dc811301c63acca198407196a1074662810f022e1b2c00d838505da076c32286db0d363a449338e55087a071a0edccb50e761f84ae887872c5a0ed44f081db00aa071e62f87b125f627ca0d0cd432c4e1ec2071d4d3021e045c365800f0036020403c807d1192054c0d083ff0e2a038a0d0c38510a224dc3c38ec280331c5433e8a52801f0684007814d038d003e0d0800f0d1e00644ea8383042b051c1f941a18b9e08540d085cf042a003c348868f00321e94209867b138d1d1e7a091a304fa413a2e7c2150032173c007467b81a208b495a950d1d6a04643c68baa8b9f1a44347801106420fcc4e68461845a04640a8813f00421fd20dbc1b71a1211847f382a32239133e31d8d690ce50cde1f983eb045a06a41fe85f10d39085600c800f042a1a3c4ea92e5119e1d7a10ac113001e1a4434780190f4a1b2410a82e5007a10acac08e4d11822cfc33188e4842b003c348868f00321e9408b810f042a56047598b3f06420fcc1f583850ea605c434e4215821e045c36480190f4a003c16386910d1e130439180fd08be01e403e848b1d9e004419083f307d600846668a1711360e9c2f1838507e606e435e82dd1b2a194404782150cf613ec7ee87bf20d9085619b82151f1e13ec2f69002842b17b410a4337a1be351427d908a842b41bc27d9099054644a2008c7a500222cfa0fcc645199a33ea007c0190f4a0b1c0fc86c9001e4b944278c70801f344400741f98226003e007822f1f722efc00c800f198a534c7dc807b1a5601ec11787a5021e07e421489d50e821b6c34187870f12084a0fcc383031e529c109401f81021252007c01f0c8e00643d287770d92313c4278a2b198a4ad42cd81f9042a10dc00788cf05570bb46fd4215a9a6124c3898a87085208b44e341f980321e9400f8647189e1b24427881683ef19f437f401f8032007c0fc822d07e60fbc3a381f7042a337c3bb94d3058e0994267846725f60cdc2338e1100321e9416383ef29a63ee41558a3d16250aae1de82850d1a33c4791938f080620c440282ab098e134486e8f5504ee47f2267c3370032007c11694d3058e07dc66f8fb907e60c841f787a5147a216c9a08b12803f007c3bb94d3058e4ad43aa8f04866f1ddc36480190f4a4b9442782c718e1007e66f877729a63ee400c87a5058e4ad4a868eb502324b1c3aa8b4701d648e402a8de12b4e286409582291e464e8c00f80e38cfa239439c401f9e460ef41aa8403105e2024419881f0e0e1dec38a8b13194a038c2678cb10bbe25fc00f83370b9e096462b4cdf8eee1252267cf231e2e134c2678f8e950f3ad495a92c7150d26e67dc87a50d92534c4dc400590e200141518f9110aa3e4a002d0a719be0014856487184e221c41518ce71fcd21c688f887122393516684827121560a8c7ca4d09a2460a8c7fb4625898e18923bbc6c929a63ee400c87a513721dda67dcc4f142d32c626984c5099e3f5a653cd85004d26e618f83eb070a28f44274777994e01f403c810f022e1ddc00c46418c8226e23bbccc529a63ee421486450db60ca44e58e3f1aea529c0e687770c69329e00c87a5194e1dec3b78c4e87530ea41f781ab25b1329e653891d294e0c7c6584cc989a21ec2658c0190f4a0ca439d4ca780321e94364884f058e3acca198cb5021e045c66287870e2627843208dfb063e00643d282c71d6650cc66286c9109e045c0878cb50f0e1c4c4f086411bf61c04214801893c317c44f04c3184b239aa522c2df148900666188018977f046407580ed026e2efa64cc6470929310e0b5872112392efe0a483f294fb010c66345fd8016249c00040e38f62314c7358cfa803f33fc2878d088033007c07185fd05620062459c49319ed0066348868f07fe006451188b3188624741d1831507d5006611e824100320d2c1f780d12a1922ce459950c8eab4abc005892712b117f607185fd003e29f41638755149f3b3c24947558c8e1a6c3408e9114560ffc627891d0e3e1c74249845d149e0cf43aa4a7d8bfa191c62780e307fe007c71a843700160034163891d28661c7438f92af16a228622fec0e3003e17f424782b1149d1d561ff800b02e21d52527d4d31f720b1c7678eed1096293c22e80f11d2229f41169601018e03346ca4a7d87e60fbc16f8abf069609aca864a4f87fe002c0b8892706961e345df484ba68250cc00a845c8bfb038c1ff801f077a0b1ca698a4f1c22119c67b8a6706aa32641a0833f255e24740058a7d124e1e3442585fd129a4e3a2fec3f90bf9326679193a3271e08842018831100a326450c80ad055a329c79282711ed1329e250826f21d9286633d84a114323c5264cc2850d1a0aac67884c709a247e2533d4d307fe3c14957800b002a017c49394330f1a29561f983ef14aa3552527c2c701c6007c7678a67149e3c12533d4d3058e0ffc7678d7d08b61154005817126821d56493878d14cd038e64c87550856326400f875509ca543426c838d0d960b1c26088b50d7a03f47828c711d9e1dec53e858116a255840714755803e12541c688b5003e) (ReplayFast.packedGroup 6 0x3c1414b87b103420b1ca698265052e0014007801b05ea50d408687812a9e08bc4ee8c5f11ea1d4a3c0d5431096278a17ac1a1058e534c1328297000a4b24007878883430a5c002800f003606841028781041600b4a5792b5015a38d417a886d18aa09bc6b8486d93fe212e1508f2c8f63191c9424789aa9e314479141a18342043408a800f00361b2ca69838d070a07dc00295e911de054ca7189368343003c00d86cb29a60e341c281f703410ede4f182a7190506860028eb5001e0e141c682c729a6099436587390ef60c440a983b7034107de39a81f6852f001414b820b0f1206640078297295e1e243d887870d961d0445a47b19cba389c1508dc68f133814975855d029a527214bc297000a1b2ca698cc50f62038c32381990d3619fc340867d18863a443c447b1998a534c14b80050d96003c00d80e30c8e1a6c33f86810cfa3a443c48c4314fa04e23c4c22f0e26124c5438d6314f91dbe7da9041054643e214bc005052e318a37fc3b9035a26bc1da4675a21e3f3c151905e852f003c1c2838d000a0b1c00d94d3052e1a0c34d86ff0c8e57a4425848e852f0b1c1c2838d29a6359400286cb01c6191c34d86810cfa3a44389849308ba03b414b8451822a2e8a14bd4d30c8e1a6c3408e9108ba018433f8005001e3ad41dc878d034301d4aa740e3800a125202acce509f1006603d94af052d0016002810f022e1b2c36482c7001e006ca6993b9003225ac0ca93230262209c0d8814d1a990066a698005010206847488e55058e4ee4007811301c6006420e805508a20a1421e89dd19e233944f94451880e1dbc3d88ce51b6d0156a698005010206847488e55058e4ee4007811301c61cec20e807b021e045c00d80548343003c08980e30e76001403d8077021e006c34081c70fed00660028081083a01ec03b80e3021e044c08b82c7001e006ca698cc50e764ee422880191d22395433a875f0f12068442b85e48ebf1a0c4ea41a18036101c3c4876f0342084a33ad4d3000a0204007801b022e043c03b807b198a044c071873b00323a4472a82c72772114420e8055831e0a5c02a821310ae101c2f281a080331a040e386db0426063c21440058032045c071810f000a0ffc4a74625836606c43ab449f87fe109c013821302620d4a002c2c7000a3acca19841d292e003c00c838501c6044c3658625116a127a312ceb328661074a4b801b0e822754b1686810c4913e62038a3304e23dcc80d82a52081001608b807d0032043c071800f0226001427c8944800b01e422f82c7292e003c00c838501c6044c00d80fd1d86214421489d525ca1c3c38886db0cea1a0c7488821281a122c3af8551000a499c72783b8800b1af403a800490433c9c4108fa705423e02410c2a5054e409a3dfc2a313d113e6a5788b5071a367c72e82a51c4d127e64b88b5001e0e3451982c7093e11ec203959b1992171224fd16f1f7a0a9488043b1941e084a00cc0e302261b2c163800f0036534c9dc873b0072127c00c83b1083a3acc044943300b21dbc4ee8413801e33dc79343b1801e006c36594d30226038c39d849f0032043c08b812500720b1c9dc86c900f2009c27c8e910f7e1a0c9f5869b0762191c48241cf839e104a3dfc0ab036606c42f280751e4e1efc7a983111af913e6071800f021e045c089873b024a00e400d8079004e1b2ca69849f198a1b2434086db038e1a6c109864702ea13e23bbc2712af113e62458dbb096213e42f2855e893f038c007811300720b1ca6993b9093e10747598089286601647088de10c491dbe2d78f9f08c91896203805513ba1ec431282ec893f038c0878117001e044c39d812500720b1ca6993b9198a1b2c364801b00f2009c24f88b5071a1dbc19686450aba1b6c34d8db70d06499c5ff8407146609c4820476f80f2331417881b10426278462c876f01561a0c1d6869b0b36191c55e476f8d1a4d8c9f3449f8072043c08b800f0226038c39d8125003601e4013845f058e534c9dc86cb0d921af407e87012bd224dc05381b30362029474885e509f201d42e7845d1e4e191c34d8675000b1ddc3b7886d24b200147ba849f20b500160028d448eef101c03a87768f7f101ca5e87778c4a3dd482d84d320bd18966a282710c4a3f423b7c76f1a8a416a3b7c40710e2277c296475f8aae122a3aac6cb06760cf416f82130cfa24740d787568e770ff4a5780750c0b372c6d182a31c55173e245940d0cfa292a0e3c1af1305038e071810f022e1b2c364800f003633140a992df038e06944b581950fee173c6cb41c78c0a054c16394d32772038c0898117001e006c7598cb52866101c0e395ab0c69071e759838f083a0b1ca6993b90d961b2410081a91a9a06ac1a595ff1d2239540e3460582a60b1ca6993b901c6044c007801b010216ac1c7873b1dda1d5430294b5104118163aa800f058e534c9dc81130ab2122c42584071b763a44040838f08be331496f86bd1466325c302865509f6091490e47558ab2534c2458dbb1d220b1c040838f198a4b7c9dc80d30c0a35fc753473b801e044c00d85ab022e15640a980e301020e3c66292df021e019436586c9116a173c06986051b6e31a462e8b01190e20340ad82211de5181608982c70d021a3434d8a3310ee1ca408545cfa87644ac1fe8ac10ea5071e16388b5071a45dc0e344c3801e)) (q (ReplayFast.packedGroup 6 0x1b2c34780550c0a13647488117021e006435e80fd080e073cabd8821139e12048dc401980b20b9472a93ad1206289431192e324aa04cc312882680231af400782c7000a130402a860500323ad4aa181a109d21a34123957b052e132411784d71d9e1a4434786cb0d92006c20980110e46226c36d865109f5135e13292fb0ca21dbc27d87231a711326163800f003200140d084e90d1a3ad414b8605003604644ac80eb0de2003c00c82c7000a0684274868d00aa550c75a82970c0a29747678959255e1944abd824709821af427d87230825068600780192a86001434784c1058e1af407e84dd01c6553c0d094332786005408c8263255e08bc32884c909ae470483091d5239a3d4427686431081135e31d84fb24fa1c8c41e88b310923d348de96111ba913267a291b304fa41520d0d5432af60486264827d09e1038e767954e8033003c30280050d1e1b2c1638117021e0484708801909d21a3433a84d72772525c2f7803903410066087811700aa0b1c00c949701c650cc052896b1d65038e00c82c727721944a4b800509ba003c090846500aa130435e80fd048e55ec26484fb0e4609ec3b781950825006600284dd001e0484232810f022e0154163801b0d7a03f429d9433014a3acc4b580190ebe3394071409b813642f229dc4652af6101c0e7c271099104860078055000a1a3c36586c9058e1af4767812109d21a343c441219d9e016408781170c0a13743f985dd1caa4eb451292db1a96091c09081751afa0ebc10941219caa01640878117003614ec090807b039e55ea2a3c01b03ce00e4464453baaf64eb492a81cf9402073c41045399caa188c00d85e10eae06a43a980ab007227f202ac00500aa044c988452d835e16fa02ac0050856015227cd05f28363d3a278cefd09df0a8c79544c9a03a3dd482d90570e0a41621f2cf83054a40a21d8c2a705423ea202ac05509290ad61d693ea848f3f1482a82a3220d015616380551d9e122a0d0c62300361a340d08625095a084c96d83450765068621389a50425048631186250b6e009c0d692da82230804055842680ab01f403c8081021e045c22f80050d221a3c163800f00361af407e81a100aa0cbc1ff8a23093e2474047801d0dca1d14109815902ea0ec434693eb09d20eb415a834d09920e3c17984e90982178ca7d8111024241b4841903b211e3e0465d87de82430444090824704923e147bf8f710c76356c16c4249806626fc444424787b20f9451a4121a0ce40c483590df1b9e1b5409082d9102a21ec439853b0a7214b42d3856509de13c42fb4111854e091c1248f8f022220f496684f904e23ecc16c8ffa89f33e5c16c8f8889930dfc2f183df08b325cc1ef8b7d07b62e121d8c05507fe043c08b80050d1e1a44007801b1446247403c807d093e1b9410981a1010202ac26e85ab00ea0f7c1d9833b05be13e44ea854680ab01f403c8081021e0014007801b00aa0814a57873b0b5613740558027027a0e1442c40558102043c08b845f000a1a4434786cb0d920b1c007801b0762116402a43b1821e045c00d877b146e2304672838d09f250cc05283b0834301f403c8081021e045c22f80050d221a3c26086cb0d920b1c007801b0d7a0684302891d0992127c00e86e5042605d43d6868d27d613a41d68b83056a19441a693eb07220cbc86895770f7e58a486d862d24fa20f4966883f20c2212e39484fa907f577c8a28271216d1efe197872309f6476c7e89061228a222412286d5193e0b5a3d6c00f0c0a13240878117000a1a3c348845f0102068448e801b00f201f424f86e5015613743c4c67509af135c41046e58402189437283528c0b52bc30244c9801e117c040801b058e1b2436580050d22045c087868f034211642648ce5071a1dba26bc4070eee17b482d405580aa1326007801b0d960014040868f1bfa275202ac38d00a91166a1993eb003a06c45c18a2f13c1073e203877720c241647ba86550c7609d42999041107e0e343d68b7a8343006c4608a2319ca0e34071d0bd2082026e1389172800b038c0e78e3500860b1ca1a864703420ffc00286cb001e1a6c33f86810cfa3964748809b08b22ffc5278f231e2e131469982a12a5a3cba22cc0e3039e001471a82c7149e003c002954e8137010c04d8bc4839f0b1c0718647039e10dc00694330016001400794d308b1130e1e68b7c839f038c323869b0d060014163800f149e0a5a08ac3c107b22e3a071c1a107fe0014163800f29a6038c08a81cf286a1e042618f05058e3b3c9578e1100be25d4a718e7703a606ac0d484c91895073e002950d1d6a045407194d303420ffc163800f1e0a3b3c9578e1108ce00543c68959286637844ee822f0ede551c17682790f7e3be208ac0e303420014163800f039e50d43c081152a9e130e6a1939518be0b7c26b4115821a045466294d307fe1b2c16383411d3e4abc4ec891d0cfa27449e294e2839f534c0d08005058e003c75a81cf045e25ac07580ed28661166957829685eb0b7c1d941cf800a543475a80e329a606841ff82c705ea073c76792af08ce280a0e7c0e329a60014163800f052e0a149a0868d2866073c00a845908ce33c217ac0051d6a038ca6981a10d960b1c007954f06823b3c9578339002a50cc1d984c307fe076a14bd54f2aaa54b415294108343001416394d304ca) (q (ReplayFast.packedGroup 6 0x299a302c5b709ae357c60c8c250ba611b22fbc1490042045c08785f70bfb01ec6b745f7822601942f081490a760064163800509ae16dc7a9917d23223ef426881208bc3178400c85f70c9e3c141638a4e8bef12542f0c14907fe14ec1798019000a008407e81170226043c040807900fa51ac2f084c10332084c0ba8427073e023c2db904d233e3ef4108c031042117be36486cb0d1e1a446478a230cc517861638019029251ac040853b000a3d4c1cf85b708ae4a322dbc5b7182a0dd457945b786ee0dec572456597ae39ac61b43439e0a21641318a5d0016249a0ccc8c91a49052629d8019000a008416381490c9e06641a180c9066622d421bc4d706cb41348cf827d1e7d0d0e327800500420b1c08b810f292e00f421583431a5617844c487a886870b1ca4b864f000a22d426b928c83330524327853b00320b1c0cc833318ea3c12199c4931d9e3c120ccc64f058e525c01e8199086e053400288b50aca042a0ccc03d058e525c08781130c9e117c040807909123394946800500423a8c21884b500422f2c0138e1114564f9c6ba41498a76006400280210292066424a80c9116a135c6af8f3f233e30246118bef15ce09dc199419986861b240cc4343858e525c0878117000a00842db816700f634ac2f0898903fa2e2c4bb93ad087a0d941a145e1a4aa51ac42c45b7858e525c00288b50686135e744952083330b1ca4b800508be020467281988687042c2d0928c83330084365868f0d2251ac9468ea312be0b7442c815307de1d3ca0241498d9214ec00c800500420d0c24a85b7045e059c0cc825324b6082ca8681491312135c04c8d6c8b6f001445a8d5f184a30246118c191d1252a21a1c3290685135e0028e11087a4d541b284d68b4f2f546058c2f17e235845744343858e525c087853b003200843658cc529a651ac42c81530686169c03d8d2b0fed169e00288b5251a1596744959b1846147c617434387de043c08b80050042117c245808100f201f467283430426498c5c1928b02161794acb8ea28193059c0cc950d019205222a3d04d16b645f229dc019119d00b601685ee8a7303ac07686f089af39fc60440199aa6051c00c8d52893b104c236c72518110ac639c868f0d22230200cc2b10032008433d42b193720ac215ac07315c9006615882b500323acc3d280210d1e1a4459f8321066d0ad600c841d0569115ea6993b8863b0164a69845a856b0ac43d2801906aa0b1c00286c929a607e4af487391c021c54708843d093a4d5460489191831091e48a8d7c803300642158247028e354a123c0190c8e1a6c3408e911c7e313ca6986cb0d920c74123838d07fe166c38f8493056a11721cfc0051d450c76123801900420b1c08b8113021e020403c807d063a0e321a1c1b1194d0c7636486cb0c8e36541a183191ae9091e12380190d920e7c18e43b79d02303c572934d182d0e7e98881f8863b124c32387a50042095459f877b0f0e1a0c34786811d22503415ac00b0bfa249c1168b12848f0064040831f0aba144a103c20715d216246144207840e303c2c48ae4840f50c43d18e131062143c4518c3926de30020e7cea3181e30541038ae482432ba4614815d024106de053802682432ba442f8c0a80ab1aac5534019892a0c7c1f583f3045a06e418e86cb0d92117c1aa800500420b1c35e80fd00ca044c087808100f201f468c8753070a1c8c0ac833f067636541a1884f157e023c6ba874f0032130426e891b0ca20154090814595de217c60b81338b963042090d0eb245e09c4849405580aa17b486f84fb04923fda02ad06f09f6092480140198d960084a698a3c800b355c002401199362c741bb8b36801f48048fd8fde800b003c35e80fd058e001426080550022137c27280d1286a044c3c089dd2a9e3b3c00c812104fa407482d905710aa4162090d1c12222475442a91cc80333d1c7a58f4910aa3caa008c055001e004400c950d024204cc48b82a7028a3f9c7fb846d1e05051613e8ce11e0104ce00d89dd18be4e541168753029e27d2090c0192a1a3ad495a801100aa001436586c9058e003c00d8ecf024213642708e91291601d414b8f050e7a50cc1cf891b002a08bc32c8457056a091c1594121858e3b3c00c92b500220154007829726820e7c11683b713b900660088055000a1a4434786cb058e003c08b810f024213642708e91003204cca5781ce826700f40a2801b036e04cc39d81a0826755d47cf84d708d604ca26bcf79054a40820dbc01b0a8e48ec03b85530aba15f44108b3f16a1006600d80590032151c39d4121800a01540088117028a043c34782c702424d04a578d4b275a10f2090c0550022045c0a28f87024216bc15381b7054211dc7d141459a86277462f939507fa05140a785f101110486087811700220154002868f0d920b1c0078ecf024255d47cf8477026740ac1528f848243350c4ee8c5f03ce511426e87f30a71004602a8005058e003c35e80fd0022136427081331d6a522c09093eb2736553c76784c988e613e4209c9871762173468d4247ab6a15447424121aaf6091c14b8ecf0241091e4ed84f1090a162a099c0050022003c30280550d1e1b2c163801b022e043c01e81a10266073ea1980a50fee3aca0d0c0572772525c72686230bde25ac31281af004e06b43ab4133801e0014008957b0036) (ReplayFast.packedGroup 6 0xf745f1815316dd026e57a83d707ba2b7c0a98acc803303442d540038192026c00c8003008a04da064c09b0032000c16381890241026e139807b0102043c08b80e30032000c0028021058e04d40a483ff02d2569406484650c9e026c9dc86210d96068209ac2730102043c089811701c60064001800500420b1c07e8e5d22da3ed48b9813522ce193c04d8ecf2772525c8b4871d02d225ac2358857034a104c4de846c84e7044c0018019000a038c2db8fb522da0b1c07e9173026a459c32782e50136525c6de839f22dd04d623b84d1006618ec9cb88470f8602fca63809521f21a348b540e381c6000c00c8137119e4d5a090c003003204dc32780052a86302409a8ae706ea04820c4c1351d9e123c3278137826e062483082791ea1062613d827f1e1504de8b9904104fa3ce209ad523026a3d4413990d8826b09fc13a8f2081c700643d28003058e51ac04d93b90e221d0204dc09b2082402c13a90608137026c13d826d21b10066071813500320d5400182c7000a04dc12b8ecf1c2211cc0c44137826a000c09b42d9800a135a071c13500060b1c0714207932e034a020c2c71d9e0e341c78a9d0082081c0b8950d08ba185c94d4207871e0c3c1638ecf071a2a74a3f845d00164be2020c38d058e3b3c01086ad088e4e34103950d02da010404c8026840f3a441c6802105c6246c34086490d3506266118c0917a6306c3ce8e6b256e101209ac1351c2200640018005058e081ca3581891b7a262472995768313525c0c49571063a55da103c1350226006400180050102122c1c6838f0c9e0cbc6de82f3073e477cabb8fcd20ba217419c87ef22824b3416c855323b104d602c82c71d9e045c00c8003000a0084103838f070e4a84040807b07fe55dc09a8988840f51ac10382c71d9e006400180052aee065426b4207a8d60064040838d07fe122403e845f05e601641638ecf021e044c08b8003000a008435e957721a20e7c123871f02ea0c4c24f82131b1e436c053900b20c20bb432a884a831f3d442378f46803300641c0818f26a6000c163800501c6553c7678e1108e606220c7c01907020e0c0c792a1058e525c040810f045e000c0028021124255dcab888570426081c7088189063b120423491c0840f02043d28d772c5a166c39c867d0db21d5c31281db835a209a0c4cc0917a62fbc0c48c1a828b2b9c2c48c1c8243000c163800504ae3b3c708847318362b9c604853b17a502ce5ef8be924a62d8200cc1210032000c01082c71e9a477c07180b304ee0dfc0a290d48243048400c8003058e525ca35957680331e940018021058e006407180b306fe1c5439c8145283e553a0a2c003058e001412b8ecf1c2211cc2a340b38f4a0e1409b8d650c2e18840594137a6a6553a071c4950926193c0714019803204861bf813707fe1c541bf81210f4a1ce408b80210d92226c48d8999072d04de1ff8715254204840878113022e000c0028021058e03f403c807d08be13043d287150e720ffc39186bd0d92226c48d842b0ca2122c767849f21a2023c27d8fd120c200c477041218f4a076a00cc7a500420e1400c86910d1e02ce3808b3e8033000c16394970f4a0014010946b2ae224841c294d303ee57a400c9355063a384202fc6a90d56293200cc079070a1e941aa8003000a0084a35892129a607dcaf482550032173c32388c10d060c4493385ed040d006603e8079021e045c0108e910d02071c49b400381660064010800302424d5c42c8f0500be05a41f983eb026e03b449d412180060ccc05980190242043c11780210bf904861639497000a2714950885900f601dc040810f045e00840cc925513124a32001c0b300060cdc090405f858e098c02f83f307d606a43c6412181664d5c16380190166000c5338343045a0fca001c005066616dc0598019254221640908003021e045c03280b3000a00841f983eb03521d4c0ac817502da0e7c31a8eb30c4e05141db400381660064199812101fa00142608113254216dc16394970b8a0fcc0dc80030f86211c08b885907d606a42f8810f00421b243658aad0b4e362c1728da11415169e93f95f48243006405992a110b2043c089811700ca001419985b700420b1c1f983eb03521d4c2f885a702ea0e7c09089d70b8a566c2688d8b007a191c58184268b4f0fcc1f581a9254221642db94970b4e1714acd84d11b161b243658cc529a62b0420e864713de1dec93183bb1456122a19bc0210cf60fca199c0b3042a006405987a50666586419b454798122f4c5f08ae718360da429dc2211cd64adc2014337a6ae3c1442c87a5058e31c413182650fc2017c760878d138d0cce19980b31d660cda21bc021198a19f432294d305b90cde0108336866700640599357058e0ccc00c88510f4a02cc0108117021e4a8403c88590e821dec387871513aa19043418dfa864f25ac053882682933ca460a835d17ed03267679634816717840a4853b0032008419380b30a8e032432780050b6e10da2a3c021058e045c087803d0bfa393417285ee81670c9c2f0853b003200140108547019216dc26b8d5f1812308c61280b30cf62da22a3c327029214ec0028021022e043c2fe85b70bc200140108149022e043c2fe801928d6130429d82f309ae151a193c5e10292006416383270c9e10745334327829200642fb82c7064e)))) (q (q (ReplayFast.packedGroup 6 0x10400180050f4a017ca7d8ebd028b0a241ba9297106e226409e8145062601cc612929916d105162c6814480bf1e9400182c7000a017c1ba836906ba03b456f8c8915c1017e020885100bd03ae9aa80d103fa522c91d820501d5038e0c4935500ca07f202fc0050006017c03481f7187e0f5c0a98be280d30ef407687250352171ca45814e80bf006402080051d861c4c09040198082001402f85b701c63054572801916ce305c2ca82c7000a2f4400194d509fe0f445248bdf112a2fec607881f260a073ca2e8bec80330014071805f0082305c0028ae5044630543cd8595058e2f4422f8003077a008403495e3181a073c735880f113217fc1ab85c70032302a0e7c25704b23bb45f64069800a2b941118c150f360b1c5e883fb0b2a25f44bc85b70006008460787e90e120194034867b1816174c1ab8611039e225444888990dda1bac3ac82770cca2204404889f1cd64934352844081c7017c02080e303a60a52171cb6d0a1e2daa14ac0050b6e4a5c41788091066231c3e987250f46000c1638289073604f4af180c99ea6032414a8bd9187230c45fc429587ba1d6c1ce8b6283a700142db804100060ef401087250b8e16ac0898153049a0d920a7caf50ba62ba2071c0050b6e0b1c7518f532bc64a5c4178809019216540718adc81932f5c5fb82590ac9017e020800510a2017c5728c0f0b12074c0648b67182e17640a741d386de053e4678bde819321440028c0f0b121e9400183bd00420b1c467874117be4b940858c07288a230414a943280bf0104001800500be074c0a7831d00ca03220e9c37506d2233c56f414f80be010400183bd00421c942e385ab022603264678513283e0d9202fc04110a20322020c00500822b9402f838d06aa074c5b382e3181e1c7c0ba8c17058e00145e88ae5182a000c20a83d111222fec4048d5104ae3b3c735814e85c700145248c16829f384460640ed95ea0f14571404180be010416c80ed0006001416381d306aa091c1c6814f071d091e144833300ca06120e9c05f02cb054c1c7414f9b7a091c767830f064903ae1168065021e084c0d58725030a2bba020c05f01da03ac1c6838f00060b1c0028289029e0594249805f00810596163838d0042045c087807900fa36f41c6817507fe0e3c7678d7d05c61d520a7c24705be165460240eb871a05d41ff838f00060ef4010822d029e03ac2d5810d018e234c2268492829f08b4087807900fa274a09ecb6f07ba30fa075c1652a1a3ad408c878d01d604f40a7802682cb031c06681d302ca2742199c79d0f2e3122076c05f073e0d54163800501364a5c1fc833310661f4c19b8e1129fa03b41cd8c1c866f017c1cf82c71d9e4d4c192433386aa017c04d849306aa017c1cf809b00830b1c7678041064b558c25090ed04de425218ec28906271e8c0c2409b80ca0e7c04d42ed80ae105a144caf507ba2b32139c8091cd5082e11680d1023107f6a4580d11d69017e02f95e90e020e142aa927681db08a43d18aed15ba03b457341a1984a0f745b441338c8e136434d40ed84722baa02fc05f01da0d5400281a1026648446048ae7183a07de94b88330fa60e6a099c35501da017c0d082c7000a10e4767813318122b9415a8c0f044649b47b48f2517da09c41bf93571e2904ce1aa81a102661cd41aa81fd0f4a000c0028021086e1c0433d80b3034b0f5c1ea8b7682670d541fc81a103fa1e9400183bd00420b1c39c885b0e221c3c38a80f11d224d0422d891b0d02005425e936302664f3c28f95408343001403284231c2206246048c0f181a14547734189a52e0fe441987d30312145457594591865062657394591839017e00280ed00be04840d081a50312569c71a950c834b38d495a41a186aa00140768135252e20bc404805f024257a416381a1031238442338dbd18362f4c6188bee83430ffc192838483130b1c7678005026a0484af487130f4a000c01086c90c8a19f421b86d705ba113c380867b2c76093c1eb83d51e462814612405f800a048401082c70846017a09ace731811017eaf495a71b7a082c02f4121828a16142c98aec81db04d43d28021058e048407695e903fa124c0d08494826708b45d140ed824204d400282c709261254767864f2a9203b4323931118161a6c28786811d223032076c121026a07f43d2931101da0dfc38a84370a2503b624a84312622008424981fd0f4a0d5400183bd070a1c0439c8b3f11161a04748940d01da114439285c71d6a16ac2e1894c824304d401082c7026657a40fe812105ca36f402fd49700be16d40c44133821e045c032813506aa000c1de82c7000a07f40998e11034a2b945e88c0f181a088c1fd815d01d2517c3e788090f9a39ac563819b072a0964142821317f62fb419d83b2826701e403287a506aa000c00284391d9606945728c0f04460574936945f17da1f3c3e8837f0e2a213c43f88a30a262f7c3a285730dd2301c3b38c17251604cc3ae41a580ca026e00180050f46061404d41a18896192c0c4837f0bd106263d281f7070904d6163813509261254767864f1e4617b478b8559092904d63d2800503122b942c48e05181e56d409087130269062606487132bd23814090813585ca0a22090d5e90e261e94010895f0916111430f86450dae279a071caeb18622b82064c003000a026c2c48c3f07ae) (q (ReplayFast.packedGroup 6 0x1cf48da474f85e6054c03a873b21b61cf637994a513551cee45f884524fa4342279c12d09e508661ea82188e631b9402c84b9021e045c03e881700060b2c157856906fe1bac24f800305960fac00c829302ea1bb416246eb867e0062299d5771eea41648309055006614ca372c6e505ca0164167810f022e01f4375873105960abc2b4838f071a0a3c0928311004e35f4a6584a90a111cc637586e505960b3c03e8117021e044c1c682e500b20cfc1578569024a009c4a184e90a9e1b52382cdd90a111bb675f95068dd71b9434c433b867604b464282128973016425c44d589aa3faa372c059000612e236cc51518691b5e4ee80ea893f1c5424f41dd83ba074410946d5973e3b3a363c50f186904c6013812d825a04c2354c57709151a2600186988d0b08f419f89468cab1e1c3bc87408c831c5439c462d984619b4610462784be105a08ec11d15fd18965ef837515bd187e06986710cda31e2308c36f06d22b92304c36f06d20d6458546059642146459345fd8d0a1a222fbd55d165e14545a445f1aada57e22f7d2d905b913367ec84cd23e917a695c8ab30a36349a2f2d5832a650a2699093968487090c1448c668bc3213c52145d98f060714a064533938214ca14fc5070a0a510c0fd8209053d173e757838488df1cdc23740298d8e00a229dc53b0d1916d62ea8bb08b6719c43378cf48343068460445ab87fe295a2d3d4fb12261a849b585d519862b622b9c37515e1159638e93b88a9b3b7cb0a42399d66393411c4547ac2633e229dd44324d100160028bed06c62b9228bc77b0ee21ce220cc419185913fe28c8b9a89c741242f6904e85db008404182ed05b9134e36d84e8899713a42a68bea89572ee428c8bb28943191c26c94b2893b2ee43368bba891f567c622446da63611b2237c7350cfa2392236c2e30072020c11c945b1d5d11ae1ec88fe87bf14448c140e387be038a0d2c3d3034904ce340813288cb000ca4844518c2e236a21dc517087511063a884aa836706cc4c644058042246a1eec16f29fd0f160308730805b095c01643b780060b221cfc79926d90e761138b4c872f163cae043958e3e20921abc2291b010d0e771876a866f142476743338666146c694859516750cce52f859515690c765168a96862745f493d918a861f16cc331430ba4ae4602171c00d260504f609e8c0e85b3409c65c9086858f028405287f6856b00344a0420781a6081c2c88be083fb1eec0fe4295860e0bf481e429186d20dbc595428986ea2bfa139c00f243e3fd42659200801f32c4007424786ee0dd45a542399dc622ea0e9cd8d03a6134c7db420596322d0a098c131042507f658f835d161d07de2eb8d0483df05ac98f87870051074e6c6917e831306245d741cf8f2e4f920d4d1df20ba09f47a64189971a2ec40f78b86829f2dfc63383dd18f900963ca80250c01003e00791fb159105160a285850b262cf20a2cb95165904e651b859a81672fa40598bde826b301c30440ed81da2b92071c1a501c503ae5b48c2524a6302206ecd87045e25644b192ae80d326244de877b146d007e06380cd004d00661f9896707d500161ba835d15c1000e00c8005058e007c09a80eb01ba04e460a8bdf06e2000c0348c090ce2467c0ca9353212a0c9417d833922bd04e660a8bdf06e22f445f6838704b2059c13190c8826b001400f8019045e00840758c150b22161c6048c0f0102496c0b5814d0276052c1c387f507fe36f408c844d19ae331a075c005003e0064001809b17be051c071cb6707c6305a04ec96b144624ca034c019058e020424a84930c9e3b3c192401f803e000c002809d00d2069410380dd829a0062064c36906ee034a04ec01f0006001403481a501ba16440d0809d019103765ba83dd1891027600c8003077a001401082c701021254249864f1d9e3c8c78285ed06fa3c5c09c804309c6376c06e85e51d2202741719363011b0f0c3f84069828e006200fc7a50032000c002801f028e0684034808c81932fa4059c3dd16c102360d2808d0166026e1c188ce811b0d541ae87410e2a48f2034c0050006161409e95d700bf1554af4401f8032000c1de82c70102007c249864f28163b3c78283251e460e0c0a3824b0bda243478b93110bc901061ba83f88033001400c805f18122b94020813500d22d9c60b8223058e00145e88003077a1e5494c83e307a2026c44a8bdf17f630343e98e111b363b3c1858bec80d3001402f8ae50446006409a8c09056a0b1c5e880410006305c3ca809b181a38440348ecf182a02343f48bed1dda303a04dc2230a2a08e43e08c0f1122073c13940698f4a001402f8c17003204d460482b515ca010400183bd058e384442884391d9e303c034836306de2fb45ef87151ad501a60ae8223270249b428f8bed18161c541a885e30402522a02fc06929f6006402f82d9000a16dc0208003058e0ccc123814508161c94419882f118e2024064801905b200142db8041058e38447678f050c9e357c3029389093901a604d801900be0b6400285b70082000c19980690442102c41987d301c60ef439283f90b8e03aa071c22d00060b1c00280f11c223b3c7768d1502b2056c3a994a317f1026e00c805f05b200142db8003077a0fe439285c701363844071409b8082001402f85b700320b648cf82c71d9e026c148405f8032) (ReplayFast.packedGroup 6 0xcb40948699051e139426f8631086612546a388f30a0d099600c88cf1e0a1654aea8699051e1394219849511e622cc6a3926104c9098e78280190c4a0cb41ea86831bd20ae4461801505be098a312c0190b26233c782859505e60c5434c84c1093218241ac43d5826e28cc1ea827d1ee60a9480d4611825a0bc21acc87706b2325c31f884311425294528902c8c13154c2158607823a2d422bec5531bb6047436a849316a114ce84e82791ed904ae2aa811d02562d42200cedb0b010d6664b90e310ed0cde19b933a856f233c00c424382aa2d3a015c51b186d00662008243080226b415b83590802006424a84930c9e10cc015851b0a463354222842b167500ae215802a8867465479e827d209100ae001802b14be10cc2878a60856f1004a5a8625080252d400c82b70a27193c24a42b786b2000c2008019056e3c14289811c860f0c1c8b6443380424e3435684450a162f2c24680f50866009a15bc02b056e4d1a289c5530929049e086812689c70bdc18291608973465c17f9048880718242018afd06ba2bea201c37506c6316a200c0190852507c78293fb00321c54761812a86df082c1f9435982560062148d2491db6569a095d3110d3100660958019048726b43124019825600645a893571e0a153c08e417b80062a22095c4290ab6006600c812b09ae14cc312412b803226b409580192ac2270c12286068257006409594b5166e0dc457f412b8972507c00c862516a23c142aa811da4ee49242bd857d0cbe3b6a00cc4b9283e1ba4121829100322f8497283650242309460493af28da04dc2898c1e80330a4412184b9283e00641b28ec30e261c1c97296030f4a213c001811d1e0a091412b812b1e120dbc11483d3080601b40bd8833247e2a4200cc2430972507c1b292e5052212e4a0f8f0506b2091408e86f907ba0b3c12a8499272a0afc09b801902ea0aaa1b7caff0caa4b94b0187411136213c2f0802d0e262c341329249002e2cc415c90452a0a158c816904b05a6152455f8b1686b312e4a0f824309c50a46121956104860a44243848323290a467a184811e79090e25c941f0846090c25c82912c064b941ac82cf0f4a1004761435986b20dbc1b482cf06562c2a148d41f08460a44121442398ee09e413d8f688523108c00182910b262c1457e85250d822c2445c883908110a46a0f858506d20dbc1ac82911616095459183e101de05d400c8136897312e431284290972135c30889c28c4b042c12783648c2309149ab84e28c0f181c243847d20a2193c8c046079e123d0c327847b1e75173e05887d68a6752d4579837115bd144e55d83f289e703bc9e144b9885226b2200c84f0e261002177c12d05dd108e3088624880326cc2c689c883a7074c6c6917a87c704cc28443d59e123ce41538efa87a3219c282433ba8d603aa176cb91097219b498a8cbf07a233e2165c3d519ba0f8c5cb40eb81d60b26200825586760b22076c7c9258103ae07695811d6603ac1c682550e3e05d46de857f00b2239a12ac0eb071e0c7c076808b00060b2c087828f1c02095421e803d0c8e3934232877e84ab03b4075838f02a60d545a88e5304a903ae07580ed0116000c165837f0846022c0018699022e043c0898cb51d665604a2182ed007a191c50f8e4d0efd0bb64a786350bc6181a075c385063e03b4211838501da0d5404580030596510c38082f30e46043c7599581051e1a6498084c102a653ec1768db51bde18dc323843d01d62574209956713ba1cecab88ce921b61bcc37b86cf039d095636b957681d7022c0018db50c8e10f47598def051e4c0408b810f196a27841d580eb0242277412a42eda6021cc452682c484ab1a6426080071b6a37bc31b81b50e76436c2a4873c81d7022c001869909820a3c98082cb2886044c075843d04a903ae17680ea84ab022c001806513ba0954ab8443799b619b466c43d587ae0f545d842ed93022d6c905914f09e63f72173c5210ba6347a12ac5f7189a33a2076c25501da0b9c00182c905da0e343578d3f00421914365889b09aa10dc1a08a230d06159c245803d0c55135635780210d1e1014511825f0cc513366988f8c89732e443368b9288db407465b900a85db1cd4245803d0c96020c17686fb0dba173a176c08300ae34fc31580210d26285c162868b05d9095612a838f0a260b9a1ddc5230a1e2a62139c52300550956299825505ce0b243648d3f077612e401e8647010618ac02b8e3f0589003e007827309aa13321ddc38d00421a443478a2308d909561bf85331a7e008407682e70f4a222c24582552602191c01e88c105921a0c315856685cf14cc16741b787760b9c0db47318c421b9698085668d0b191c24545d984e2478a299c4b909ff10ac34444b981da122a19dc003059503b637284b9000603b41c2871506761cdc4f8433b8dca03b41c284b900fa045c08780030e62006c02c92e705960a3c342849f058a02a419d8509121103b637287010dca0dfc25c807d0e62117c1aa80ec89e71b4c3d540eda5ce4924087800305960b146da8059021e045c92492e700060b2c16286890982145c08980fd00361c8c17280650c6e186c2798125004e023c0548293014a13a42ec8509126e24d42e3873902b215dc3c7874f05e6054ca7d8533203e03b40bf87d31066225420584ff0c0114ce299873b1e3e))) (q (ReplayFast.packedGroup 6 0xf84660468b81aa527a08ac1152a75198e1ac834e8cb72d9c5b9876314d1162e7cf877689871c1413144198832148c2908a7e88f311e432d858a8497092c63084c317bd0b0e16193c287630ec433a465b854e0a847d144799efa4094152905a86e717245ab43078ee611e2181ca5b0a460dca0eac30703aa0c0c182905a8cab122c24a80592631192ea8b864b2a310c1e0ea83072091192e396872f245518fe8208d8f22cd18de1138a6a829305248c54631a34a467439491a28af71aec2bd4625889615ea304d2bf26760b12303c4470d6a14120d3c1a7015517a692e85070d6a116a2a2c5451752162456845e580ae0cd22e6d1d123aa1ca48eb40f98a123b3c07c447b9aba11ea2d8c91124b9169e488850a8aff00e40ca80848afb0cf41d1859a8a2703d428542e987fa0ba223ec02701ea29920ebc55f2982152204ec38f013a0e1a0e5c1d703951086036842088f7144c290923086230c44b0344758bca148468540f98a0e141407c955286a7286c2f4420184020e841a9427384e611d423e847b090e3d5a23ec475240611f47b2456b823a23ea2a7cd1f0a32343a2a2c5930b0a2b52299c6a3113d03d607a88f88a2735749198d0089ef142c07a95fe89e308bc29c8118890711e42bf4475890611d42408f5a87af0f5c2d84267a492099c2d544b984fa3d2a248d05f1e3e46c2242c16b0afe1dcc3bd878302710a5614a856a87073c6c84e8277203103ae1c180ea88ff00cc7be4295852a426c17d916285fb11fc24282fd2c7d12168b082fb212d11fe8f0914105fe417223cc77b0f061e1c09c44778d02260a233d4432492098a22ac37d0675108e131924924c1003e6f0800e88034924245426b85be29143bd83b4848f091c675837b04d5045608a8c0317310f5628d8ba68797089c4854365a7b60d921ddca23277502860508948875b22a4636437186e24bb20d0c9dd03410dc64fd8bce86cb27e454a43638f2e581209ec3ad02790b2e534851b16d9053e165814e804b174c0124111869a0d2c51182090d0204421acc20902210d463cd84f4863b309c28d8a78839704fc0e58001004d0c6e2a28da8863329cc28d8bc2862b411480d90492012025c82342b7936e100a135c2471641094e1dd831c840f36f42004149a31a1ca48c741418cde311209ec68b0ead0376ae782b6809b12e4898404582d636f4ae68268803301140a082c90032094c12a842925ca214c78282b9028e272c09b83b92a82013406e82ce809b04dc03a8ec30e2609ac09b85850279011600c8045009a050400c826b029205340a38553023a0c54106414984aa013415c81410032094c0a48169246e295409b831901c605341034319826e1e044ee414984d601340a080192492051c18c8149131245dc08e814d17c215543fe898e81bb0a3c06e4319803201349248147087a050400c89dd185604da18ac3f301c604da064c0c919b60dc46334141809a0b2400c82530282037433084928283095402682c1059e1b2c0a0404d8032011478240198032233c18c8315009a16dc135864f092a3cfc8cf917d08fe18b218cc019119e0c5402684d7091e4c44a9e8513009a16dc2908432862f414478f9180862b00644678315000601342db8f3f14b2144c13543158032233c02684d704aa1abc36581410b4d00ae0158a80856f3bb422a8d990cba0d42131c6b904c501366ab804c84e753dc1398f6908ee3d62139c48508f24822026c04d04d7108c1b241418042125424986471d9e050499d83190a11098e07d82c483a710ac34d404d9aae0adc0268b511e0a1254218842b09263b3c99d88130a1105f615c8254809b05f402641418926112c9248347250d013602680191e0a04740e98f53250e4c1415c83150281074e15b80190796492424885550a9e119c0e9853306c62cda0e9c2f307aa28cc43b81d3062a1ca41ac404d809a05f678285530239013615b804d00060064782811d0d92125429e826b11e614144598467116a10cc16a84e702a6104c3a34141892a1e0462f8136825309cca5e404d8252006418d8141250e1c042ae804c828304a44298f0500324924380855d0aaa124430341298afa10a40948f051dda193c02641298afa10a400c81290c9e0c5c2784129825214cc2be801902820cb416f82d1026e10a40a992dd0b1205f427b8dbd023a57cc2a982630d32137c24a88f284c7098caab8ef889ef2f1c6a784f7199514ce396872f0a6515f6094842911690f2e15c83ca828305040948f050c9e10a42be43638b2616541b18caa8b4f144c782457d916a3bb402644f1a50e01320a0c129085222d412a825d003208f445a854d077a0c549438b51262205040a981552b16009c27884950966200a278c52129f6244c2d386a107be161c4768b9c8653288c1a6426584aa0b3c07782c484c709e477c82a709e1077e6de82908253355c0ef8f05056e04a400c826309320f5401f81531e0a4f54219849511e617dc45985050a12196a131c1df1e0a0adc00c86471b6a0f540a9857c83bf006418a8f05056e04a413181df0afa12545a89287023a49242a7853d22ee2ccc59b8b3515a2173433691a284c700647828499062a0ca415b812905e628cc43b872916b219bc131869909820d62131c6090d3104ae36a84928253355c00c88cf1e0a04ac00c88cf1e0a1654131803f04ca) (q (ReplayFast.packedGroup 6 0x2dcc49f82490a322db435a86b1143909260018b7304461a7c1248b6f02ba1624b018b7706aa23ac9ac8b6b00ca4c42124c45f00062dcc07e8775127e0f742e18b6b0856179c03e8079022619dcada8a1f0c9a009c7678583011e092486f45e780062dcc2e1931116d5170e34f88eb16ed16ce111869f0a5654a22d3cb5f0d722db225cc00314d21e6c03684f483072da41938527097106062d3856516e61e7c2958a69004631645668b6f044616240ae85ff112a1f4c0c1818106aa13ba2d3c4e308562daa2b2c00314d2149c5b482cb09c62dac2b28003127e122c22285a716ea1d6c34789d48b4f2dbc0018a69044e161cacc856d913a20e4b0d8b6688b3116444845658d5a000c216809918d914e6222848a885b171c356893f28ce12942748c950c0e10b43a644f180ca124a277c0650031138e290852316e612e60018a68894f008c53480e316ce148c48c438b8d52157a121c7130e3e090c1c543ff87fe22d215bc2b7135911ce20885671c5d0bc677682f088b3221c9d0444f8046000c2fb8ce906be26d4a97433d81160062175c59b067a0baa211caa901622eba188c31f06211076610852b14ed106e227858087d33be434982a709dd049e0118126874b1b3c394957a845f322c683417782ee08bc60c40c58eda0312193c32716d10d2e2928bb8864f14945b9424b9da211ca117c521184105de28f8176841b14546a041db8046000c6a385950bed05de2928c2c80c301840bb41c1aa4e2d9a0d6d4811825059e14785c2827b1b8409e859a821b52e460b40c9869615949e040a5814e02942b640b388ce0952056cceb0a3233d2052c5bb0979013e1608a408047051c0278113004502068ea84b920b500be5d685211749008e010802f045e04ec0a587f512d605a402783ff11521bc4558814d049a008c988814b029a05a412a825d035a09cc0d0954e805f013c089802f003101ee07180b2805f008c24a802e80972644106402f9856006c0c6822f009e0b2445486f1009604340a5814d0bce066c3a884c126a60d540118255070e09cc0d08a1f009e02b40a68c2b0036008c0bc800301fa00bcaa792490b4e262c67487a3038100be8d6802f1e95013e1f4801b0a7216cc1f4801b009e053403d83ff064d01ee1d285b302ce0fa400d8459009e14fc2d9807b25f20e94117816b029a0fa433a88dd0036059c378808100060b2412a9255058e250c21182c503b6050c125404f8b6601ec97c83a507d2006c011822f000610744b581db029a02947129333009d0296117801b12d6076c0b3807b07fe2e2c05280a70102106c21480032a0610f40ea80c92a821dbc24d441d829a16cc1d2816707d2006c20e84598c8a156c378818b004608bc00182c904aa0b1c4a187312cc910761f4801b074a059c00185b300f6020437892f9059209543fb841d03b650ec214824a864f0c9c93b40b388b202ca125c98b0c3e092c8ea43e98b660fa4087843585921fda20ec5e90152119a1f4c14d07d10fc613690e4828318b4338814087d33ad4001866703b60fc21d2c1950b650e86472855e84a33b441628263197906b61f483a5035a06c41d08c6b27e101de3bd877113e1008e0a3878f010210743c78435004601ec12840238ab21e3c04084350316154c01192e30ee6008425340238f1e0534278855d000602042148077021e13642f487ab0482008c27147ab8f1e01dc040810f0bd213c42ae8003031608bc1648213029a076c42b87ab000e1cfa3d5c42909c62624106824528ca5962271c42909c6187c4c5922489c710a44d88d472b52138cad6447188e2432a3c7c4f100310fb6a4483ec8d8f0b2410941dd85920772278c147032a354c00d814b0d8e10ac278818d045e1d461648ab08d8f354c0ca801b1c6a13c20e0cce903822b6a14ed48925ea0a743a885bc886f0fe421b45b3845e04663638118886f16cc21b46c781de09522a0d5870a421b1a243c4e108390e560cc8212864f020403d822f0a821fd44139255064e06c494883950a123202238d09904da43c20edc1b103b5063e0c7848708e24702253d2e32c9e120c38d8e5500b2129c481478daa022e822c5c2290b151e26945833d2c0d1e06549825915091dfe3ca86028ef3142412a4777a57e09520dfc1bf15051dae6de88f08b17089c51441cf87b6073a174c2e9135d1126975833b092904e61648138880f162c20340178016005c22447558eaa0eea3b3c587155d17562eb85d5156d1d7e53785d314e9198e38a86628ebb053432a45c9925e53442e48c928eb74bac32a47578eae22320eac64b03aa034a3acc50f15191d5e2e985c915951d561a38c3c858f0b1c37845d9a1ae176482f47538a36161c691443384ea422a13cc43304f23d9413d8f1284f309fc13c908a88eb560c23a474f80061a5a313c6b70c4d0f1e1e38c068e8f032ca2046258e36189218dc5df06351a1e3cb95c285871a1c1614741814e26a239ec23f142901a603484d68e771ba43d94739847a22b214dca0705351cde22f89f6864f08bc1934705844625c21a3c241068d14a629487ca8df7191446f46f799aa2d42379c78714c51b3e3678fd28dbb1ae436bc44908f91b3e88982a320c51aee397872d200a0a9c84e46759d0e44aa224c4490a250f969628e7887630ec41f286748d27555c78541e79192079a1e3c3d3078e) (ReplayFast.packedGroup 6 0x8403c8117021e0d54496802704aa097c0018499022655440d884fd015606dc43786fd0fc10efe11183be8a3b233c2014395a93208f40898117021e000c717828f0d024c041ac83948a1b0a3c9dc44f78046000cac5854d0a22091a271c79d06ee33b225cd2e52c061782253c4f727cd123611a837704a511de5548587154511c600e800d0526256a220c4411aae408a220d11f0882008c238833b21f911c613d911e888309f4797443b86aa0062042c05909120212217c4d90d2d10b602b860a874345946ab903f085a355c81f83a104f644e2093c1270d1510b613e8f36810f021c011808887bb13943f24197832e0b8a1d0c19507420c9c04543a1832a51ac81f83270eb6459401e808300ae09c485d432780460cea165c10f12a1092626d92708467000c19e41c3885614e20e0d0cb202a11c20d2c2a32205060e7f9872f0e5a42720c0c0390106062c00441438ffa52249df40e580061d6a06ac6af2921009601182ce802700945668023059e0354009409b81c24d42009c09b16ce004c0128acd004629a43d1830911ae19e40708b6d01ca2dac9a8946681cb03945b3409b96ce0094566836916c2026c1bb8b7481cb24945bb401383022dbc0128acd0026053409d814b16c213bc1aa8193028603945ba838116c62d9c46b92971066207c91a81c329da51e41688b5f16ca095c31582c51442581ca334143804a2b34011814314d103962c380e48303019400c8b67004a2b341aa814d16c206045b4818316e603540e08b6b16ee069448c41c1804609220c1c18316ea06045b48025159a008c53481c10f0e1c7c5b1823305962db428e832708722f2443088af073d0c9e0c08b69004a2b3403282f9ac9e154c24642cb804a2b340a5813b02d6004c49f844512221b5c483850d08ee4952119c799004a2b340b5802314d207ec5b383610c5e20d4119939916d908ce4528025159a008cadd8a6883830094566931f0872008c534818116d205ac96a8b6d179221ac41c818316ea05345b08b6706da18ba0c1c18116d20094566816b004629a4ad387132bde10e45bb93df16da2dc40c18b7317922184448880683070094566818116d22ddc0b58713262614fcaf48ec3080a1c041aa8b6b094e2d820c0c025159a008c0388a68828703542958b7281cb2d9c0728b63004a2b340118a69044e2ddc3bf889d1072223a072c025159a008c534822716ee1dfc44e883902862dd438a80e50381050e5b38025159a008c534822716ee1dfc17c889c81cb2d9c0128acd004629a45bb807b0c1a29145b2402582862da40128b7316ee1e54111893f16ce03941ba8837113224045b5818303023aac1fc88d716ea16242e3946716de14f4220842b0c4a0e820c1c223004a2dcc5bb879516ce039441b87c906ea050c5b4801314d2196c295806d258216542c48b6d16ea56cc5b7418182862da40128b73002614645b6818101e2491ca33414396ee1e540128b730a4a1f0444b88a50d8100960018a690466050c5ba818316de1c4c3d280d516ee088c00982c90b361d141938b692bd20b2c374802516d50c9e3ca8e3c8597060c5b7814316ea000c12488508467050c5ba818316de0d54428418381aa16240208b668287050c06ac003002624fc0c184e30aca0b2c5b5842f03024e3423e80d50859050e0018a6916ee1e542ca82230c06225c3e3806d06f649bc9ac40e586ea102a037c15d0b1a557a009c14316ea08cc5b4859100262dcc3568b6d000629a40a18b7504662da43cd807109e9004e1ee814316ea08cc5b4869f0f0650dc45b8869002629a40378acd0bce10ec1938bc880df004c53483dd02862dd434f823316d250dc45b87c900de087c29492c101ca169a009c14316ea08cc5b4866b07ba1a7c0118acd16ce08841bc801287bb08cc0c141438466060c0a1858316e5050eb018143159a008c534822704662da434f83550c662d9a193cb6f08724c7a119c93f064e2dcc119805516e908ce1ee823300460b2c5b6856d14d10c9e35e832707ba08cc5b6802314d214742b64327864e2dd2119c78317ce08ca1eec14315990c9e0a18acd0046287c166424988561d6a0a1c4b916ea16745b9824914d214ac1ee81428493092419343dd8d621ad45ba8775127e16cc4748b6e82872dcc5ba8223127e0f742f485c316d610ac2bd86b70d6623943ad81428af7088c5b983dd0bd229a42d98b6f0b862dac3c18b5f0f724b4ca3384410a7a15ea1eec32707b9167625c8b75127e015225cc5950b3a2dcc35684b916d91676111859c8bd3088c001824916e62dd42cec5950b3a3afc5b6459d8f3e14649bb839e84672dbc34f84eb0d5a1ae45b98b5f07f61e7c2f484e30a562dac534802301e22b341248b750e1219b41bd95b9196608cc46588c50872220c3f6951f28ea16745b845e996e6181c38485870bd229a40118acd1d562254463866d06f61cca303cb750c2629a40118249159916ce2c485b28bd3179c10f8b6d0d722d7c3568b730f3222f475545e7959a2db435c8b5f0d5a2dcc3cc869f0f06089c4328b6917ce2dbc2c388bd1b2515b611380e70ada16542f38acc8adb15b46c945e78f361a7c3c1858716de4b8c98f853d0872519c6bd45838f161df43c1891c87bb29a45b68b690b2601bc27a879516ed0c9e0018b730f3e1a7c5b483270f8219bc9b442498006))))) (q (q (q (ReplayFast.packedGroup 6 0x3a4138904706b6122a074d46b01be02b407e845f20a203a40ac9180815702b4a35881b2035029e1448d8a80a3029c028824101be044c08b810f00f201f4164812d004e04c44c280ab05260952098c10f022e04b4001819f0d060a6428481a6814f008ca35805105ca090406f8117021e01e403e80030d0204c442c812d004e029c109868909ba38bc132838b0dd9069e147800705e211720cfc00304ca1bb477686110c361192098c241297e02a4098419da0a2411480490470c76110a028c051030f000c245808f8c8e10ac6f8405181be02b4089807900fa117ca3580e30b8a0144323946b2b36045c087800310b2023c18a8681085d023e120812d004e023c00180fd0062056486690c12142432432982a3017e08443de82f310921dac0c390c70ac610fc276835b2185061e011855108521bda0acc00304e2440c8c3809706b64632028d46b1b16008c087811728d6044cacd80fd10b204b412080270b8a023c001840f006603a418a90512036411480480a70c7608dc3298051272e08ec41e8847108a21243fc87c30f6a02fc2b089e1065e096c14587dd0d9a14d482589950d3103a60198e09108e1f0c40e80be81c7130434440df800612640ac80e901be02b403c807d0006117c5088003022e143412f8113055e51aca4c823d021e03f434c84c1030e038c0f3873909ba069a071c0e300f606744c282f4833b01d41768316830f1dbc7da90f9051a459a074c0e902b301e4001828f04d103a60018499022601e408b9499047a043c03e83950332001c34c82130856109c1ac8175132613740eb40df822601e408b810f00fa000c21486f9047a0a3c13488e5125a009c25986990db619dc21584ca815b008c0db85b701d20dec06f802300fa01e408b81b7135a000c2a688b507fe0d540c38cc3015a067493b871f02ea14bc1a188d119e6067c67c40ad836e03a41bd815901be000c056419d836e037c074837b19de03a40db81871986085c011800302b2091c49e854c830f008c0db88b502b2091c074837b01be01f403c810f022e00841ff88c9042605d4677802300060af42a6415981d20dec06f802300fa01e40878117022606dc15b82df2aa20084001854d07fe142c62c80f9087257cc3308cef02ba05644648739273e562c11185890e0a14843b6924082b3008c2db849706f6000c2a68cc3042e1e7c2c492b32b16491c3c68cf308b217fa074c0df004601f403c810f022e044c0db82b705be0e44001854d165219b40748acf04aa16dc1e681592b5e2c8c2c383ef23bd056615b8023000612640db85b70a9a037c594811304ae0194123852b0cda0e7c7fb912311620a8c3fd828081d3008c08b81b7056e008403c807d119222d408783ff042605f4213800301d21d1c34c40e9804601f403c810f022e044c0db82b705be037c001854d00422ca445a83ff1192084c213834502fa02ac0ba8b230e1203a4592874b0cda1e641fb82470d42127a074c66d0f320fdc4c984b12b16091c28886a122b6448c1cc940681bf008c03e8079021e045c08981b7056e0b7c1c880210006153445a83ff06ee0dd40748ad91192084c213817d0156125c0ac8b55132612c4ac584f7048e1a8498783df2a6207b406f41598b32008c0db88b5004201f408b810f07fe01e41bb837501d22b644648213084e000c2a68113056e0b7c0548159048e0e44987840282b3008c0db88b5004201f408b810f07fe01e41bb837501d22b644648213084e044c15b82df0722000c2a687472b16383c98781e881d30ddc01181b706ea01f403c810f022e0d541ff88b5000615344d6802102260adc16f87a107ee0f2441b882f105a03a4013842706862a6c383871d16aa4ee43a587ed0d422d2c2848497030d03a60018023036e153403e8079021e045c08982b705be0f2441a88a5106e20b441783c3043606741bb837507fe00843d0839107ee0bbc5aa88d102b207d418082b92be602a414f8af901d2091a180c1af0006008c2a687a1132602ac258824709ee1a8436142ef90460fdc45a874b251e4d24168828505de0d6424b93ab16b90bbe45a83ff06aa084c1a780a70e0e03e43f686a1048d0b7e011802107fe0c045c58023135a22d416f80030a9a06c424c80ab07662afc24b83bd07ce11c41778377199e2d7456c860f16a90bbe5948b2b159e2c943cc82ee88e30dd41bd8cc319f233cc3c982ef8ba231ea15bc023036e00844d688b506aa01e403e82e1004e0adc177830186020dd41bd8cbe86032c6c1bb8b1485df01f41aa8023036e22d44d682e100f200840138eed000615341fb82ef0f3219b41bd837706022c8c3a4870908e2127e3f688af0d7d11c61bb837b0d3e1a84351824715ee142436b84b109850bbe0db80230a8e000c34c82ef036e008c12a85b7079e000c2a6807d06aa22d44d682e100421b7412384038d4214642d642ef8006008c0db854d04aa0d5445a8eed135a0b84010807d165233bc34486dd048e0af635080ad12710ade12a847105260b7c3c1877d294106de011802104aa0b241aa8117021e01e403e81b70a3a0af446784290df2100c15b849f08e20bba28ec1b706aa000cb018264836f008c1aa851d0006126412a835504be06dc46785288a57008c00186048a5301f40108117021e0d5416481130006001c177866309fb1b6c21441b780fa) (ReplayFast.packedGroup 6 0x14bc8c442bb844a0aea1cfc22d0066034408c426d84da566a0d3c39f0b89029e6c580a7034d09b61d0826d04f643a21d0c43320210e7e1cf826d04f63e6a1cfcf8504ea3dba164c2c91a59028e16480a285970b241654399859212e2175c2c905d504f6164813c809f0b240274395859215f2163c2c9058d00fe164803e87230b2424242118592084203bc2c900ed0e2e16485fc86e70b242f0436f859211ba034c2c900d10d661648aac86a30b2451f434f8592290a1a6c2c9142d0d161648a5c86870b244ac432f859227ba196c2c90e710006164800086470b2432c431d859218d218bc2c912390c56164867c861f0b2444d430b85924952180c2c90dc10bfe164859a85f729bc5dd835117650bde01c82f19c9a00cc98d4221844227944d042218a4e2682107cbfd01622e32046c3810e2a008c76182ce80eb01d4046410d8442083a046c013011a0432177d23b17990b4e16991d285db1dec51c42e588ea000c16a40c590ca19ac29280c4840b081458040a1859202845c542df82d2002216dc71327bd08f601e823c85af0c8c02442d3a27a473c8d6905b0bb64712055d4430d1a02aa04fc4db013d0b0e20e852514fd065e1648196857b00cc244875a857719c427142b7850e129472b429f87f614ca14dc1832b5a4132115c22b07090a660ca833a85273b3c2f8428d8dce2062145caa108560d4a140ca9f00e201cc52f4267a88609520cbd2930226065a12dc03b00b257dc128c0330105091e19382ce8483572c536423d80b21224043423b8f321b1211bc541000602b206bc2c901ad021601e808480b7016cb1142298e36106a08bc003022d049e1648126839708a4a7d80230c6d00fe01f81ca845f08f4133421b8cbe15aa10bc3fd0dfd084e34884d4842308b4562402996a600a2106c2c9075907b633d810f01c6491c3be8e1482f731cc4c5851b02f5078e036926f2895055e290850f1781045e6da868302ae07b401994af00463acc65a811703c5055e0f684110046055c19d864908520754074c0e3007203a20abc1530c9207b42088033295e008c19d8eb3196a045c0ab8dee83db1a0c279869903da36d43238649092a09cc10581a10932553a0f6c1ed063e00620f6c68309e61a641b786990d0627b46da8c990c8e09cc15d820b0342095415c954e83b710dc8ca4157847e076c0ab41e3847e2f6c31a41db865a0eac31a41a59a0a172c67f40e380460cec071417f9f0a40ac152957a81c7043c0bf80e304aa008c0199581000610a4322828f000e0b7439e86e482ff078c071803302ea0374ad340e383c600cc07180dd1b79038e019806501c505ce0d2905081c7000c6a380230bee33a445a879b0442102c41987d301c6056c0bf40e3936a32a42518ca2811300cc0f1803d004602240f180e300460b942c0408982e60222071c0330006078c3898d470e3e01940ed80230f36038a0f3c1e70a9d078e0f180330006008c2fb837519d107a629286d883c700cc01180030bee33a411081e900ca4a5c41987d303c507a611785250419079e28a85251a91078e2c493b483af3c0479882a31e2506f619285ed1e2d06de3cd87a319b5069e1f89070833f067c845863b20d1067e31e8643240501e6886927300f1067601b809e830f0bdc1d041598ba616d209ac52726fd04c694383471dd90176768826300ba0942097c691061e1012096d33b069904962a585d306e5046e0f0935c82230b3c12a86af058903a6019808700b23afc4b040e3800617dc674844f0309037e1e380df18de2fa41e08c6481bf04d41e783db18c102b618e85230a1e29ea055c5050586141a053cd031b15025e0199310811f0b2436f407d80660062030c4950067008c19d803280a3008c172950300060d6a019c0ad004651ac047809700660b948c38271208900cea3580ad0066465405390488067023c011946b00a202b40898117021e01f400180fd08be00cc737830b1f8244dc828918723023824842883d108e467c96687c300f2440c0559173082228248d382130da60bfc353873b0e4e001c34c80df029213a404a85c71a264fb416d82d70bf2046c197919b0aee018206fca090d0608fc26e80a925ea0a6c3c2948903ad02ae15382fb1e3d01e601882a3298d00cea3580df015a044c2e2802328d601440568117021e01e403e80fd08be029c6e3902d208600cc31d904d0156406c0498d130372038c82981830da64bdc179894e81c7037c087800308e60952055d46b0226045c0878003082208fc821902d1b8e008c001905303061b4c97b82f3225604944a78699004e078c9d240a784e2025e047802328d6014406f80ad0226000c07e845f1f16433480490c5216a430417290c9217e025c26880a70822433a053c6d305fe1ca4353408f81be02b4a35808f022610e4028807d08be00840c390b5218a40248668f8b0872000c07e90a101260a8c04b864706b60444a8190c3098e13b41088bf305a6200204bd00921420a8c04990cd0c7a029c26890be811f023c056946b01be044c2e2408f887251ac06f80ad0226045c087807900fa000c22f8097059202ac04784391b6e038cacd80e91c12362a074c83d109206f4138918c81c741248218033033902ae341823f01521a3497a853b004e510c26e812f1d49025e21c946b01be02b4001845f0156024c071959b012e)) (q (ReplayFast.packedGroup 6 0x19a443e8879034618545de86a529250126048800314de048c03380b3176a1c2409b822717324a5c27183f9106620c440f8805009209dc13e810128f22e2400982ad05520ef408a83d3050a09ac5c0404980260244033813701662ed4384800314de2e6415d8ba502460fe428d8bb3252e20cc44087250b8e515c3748255129610e42b7852f0abe053424480491702091478a413781662ed42c38066812302cc5da80670b0e2ee4091806701662ed43848723093a1ccc46688391732048c317840d012229ba091cb9906ee019a059c067173202cc1bc82ab15a502ce03380b3174a16445cc880b12da0d2c0018a6e8167019c0598a6f173209d456983790b2a23f43b1851b17722ecc09181371711048e22293070412048a09bc0b314de2e64033827515a623f428d8bb3088a16a441987d309e258aa091c71f25a904161bd870b2c56056c12c8e3a816702cc001815718b21a7c033802315a6088c5dc8723093a0dec9bd8b988167019c0018bb900462b4c39180b31d56225446382b3047502ce0118ad300ce22dc44c8eaa8123008c56940678d32000c5378b9900ce2ecc04880b306aa25b40358ba4816702440338bb30d5a2e645dd895500262ef466294d307b607cc76192fd176e1dec2e384fd192902460338bb3177625540488ec313aa1c5434180b28123019c5d98b99000629bc5dd835500d62e94293896f0b0a2b4c1588bb480d7000c3ad83e304a9019e0018a6f01ce146c2758b990f460fd41138bbb12a6255c2d28ad305862e9413a8bb505a60194033806b05aa4a5c46b8105106620dc40f814d1702086409b83811712058c3869479246a53b40af81f504ae09dc13782d1171e066c04887af0f6e048c2d192691a66518c8e64137829a171c21488530aaa0e241f6813685ab0d541ae8ec30e2a2e22169cbbb01ce146c184835506d2233c5c042c381ce146c3d185a515a601c427a83090b0a0aac5da42b38eda1af424e8bbb06f6165439942ab86aa008c5378275174a0aac5dd836106da2e245c085270b221c7c52281152a4d0aae3898ec3055509d65cc802314de0acc03282c3171236f438f957d08722ecc13a87eb06aa0ddc5dc8ec317750ace5cc82b31776575c02f82aa85672e641bb872305660be2161c02314de0084032807f06ba09d45d98be7088a1e0c5e5851285672eec3ce802314de0894205883710d2226421c844d088a2ecc28d827527960e740328b7912aa052c09d862b0566064c00c42b3861606bc1c442ab97720aac44e8839004629bc1128bbd0d0e004a155c02314de1c4c15592d285631c4c46b82aba7a60e2213ac22501ce146c33c92c10a621da43e28bbb10c250243a1424dab22469a120c2752031087601186eb070902fe07e8095017d083ea938c1283bb07741188ad70d8d07f618682b283e300841f582ed1bf5078629385230349071e2ea875e826b04d40bd415782ae12aa0c4c3d514d905660a38b5082870004a06412f8586149c20e40d9809e0e3204dc681000604cc04d848b01b2140c32a848b00b2008403f81c70869036604d800302661a04245805901b2534c01084b70976117400682e302d604bc2dc8575062d04be9fb85c081b303642ef8d9c81b30fcc0a680030266195204dc133092902662fd80030935023610e836511ee337454a8e170796224c0f8942280ab104c0ac81a1000601542eb8c251556337468280b10f464e2c07080e726a2343a02ac1cb082605640018bb1002629b45cb8ba50d0e20dc3e48099020e01540a6824080ab06842098013172e05645d28bb10f2a072c34388370f920154a9385c700060fcc5bf809b01b20234583854481b32dfc0018a6d02862e1cb038597041d026e0ac8ba51762104c21186ef06ae2ea4583895d031102660018a6d01c2039c9a88ba680ab000c53693f32716026c5d3403f825e032c7618003004227543478d7900aa1a0406d86830e2a580c3d2870105d21c0412687130e1e4b9406c85490e2a1c44b0182ab12d2037c01f809905ca38d416940998aba532a01fc099007e1412097c0cb000600844ea868f03c2036a06cc5df2761032e14c80550f4a1cd418a80d904e6000c010836f0ca21914380824d0d36137c260875b0e461af4065814704aa4edc4e38509010205ec2fd824520aa13ec83040cb80aa1e9439a831501b209cc322800300421be4380824d0d361d6c0fe812f276e032c4e3954e8197032c01f41fd8006008402a86450f4a0dbc3808735062a1a6c26f80d90eb623cc12a862707090366322883a80ab1e94001802103fa139471a80d9111656d4495842900aa026422e8197092507f63d2802105621b243d28003125607f428b837283fb145c214819700061d6c495930b062e1c44389845b04aa510c16a8f2283771a04af084df0e9d043e07882112c0102ee1aa958b065607f2002c68906aa02ec21d80330046001400880030a9a51ac292826c817710ec0198023000a0044001854d0cde26b4179811301fa06e402b8e4d2bba00f408b8525033e3fdc89180bb2115001621d8355004600cc0028715047200f408980030bc613a434081ba800b10ec1d5802300664bec3378113021e001412a80330006045ca3584670e620a3c34a93011caa191c41585ae812b024c04a84408757008c0018c9d0046000c1ba835d1621041611281048743) (q (ReplayFast.packedGroup 6 0x1ec404e813101d6124c01e80570126021411a8045091a00dc3a9810a8263579400c411f9d9e4924627804e82171d9c55a409d80fa1ec2035c06b0c9e1a6401087b101d604540018647189e0c5c409809d003208f401e9643015a08d408587a9023e1c5c25a92df053609142ac8c8729a2070208fc2350ea61d9a085c6990f62191c04e8019007a008408a86c91c7e042c170895b04a9042e0a686470d32000c035809d003208f407588132c860d9c1998036813b1ec40358699004204543238c4f062e1b2c364829904aa313c2498323063e0e1c38c8a2312f61cf42b3406b8c9e1a643d88647189e0c5c364870f0e221c4c39e810b119e095404e806b0c12124a085c69900061ec43238c4f062e1c54388870f0e7a042c327802101d60454409845f003210a411e85572c86072405681c10b9209142f682d8822b191c62783171026045424986d50aea0cda08ac17d0cbe00f402b9301277202141a480090332356207ec92b032e27ac79140eb8f6201f434c80030c8e1a6c71f864f0aa615742ac864b085257c46178ab51a7a34dc11385cb1c8a44841509088806b047c026403181d600d40188fd881d711fc83440178042005c04280830b610226afc80e280a7191c07580fd00421e942158c4f06de2cfc341808905d637ec06f805281131e940448217021708541c240fd8006185c31086ab03a61794af28416817b1c9466e409581fa025405e40f78e9a2aea079c12f2b5e0f92065d57b02fe0a841538faa80e301b4038839281570af4245409d81d611543904053813a128401e80ab00a6021a055c09d014602ac04e864f007a021c02b95708157038c55040a3813a121c05180030c9e1794abb85ed0bb1028e04e80030bca51acab8409d8aba12240198a11012602742158647014608dc05582350e5651ac0cb8e3f074902ae21580a309122844049823708be191c214808901961e94445864f260204cc71f957b080e133482c84c708d9028e50886bd013a122422f91d5237217348eb86530c7219cc45388ab10ea22842a98559239e474c2b186d1291e14da04ec489085600cc8e88137006610ac24491d128d6191c04982370d361a0c410803f032e123401b40938266590a044c3810675021612880868107028c378404b829a051c6a98193004a1b2c3648021032a01f402582730c8e157402392850aa604ec3478b3f07220954315807b04960272025c147004606340c98025041a1b2c364802100fa052c09d804b0aba0d641a6836f02020954274862b12861b1c378874108a6510a025c07d004a051c0a58d530d964d5c01080830c8e4a142a984d90d1e0e4459f93b70096104c0d985bd137614b414e826104a9012e8ee804b20bd020e03e93b7004a1b2403e81470abe04ec0a58d5326ae065427c84130a7a065427c80212a9e02041468ed10a2605ec2f682fc80fb01843ad842b00c21d6c2a9813300fa1b5432394d30042313c34c8e3f062e044412a80f701e64afc378824280fb0a64249406189fe018203cd061203a415c82c81151e15010e6508521195100de01b8079059d00de2778f3f0216024c08584ef1e7e020c7de80370376010c8be80892506467c7048271107a432492c807d010a122c330933b1ae610043658130810b13bc2168f3e8107467c2778f3f0216168482682712192015c0418187010d020e021917d01124a0c2778f3f02161684826919f04e243240be910105463c7c17986cb00ae0e643648401091619841a383591245010e2778f3f0216024c2778f3f00f2010c2f28656808713bc79f803d00f2195c02b8083085613bc79f864f209a464402180790cae08dc22b864f209a00842778f3f02160ae415f910105461a6c7de873105be576a021c04309de3cfc01e802102161ab404280ab002a007423e95ed0a2502162778f3f00861ab401e80790042021469f85128157010c35680210156243c28540ab89de08f479f4043833a13bc79f819b00f202ac0218053066902ae2778f3f021616848268079033646447de80ab22020a8c09740ab89de3cfc0ce8079004202ac02c82c7010906760cd8079154246420cdc07923220a2c2778f3f0912510c03c82cc826f04dc1a940938b424132044c41f00f246442778f3f09820c4c268819d1f7901e68cf919109de3cfc08580fd0b42044c8268fbd0c7a045c88082a3012601e48be928309a20a2203cc117220213bc79f81131f7a042c2d0904d006603f48c894b3094213048c5807909d602220c3c4ef00723cfa03ed18b09d6142488694352201010e085804300fa09220b1c1cd03b21b1a0afc16b27f1055e25e87ff0b720a74471413786b65234282412d84ce0b92091caaf0a4e33f208fc305030d001e34c828f000e134a04fcc99003238fc088806313d5010e021809e822b07942768811109904061f983710342036c7e8810106e2036c1f981a125423dd4266827b00ae15fc7da410181b60fcc0d083711fa23bf400c83f303420dc406d827d26a63dd2070ccc525bd02ce0f48098815f045c23c409189b2191c1ad8c4f062d019e943845d0cba04b2024c01300922b4c03380b3176a163c048800314de01b4091821f276a1f3c43f94750fa622543ea87c71daa10e40ae87090e46254c4ab82fb2b324c1c4a580e116f2040c1fd80af0fb61e6ca85811f11c2167c36892a30cca) (ReplayFast.packedGroup 6 0x119206bc77d022e2c4a04bd443022e098c03182af0ad2017408785090d3213049ce84df1d6a025caa1841307620a5424840bd8bda2082046c1a100aa559404688d7172d01c60de8f2280db01c4036827280e305349a98147029e01c41f9954e80e3012c01181470202130426e88f301f2051c1f9814f26a6008c040817d01e201e2036c559009500be19081f901c10006612802f13ba00040a38b38805f00bc0368001167101b666e879d184a533441b87c9044a01b40818107016a341437a851b02d6343c29f8229080901b666e879d01ce343c37a816b045214fc0368523080a3412036ccdd184a04240a38bb0805f33741bb8c25044a1e7420588370f921f8c0368b39005e03fc709814700a900be3ce86f5028e2ec4058846b0b9e4fcc2918d1b1a1e34142ee84510d5a00ba000c0d71556337447e80031a3e14846828cdd06f2165405e83970b8e345c00084130a7a01c206bc59519ba0de43b18d1f01d6148c68280d700022ec2075c8fd19b9035e2ca879b01ae346c498889d107216a466e40d780062aac28d8d0f0d5a4e742528c570a0a10e40368421020a345c5838cac80e3000c15b81e68003165466e83790e4a16a441987d311fa00043cd872502f2289c0c28d15073601940ad8d170cf632b458380711555030630c86290d020f42007c4c1001d027604e9496812f01d417a807a8083000c32380d706b6138475a8166804b008c0018ac28027304c0128573188e004c61685d301e9004e609802515e2004c1ba80f4802703041de80131826010461d802515e216240ae85c701d631040d5948b012d0306609804118760094578858925fa030462080eb8b96311a060cc13008230ec0128af10b12083c009815d004207b404bd37314fd004e00980970bae311a04bcc13008230ec0128af10b1206b497e404180822bc462380970b8e175c2e5801301d6310204bc04115e205ac0118021012e304c0d693db025e0f944889398812f01040a38af08083010404b80f30599010604b8a7f008231141118eab112e1f1c1bd81e2812f304c0bc8041091e311407b85a911fa20cc3e9881f118e025c0608bf50e3e05d41cf92d5046d0306060810d04ee517204bc04101ee05e4247810a808303dc04b8c210b260104085cc13184200141fc810b048e00da020c0971842164c09780411825042e0f48a8f02ed025e0bc80970216311c75e83550676304c98889251859042e62380f70ee22aec6098c410b9603d41aa836b119e2f9207bc013188e304c07b8bf506be175c07a40f7988e004c6098e1b106e20b40ba810b188a0b6c07b410b988e004c6098e1b106e226420a40f7a4ee0e8462040f58e4a03d461d8589004a2bc207ac72501ea30842c98af1004604bc46b40f591ae025e04b841903860f9204bc033012e124c2228236809b148c3ac4035809a00d47544085810a0062013cd3f05c600f402b8026802f00e400b40f1826a09142fd40eb8356057a04cc0992ac9039615f83430659035e272868881931dc417640a58716029205dc42903a902b60108180813b05a40644049847e0b1a021c24d013a09ec120402f894a491c5ee82032a11007e011838c800300040248003003e149428f8d3a803f00040248003005e0b9c0fb40018092000c01082e501e2008c05685ed0b8e06ac16480e509620004afc877d1b522aec18d852f003e05c402185250a3e2d046978caf123e22143ec8d9a80870b9402480012bf2171c05681ab0efa0c6c07880e50962000c01081770592007c0b88da90a5e2aec2f68043017633f448f8885107234142048ce28177012400182e680030b942e380ad009203c4072822d035600042588003017628c434e40bb8b8e0b94056804901e2039400185f30bda02ec17380d681cb49743be93b081af000c680822d0356000421c82e5059212c4257850101ae007c7688cfd063605b43a2804302ae4f1c3868c5311060a7a05dca270ba6284a00fc01f0175035e16480f102de084405dc22d063a5802029c30f0db50126172847b004202b42f985f50bda171c07585270a4634142eb804901ae048c05d812d08720d54668840b10661f4c44093c71942014c1be83810ae1014e1aa805305024ed205dc2e5004211ec06b86ad027e054407a85132bf6039422980ba81d703ac2e9851f155503ae05681c708f6008417285f30bda171c55b8a9701ae048c0a9814715160f5c02940e59c02006206bc1ab066214f42df80bb89621a72056c0ad03c2000c3ab40ad815a14842e9851f1a3d02b60d285251a690276648909c80a7014c34c406b808a1d6a029c0bb00a601ac02280e5006d01ae58f9297106e226402987a30006297c112809d297a01ac3008333088a028e022848a80d724a42e38125160e14f4312948900d6081421887030abd02760298b1f252e2d1404e85c7289e04940518429008a0392051d477035624a4a6986fa813b20c44518053163e000c022875b15d210a41ed86e90ec9014e022805280d7049407b944e80a7000c04582731659011602280530aba10a2029c0450d321b2c32380530e6a0cba029c64f0d32011400187b100421b2c36486472bd2222c59f86410d06014c24992490eee0442022c06b01d61a6400187b10c9e027409880450926028c04980ad046a1ea42ae8183054e069c12283dd01ae3232022c6990006)))) (q (q (ReplayFast.packedGroup 6 0x124c09586610039007e0069353002a0194036801f02fa003c348868f0d9201043658021004e11e412a802d09b223cc0178b3f11660e32017c30f0426359a016c00d02fa007c9a9802708f2095400a8065001e1a44347804b0d920104365801b00420d5413984e9011a059459f802100a6097c6b34027801a4d4c00a806500da003c020803f09be2d444798dbd0719005600f800d02fa003c348868f0d9201043659353003600840138449011601b47898f3103ae0a8401f808116a2005409c40278042139401381d6803f003c0209353001a006c00f808b00da048426b805f0239005612a82bf0082006c01f81dd067e0e32007c255001a4d4c14c806d00d61b2c791805d00961b24020801b288600bc17f802d01b2013c1a780fd03be002c00a8145248a003a017c00d26a60a64036806b0d963c8c02e817d0d9201043bd802f29a6081a017c12116a200fc28b802f08f101b6aa5922480d70034365829926a63c8c02e804100ea573a02ecc99023e124a025c01b008200342ac84490116012c52c8f630242135c2ad95e8809700346d8801b00821564224808b02364d4c23c817d1e45010603e819500d9003612a804100ee0a64006849300961b2c35784490c8e006c4098c4f0a120bfc0a3809f040607ec4bd81430719012e006801b008201ac14c80770892191c16b802101b6012c40981150a1208dc30e80b9016a29c2025c299001a124c02080770d961abc224864705ae04cc66294d31c7e1a6c2848609062a08dc389857504360a5a020c00d003f10ac224401d811e1012006c25500e2006c110804b0b16007c020806f09b201dc348868f06aa035402e800d002a007425680a912b627acae786cb062e10f43a2899b00e6073c1098413061e1b8c431405d803601c4025808b003e01bc02080770d221a3c9a984bf012201742a185b9080a291c1c68b5104be0c9202ec04100ee01bc00f804b00e2006c048868f097e1a4406a808b09ba137c26c935300420a7402e843d0d9601e401080730b56097c4d340918d1e12fc34880d50036022c26e84df26a60084183853d053a0c5c4d380792b9e097cb07838c80f30b1414b88d5063e0fb2038c06f008212a403b86ad0036012c04584d90d221a3c9a9802104e61b2c12a8071148e03eca218b3f0e02014c1c293b729ba097c02e93dd2a9d01c6365801b011613749a9802104aa0e3403c80708097010403784dd0095007e020806f09ba01dc00d85fb0096129426e801b01161b2c048935304aa0e14233801f02a6519a048c69100360084347808b0952129435684dd09be4d4c12a94430122025c768825f11d1025e2d58a2304c63c5c9ee813d05de519a048c01b01160954010935309ae0c9403cd4430d221a3c35685ab1da2097c19f84050dc6120a037c77900ee024403686c90d960104348868f09824d4c00d80210bf601bc4cd809702fa01e412a82210b160f6c039825f009e1d343a293e902a6104a039c99b04420f6c2c58021071a2304523874500e501e647985fb026a03c41f0807904aa0fac1c2839504be07c204bc01b00ee01bc4cd80910d921b2c9a98097285e026409a80f106b21bbc1c140998036025c037899b0bf60244036935304420e341ed954f061a31fc19240978036010403b806f133617ec048806d0d961a443478021012d01be00d85fb00ee024403680410d221a3c9a98021133a01bc09a80f107c2245cae7954f04aa0fac1c2838f148e0e9c1d192d7147501be00d804100ee26742fd809100da1b2c348868f004201bc338942f012f230418b82210b161d141ed807383fe0d8a037c01b00ee26742fd809100da1b2c1aa82210b160f6c40688330fa61e5c1aa85150a4e2984039806f13463d4455c8257064256d40fe409180360654045407780360b3a020c2e5003611ec02080750d961ab400d82550ef203ec13184c328864bd494581b50af21bcc118816306221e2411540758d96534c356801b004203e402d86810a16018c76889eb11d20e3c052815306a10106356801b00da00e476b401f82fa3c5a00dc01b0b8e0334001811700c2031c132801f26a6008c19d83550d3213043f984e109ce1374ae7843d0342026423c80cb07d209f403c401b80c2008c19d80c70006045c1328041071a0d0412a801b2b9e0ce400f9353038a02443408e2f012d006e001811700c2031c1328255004601041c6825d04be033400f93530676006c1aa94fb19ee06a45c89541018a301200dc3390036045c001936307660ed451d81b1130a1a6432380cf0505010602080cd0006045c03080c704ca007c9a9802306760dfc92480770d320a3c14880b300ea06841dc87371d6902ce0d4818f0a8a118c2eb84f880ef000c063851700ee0d32020c023019a049c0018061022e031c132801f00364d4c19d869900f602cc1ad804111e61322059c07b022e0184001954309f2104c1438081017a02ca066c25501de008c19d820b0d11031e12a80ef00460cec00180c704161a62063d353003e018412a82c100460cecaa78ebf00063c8c6748adb07b202ca00fc01f022e000c06b8d5301a2031c11680cd03a2535c12a80e504c9035e011833b023207ec00f8003022e099418f821c803f008c19d81170efa007c06b8eb51625035e00f80230676118200fc00328421e0c1f780d704aa0b04100801f264e) (q (ReplayFast.packedGroup 5 0x343c555800109e900e6007801b004e1b2c364835900ca1ba40a98003034201543b293db0396236466980ed152900ae0018c231a1a2aa40158d20804f006c006864b0852009c01c8d20804f0024013848a8073000c00684290036192c5548d0d1846003c032802b99b608943b093932581006e00480270879005e01f8ff68013002400d8015001a534c00b845d00b2006200bc00d0032006c36480168013006c222800d10a2005400480030056054c0a3935701c202ec11a82370606094c395803707a60134646402b803600542228009000600ac01c86470ca900e600d844500120054015800301b6113400688511c7e030c01c80e1017608d411b872b0536208406582a70d76283201cc155010900ae0068851000605349ab80e100f61cac11a80ba8037000c006802b00310026001800d0032002400d802a8013003400c8003001200ae01c8ec6801300540068019047a0164001802104aa1de40158317078a195400483f304aa0064010807f12ca066421a402b84aa003400c8c4f075200ac32a8965086900ae12a800d003202b41f9401b8136005636586c90856117c347869100420034245805300a2093c1ac80152be61984031822f2492016c1a380c90eaa019cafd81f101be26b426f912b0ede18fa00ac68f0d22000c01080530d961b24215800d002a0c0432a83bb1d0d0056215848b0d1e1a4400180210d961b2400a8307089604e416e86e325c6195200ac00300421a44347800d0652014c215848b0032093c02886cb0d920d6400a805908be130401c86550322051c0c5820d00361944223813b0092256c015829b00ba06fc05380430dde2d6a02ec29b00861ea40d388290e5205ca015c0030d7a0c6401580d3014e069c05b8245099e02c43c090168037003421580190916000c32a818b032200e402c94cb00360eda029c00308561d72026c0610099014600689d4809f0034214404b8fe63952023cecf04d9010602880e2806b007c013c00d004d00b6016916c804f193c13c826d05ee009c2ae814d0175009e13c804704da015c04382f7028e0644020820300b60afc1a286230cbe009c71b873f0aa615742ac84290856522401a404184f2011c1368057010e0bdc0a38021086a06bc2ae8559085210ac01ac64b02c200d4844403f9f7609fc780402f805e43fa01ad22904f6464a017d12304fe3cc2016cf4b04fe4752013c26d013a0bc200fc00d22f6355c834827b2405007601180031a3a2cdc1df8d0c8037008407d80a104c50056214864b006a034a007c019001b01dc006801b26a6010400780151e46022c21580aa802b003c36486cb002a019400f84490266) (ReplayFast.packedGroup 4 0x54000800900060034014946b0036122c0228429012608dc11a829b048a0534026401b809e00ac013802900361b240078015000200240018021001a00e401e8093006e08d409484b5094e052426285590c6100e60078009091500ae00780150012028a014c00f0012124a013c00f002a000c027800100360024010869b0182123200dc00f00121a12007c00100060084006801b13aa003c01b802b285e0ddc110400f80721a4400680210036275436586c90012003c2858209122200a45a8400f8006008400486c90d96006c00689d500721a4401f80010092137c013800f28d6010c02b808280930034001833d009200e40018001133e0034010801b13aa50bc3c880090d921b2c3488069007e07bc007847702b206240f58aa50bba13a415a94008093003400c80391c6a003400180210036275400086cb0d220024364803f0bca193c021c02100d20cf40a381ef034e06240588476807f00340018021003627540008009087a04ccb21942f007e11a424091870e5a157490d403f801210f400680032422179432787a880730004172802b80121b2428580211222009e00682328037000400480210d1e03041724001800200241334001801a003c6ab80010f4a3b0c97287150bd609b2000c02700121f9c00d800f00ca000c01581b70072))) (q (ReplayFast.packedGroup 3 0xb2c18083af0b7617ba008d443052609b2005c033004600ec12d82390f0657e2002c0050013000c0198113004622d48ca8141001600542d0400580660014008802301ba10f467b801d0cda00248ca4011883e010401a400b822e5652002c00d001609e408980110006004c0058429022e02bcaca8005138d002e0018013001a045c324946b25f24c2c23282651d6a0464005800f045a0a3c017869504d20a9433f8d590059004600680610021005600681170c92565408982788023009401180030a9a00040ed400f801a3eec0078f7d04f63fda007d35328d6005a004c0110046003c1674001801e0024245855d001e) (q (ReplayFast.packedGroup 2 0xa3c025400b8016002421e8113000a000c08b946b0852580c34c80890982137400f800f033e00c421288470f8602fc04a84790372271a005c0050852002401180332b02044c001800680131574214800581d2002400280330046000cac0800b002258c402385090d721e9c1c582ff04da19847688175250e) (ReplayFast.packedGroup 1 0x20b3c0068019064e0014019800b0012008cac08113000610a4b018699000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36139 : (runProg 6 (evenMask 217) (s36139,get4 s36139 0) p36139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6193 := (m.poolC false [17, 33] [30] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h20 h48 h74 h84 h86 h88 h96 h104 h106 h108 h116 h118 h126
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s36139 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3524,(R (R Z7028 u108 108) u116 116),(R u1 Z3 1)⟩,⟨(R u79 Z747 79),(R Z4530 u96 96),(R Z7750 u104 104),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5355 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u48 (R Z2478 u47 47) 48),Z6250,(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩⟩,⟨⟨Z185,Z3719,Z7266,Z185⟩,⟨(R (R u20 Z993 20) u24 24),(R Z4797 u86 86),(R (R u20 Z993 20) u24 24),(R (R u20 Z993 20) u24 24)⟩,⟨Z1835,Z5553,Z1835,Z1835⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6508 u104 104),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨Z366,Z4020,(R Z7429 u108 108),Z366⟩,⟨Z1299,Z4970,Z1299,Z1299⟩,⟨Z2015,Z5758,Z2015,Z2015⟩,⟨(R u106 Z3007 106),(R Z6724 u104 104),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R Z587 u10 10),(R Z4274 u86 86),(R Z7649 u116 116),(R Z587 u10 10)⟩,⟨Z1430,Z5106,Z1430,Z1430⟩,⟨(R Z2240 u108 108),(R Z6002 u104 104),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3256 127),(R Z6912 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3578,Z7193,(R u65 Z30 65)⟩,⟨(R u15 Z764 15),Z4580,Z7807,(R u15 Z764 15)⟩,⟨(R Z1733 u42 42),(R Z5379 u86 86),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2530 113),Z6290,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3771,Z7295,(R u65 Z232 65)⟩,⟨Z1081,Z4860,Z1081,Z1081⟩,⟨Z1896,Z5608,Z1896,Z1896⟩,⟨(R u63 Z2814 63),(R Z6558 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4078 u96 96),(R Z7470 u104 104),(R u1 Z426 1)⟩,⟨Z1327,(R Z5004 u96 96),Z1327,Z1327⟩,⟨(R u48 Z2044 48),(R Z5788 u126 126),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3068,Z6768,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z634 15),(R Z4328 u96 96),(R Z7681 u108 108),(R u15 Z634 15)⟩,⟨Z1479,(R Z5146 u96 96),Z1479,Z1479⟩,⟨Z2303,Z6056,Z2303,Z2303⟩,⟨(R u63 Z3273 63),Z6937,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3635,Z7227,(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4648 u126 126),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1788,(R Z5409 u86 86),Z1788,Z1788⟩,⟨(R u49 Z2550 49),(R Z6340 u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z271,Z3849,Z7334,Z271⟩,⟨(R u88 Z1162 88),(R Z4882 u126 126),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1924,(R (R Z5662 u96 96) u126 126),Z1924,Z1924⟩,⟨(R (R Z2882 u24 24) u54 54),Z6616,(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩⟩,⟨⟨(R u106 (R u74 Z495 74) 106),Z4130,(R Z7583 u108 108),(R u106 (R u74 Z495 74) 106)⟩,⟨Z1376,Z5026,Z1376,Z1376⟩,⟨(R u106 Z2113 106),Z5825,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R (R Z3122 u108 108) u116 116),Z6825,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R Z692 u10 10),Z4416,(R Z7702 u116 116),(R Z692 u10 10)⟩,⟨Z1502,Z5169,Z1502,Z1502⟩,⟨Z2344,Z6176,Z2344,Z2344⟩,⟨Z3375,(R Z6979 u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3680,(R Z7245 u116 116),(R u65 Z129 65)⟩,⟨Z962,Z4743,Z962,Z962⟩,⟨Z1819,(R Z5521 u96 96),Z1819,Z1819⟩,⟨(R u113 Z2636 113),Z6456,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z300,Z3885,(R Z7357 u108 108),Z300⟩,⟨Z1264,(R Z4939 u86 86),Z1264,Z1264⟩,⟨(R u118 Z1967 118),(R Z5720 u96 96),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u113 Z2953 113),(R Z6674 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z530 15),Z4170,(R Z7626 u108 108),(R u15 Z530 15)⟩,⟨Z1401,(R Z5074 u86 86),Z1401,Z1401⟩,⟨Z2189,Z5964,Z2189,Z2189⟩,⟨Z3200,(R Z6853 u116 116),Z3200,Z3200⟩⟩,⟨⟨(R u74 Z715 74),(R Z4468 u126 126),(R Z7726 u108 108),(R u74 Z715 74)⟩,⟨Z1518,(R Z5330 u86 86),Z1518,Z1518⟩,⟨Z2383,Z6210,Z2383,Z2383⟩,⟨Z3452,(R Z6998 u116 116),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3536,Z7176,(R u1 Z18 1)⟩,⟨(R u79 Z751 79),(R Z4542 u96 96),(R (R Z7760 u108 108) u116 116),(R u79 Z751 79)⟩,⟨(R Z1630 u24 24),(R (R Z5363 u86 86) u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2511 49),Z6260,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3735,(R Z7274 u104 104),(R Z191 u84 84)⟩,⟨Z1026,Z4816,Z1026,Z1026⟩,⟨Z1848,Z5563,Z1848,Z1848⟩,⟨(R u113 Z2743 113),Z6518,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z379 u24 24),Z4040,Z7436,(R Z379 u24 24)⟩,⟨(R Z1311 u10 10),(R Z4978 u126 126),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R Z2027 u104 104),Z5763,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3024 63),Z6752,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z591 u10 10),(R Z4284 u86 86),(R Z7660 u104 104),(R Z591 u10 10)⟩,⟨(R Z1443 u96 96),Z5118,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u48 Z2249 48),(R Z6012 u108 108),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u127 Z3260 127),Z6919,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z35,Z3594,Z7198,Z35⟩,⟨(R u48 (R u15 Z768 15) 48),(R Z4588 u126 126),(R (R Z7827 u104 104) u116 116),(R u48 (R u15 Z768 15) 48)⟩,⟨(R Z1737 u42 42),(R Z5384 u86 86),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2534 113),Z6304,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3794,Z7299,(R u65 Z239 65)⟩,⟨(R (R Z1099 u24 24) u54 54),Z4866,(R (R Z1099 u24 24) u54 54),(R (R Z1099 u24 24) u54 54)⟩,⟨Z1901,Z5614,Z1901,Z1901⟩,⟨(R u127 Z2834 127),Z6572,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4086,(R Z7483 u116 116),(R u74 (R u65 Z440 65) 74)⟩,⟨(R u74 Z1333 74),(R Z5010 u96 96),(R u74 Z1333 74),(R u74 Z1333 74)⟩,⟨Z2049,Z5794,Z2049,Z2049⟩,⟨Z3085,(R Z6776 u116 116),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z647 79),Z4350,Z7688,(R u79 Z647 79)⟩,⟨Z1483,Z5151,Z1483,Z1483⟩,⟨Z2314,Z6068,Z2314,Z2314⟩,⟨Z3317,Z6942,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3642,(R Z7231 u104 104),(R u65 Z71 65)⟩,⟨(R u20 Z877 20),Z4688,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1798,(R (R Z5417 u86 86) u126 126),Z1798,Z1798⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6412,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩⟩,⟨⟨Z277,Z3861,(R Z7338 u108 108),Z277⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),Z4896,(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z1929,(R Z5679 u126 126),Z1929,Z1929⟩,⟨(R u118 (R u88 Z2889 88) 118),(R Z6632 u104 104),(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨(R u74 Z499 74),Z4142,Z7588,(R u74 Z499 74)⟩,⟨Z1387,Z5033,Z1387,Z1387⟩,⟨Z2135,(R Z5836 u126 126),Z2135,Z2135⟩,⟨(R u63 Z3128 63),Z6831,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z697 u10 10),(R Z4426 u96 96),(R Z7707 u108 108),(R Z697 u10 10)⟩,⟨Z1506,Z5185,Z1506,Z1506⟩,⟨(R u48 Z2350 48),Z6188,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3397,(R Z6985 u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3686,(R Z7250 u104 104),(R u20 Z149 20)⟩,⟨(R Z967 u84 84),(R Z4752 u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1823,(R Z5533 u96 96),Z1823,Z1823⟩,⟨(R u20 Z2662 20),(R Z6474 u108 108),(R u20 Z2662 20),(R u20 Z2662 20)⟩⟩,⟨⟨(R u15 Z320 15),Z3980,(R (R Z7380 u104 104) u116 116),(R u15 Z320 15)⟩,⟨Z1282,(R Z4943 u86 86),Z1282,Z1282⟩,⟨(R Z1972 u104 104),(R Z5729 u96 96),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2965,(R Z6686 u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z544 79),Z4184,Z7634,(R u79 Z544 79)⟩,⟨(R u20 Z1405 20),(R Z5078 u86 86),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2197,Z5972,Z2197,Z2197⟩,⟨(R u63 Z3234 63),(R (R Z6875 u108 108) u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4476,Z7733,(R u15 Z726 15)⟩,⟨(R (R Z1547 u86 86) u96 96),(R (R Z5339 u86 86) u126 126),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6218,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3462,Z7008,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3553,(R Z7181 u104 104),(R u65 Z22 65)⟩,⟨(R u79 Z755 79),(R (R Z4552 u96 96) u126 126),(R (R Z7777 u104 104) u108 108),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5368 u86 86) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2520 49),(R Z6268 u104 104),(R u49 Z2520 49),(R u49 Z2520 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3758,Z7282,(R u1 Z199 1)⟩,⟨Z1049,Z4828,Z1049,Z1049⟩,⟨(R (R Z1868 u108 108) u116 116),Z5579,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u118 Z2791 118),Z6532,(R u118 Z2791 118),(R u118 Z2791 118)⟩⟩,⟨⟨Z390,Z4052,(R Z7441 u116 116),Z390⟩,⟨(R u74 Z1317 74),Z4988,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2033,Z5774,Z2033,Z2033⟩,⟨(R u127 Z3049 127),Z6756,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u74 Z602 74),(R Z4296 u86 86),(R (R Z7668 u104 104) u108 108),(R u74 Z602 74)⟩,⟨Z1447,Z5135,Z1447,Z1447⟩,⟨(R u48 Z2259 48),Z6028,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u63 Z3265 63),Z6923,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3615,Z7217,(R u1 Z41 1)⟩,⟨(R (R Z810 u96 96) u112 112),Z4610,(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨(R u106 Z1752 106),(R (R Z5389 u86 86) u126 126),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2538 113),Z6316,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z261,Z3828,(R Z7304 u116 116),Z261⟩,⟨Z1141,Z4871,Z1141,Z1141⟩,⟨Z1912,Z5623,Z1912,Z1912⟩,⟨(R u127 Z2846 127),(R Z6584 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4100,(R Z7571 u104 104),(R u65 Z449 65)⟩,⟨Z1343,Z5015,Z1343,Z1343⟩,⟨Z2095,Z5805,Z2095,Z2095⟩,⟨Z3094,(R Z6786 u104 104),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z658 79),(R Z4368 u126 126),Z7693,(R u79 Z658 79)⟩,⟨Z1493,(R Z5156 u126 126),Z1493,Z1493⟩,⟨Z2326,(R Z6084 u108 108),Z2326,Z2326⟩,⟨Z3322,Z6965,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3649,(R Z7235 u116 116),(R u1 Z104 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4708 u126 126),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1809,Z5429,Z1809,Z1809⟩,⟨Z2594,(R Z6430 u108 108),Z2594,Z2594⟩⟩,⟨⟨Z288,Z3868,Z7343,Z288⟩,⟨Z1235,Z4911,Z1235,Z1235⟩,⟨Z1937,(R Z5708 u96 96),Z1937,Z1937⟩,⟨(R u49 Z2920 49),(R (R Z6642 u104 104) u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u106 (R u74 Z503 74) 106),Z4152,Z7597,(R u106 (R u74 Z503 74) 106)⟩,⟨Z1392,Z5045,Z1392,Z1392⟩,⟨(R u106 Z2170 106),(R Z5868 u126 126),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3164 127),(R Z6836 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z705,Z4446,(R (R Z7713 u104 104) u108 108),Z705⟩,⟨Z1510,(R (R Z5316 u86 86) u96 96),Z1510,Z1510⟩,⟨Z2358,Z6194,Z2358,Z2358⟩,⟨Z3433,(R Z6989 u116 116),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3691,(R Z7254 u116 116),(R u20 Z160 20)⟩,⟨(R u20 Z974 20),Z4760,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1827,Z5542,Z1827,Z1827⟩,⟨(R u20 Z2667 20),(R Z6484 u116 116),(R u20 Z2667 20),(R u20 Z2667 20)⟩⟩,⟨⟨(R u79 Z335 79),Z4000,(R Z7392 u116 116),(R u79 Z335 79)⟩,⟨Z1287,(R Z4949 u86 86),Z1287,Z1287⟩,⟨Z1981,(R (R Z5742 u96 96) u126 126),Z1981,Z1981⟩,⟨(R Z2986 u42 42),(R Z6706 u116 116),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4258 u86 86),Z7639,(R u79 Z555 79)⟩,⟨(R u20 Z1409 20),(R Z5083 u86 86),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R Z2212 u47 47),Z5986,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u127 Z3248 127),Z6904,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4506,(R Z7738 u116 116),(R u15 Z732 15)⟩,⟨(R (R Z1551 u86 86) u126 126),(R Z5343 u86 86),(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨(R u48 Z2467 48),Z6230,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3491,(R Z7013 u116 116),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3564,Z7187,(R u65 Z26 65)⟩,⟨(R u15 Z760 15),Z4560,(R Z7790 u108 108),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5373 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2526 113),Z6278,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3762,(R Z7287 u116 116),(R u65 Z221 65)⟩,⟨(R Z1071 u86 86),(R Z4851 u96 96),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1873,(R Z5598 u96 96),Z1873,Z1873⟩,⟨(R (R u118 (R Z2803 u86 86) 118) u126 126),Z6545,(R (R u118 (R Z2803 u86 86) 118) u126 126),(R (R u118 (R Z2803 u86 86) 118) u126 126)⟩⟩,⟨⟨(R Z401 u104 104),Z4068,(R Z7448 u108 108),(R Z401 u104 104)⟩,⟨Z1323,Z4993,Z1323,Z1323⟩,⟨(R u48 Z2038 48),Z5781,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u127 Z3057 127),(R Z6761 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4312 u86 86) u126 126),(R Z7673 u108 108),(R Z616 u108 108)⟩,⟨Z1465,(R Z5139 u96 96),Z1465,Z1465⟩,⟨Z2295,Z6040,Z2295,Z2295⟩,⟨(R u63 Z3269 63),(R Z6927 u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3619,Z7221,(R u74 (R u65 Z63 65) 74)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4632,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1765,(R (R Z5396 u86 86) u126 126),Z1765,Z1765⟩,⟨(R u49 Z2543 49),(R Z6330 u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z267,Z3832,Z7326,Z267⟩,⟨(R u88 Z1156 88),Z4877,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1919,(R Z5654 u96 96),Z1919,Z1919⟩,⟨(R u127 Z2852 127),Z6600,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u74 Z488 74),Z4116,Z7577,(R u74 Z488 74)⟩,⟨Z1369,(R Z5020 u126 126),Z1369,Z1369⟩,⟨(R Z2107 u42 42),(R Z5810 u126 126),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R (R Z3118 u108 108) u116 116),Z6818,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z671,Z4400,(R Z7698 u104 104),Z671⟩,⟨Z1497,Z5162,Z1497,Z1497⟩,⟨Z2338,Z6100,Z2338,Z2338⟩,⟨Z3335,Z6974,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3666,Z7240,(R u65 Z118 65)⟩,⟨(R u20 Z922 20),(R Z4735 u86 86),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1814,Z5509,Z1814,Z1814⟩,⟨(R u113 Z2632 113),(R Z6440 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z296 u86 86),Z3878,(R Z7350 u116 116),(R Z296 u86 86)⟩,⟨Z1259,Z4919,Z1259,Z1259⟩,⟨(R u118 Z1956 118),(R Z5714 u96 96),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u113 Z2943 113),Z6660,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z512,Z4156,(R (R Z7613 u104 104) u108 108),Z512⟩,⟨(R u20 Z1396 20),Z5054,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u106 (R u74 Z2180 74) 106),(R Z5942 u116 116),(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨Z3184,(R Z6843 u108 108),Z3184,Z3184⟩⟩,⟨⟨(R u74 Z709 74),Z4460,(R Z7718 u108 108),(R u74 Z709 74)⟩,⟨Z1514,(R (R Z5326 u86 86) u126 126),Z1514,Z1514⟩,⟨Z2368,Z6202,Z2368,Z2368⟩,⟨Z3439,(R Z6994 u104 104),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z174,Z3703,(R Z7260 u108 108),Z174⟩,⟨(R u20 Z984 20),(R Z4790 u86 86),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1831,Z5548,Z1831,Z1831⟩,⟨(R u49 Z2717 49),Z6496,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u79 Z344 79),Z4010,Z7423,(R u79 Z344 79)⟩,⟨Z1292,Z4964,Z1292,Z1292⟩,⟨Z1993,(R (R Z5752 u96 96) u126 126),Z1993,Z1993⟩,⟨(R u106 Z2994 106),Z6716,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z565,(R (R Z4269 u86 86) u96 96),Z7644,Z565⟩,⟨Z1413,Z5093,Z1413,Z1413⟩,⟨Z2235,Z5994,Z2235,Z2235⟩,⟨(R u127 Z3252 127),Z6908,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4516 u96 96),(R Z7743 u108 108),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5351 u86 86) u126 126),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u48 Z2472 48),Z6242,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3498,(R Z7022 u108 108),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3525,(R Z7031 u116 116),(R u1 Z4 1)⟩,⟨(R u79 Z748 79),(R Z4532 u96 96),(R (R Z7751 u104 104) u116 116),(R u79 Z748 79)⟩,⟨(R Z1627 u24 24),(R Z5360 u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u48 (R Z2479 u47 47) 48),Z6252,(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩⟩,⟨⟨(R Z188 u84 84),Z3722,(R Z7267 u108 108),(R Z188 u84 84)⟩,⟨(R (R u20 Z995 20) u24 24),(R (R Z4798 u86 86) u126 126),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z1836,Z5554,Z1836,Z1836⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6512,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R Z374 u24 24),Z4028,(R Z7431 u116 116),(R Z374 u24 24)⟩,⟨Z1301,Z4973,Z1301,Z1301⟩,⟨Z2016,Z5759,Z2016,Z2016⟩,⟨(R u106 Z3011 106),(R Z6728 u116 116),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R Z588 u10 10),(R Z4276 u86 86),(R Z7653 u104 104),(R Z588 u10 10)⟩,⟨Z1436,Z5113,Z1436,Z1436⟩,⟨Z2241,(R Z6004 u104 104),Z2241,Z2241⟩,⟨(R u127 Z3257 127),Z6913,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3589,Z7194,(R u65 Z31 65)⟩,⟨(R u48 (R u15 Z765 15) 48),Z4582,(R Z7811 u108 108),(R u48 (R u15 Z765 15) 48)⟩,⟨(R Z1734 u42 42),(R Z5380 u86 86),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2531 113),Z6292,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3773,Z7296,(R u65 Z233 65)⟩,⟨Z1082,Z4862,Z1082,Z1082⟩,⟨Z1897,Z5609,Z1897,Z1897⟩,⟨(R u63 Z2815 63),(R Z6560 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z429 u10 10),(R Z4080 u96 96),(R (R Z7471 u104 104) u116 116),(R Z429 u10 10)⟩,⟨(R u74 Z1328 74),(R Z5006 u96 96),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨(R u48 Z2045 48),Z5790,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3071,(R Z6772 u104 104),Z3071,Z3071⟩⟩,⟨⟨Z643,Z4330,(R Z7682 u116 116),Z643⟩,⟨Z1480,(R (R Z5147 u96 96) u126 126),Z1480,Z1480⟩,⟨Z2304,Z6058,Z2304,Z2304⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z6939 u104 104),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3637,Z7228,(R u65 Z68 65)⟩,⟨Z864,Z4676,Z864,Z864⟩,⟨Z1789,(R (R Z5411 u86 86) u126 126),Z1789,Z1789⟩,⟨(R u49 Z2551 49),Z6404,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z272,Z3854,Z7335,Z272⟩,⟨Z1171,Z4889,Z1171,Z1171⟩,⟨Z1925,Z5663,Z1925,Z1925⟩,⟨(R (R Z2883 u24 24) u54 54),(R Z6618 u116 116),(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨(R u74 Z496 74),Z4136,Z7584,(R u74 Z496 74)⟩,⟨Z1377,Z5027,Z1377,Z1377⟩,⟨(R u106 Z2115 106),Z5826,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z6826 u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R Z694 u10 10),(R Z4418 u126 126),Z7704,(R Z694 u10 10)⟩,⟨Z1503,Z5170,Z1503,Z1503⟩,⟨Z2345,Z6182,Z2345,Z2345⟩,⟨Z3380,Z6981,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3682,Z7247,(R u65 Z130 65)⟩,⟨(R Z964 u84 84),Z4745,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1820,Z5530,Z1820,Z1820⟩,⟨(R Z2645 u116 116),Z6460,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u15 Z305 15),Z3886,Z7358,(R u15 Z305 15)⟩,⟨Z1265,(R Z4940 u86 86),Z1265,Z1265⟩,⟨Z1968,(R Z5722 u96 96),Z1968,Z1968⟩,⟨(R u113 Z2955 113),(R Z6676 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z531 15),Z4172,Z7629,(R u15 Z531 15)⟩,⟨(R u20 Z1402 20),(R Z5075 u86 86),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2191,Z5966,Z2191,Z2191⟩,⟨(R Z3201 u54 54),(R (R Z6864 u104 104) u108 108),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u74 Z716 74),(R Z4470 u96 96),(R Z7727 u116 116),(R u74 Z716 74)⟩,⟨Z1519,(R Z5334 u86 86),Z1519,Z1519⟩,⟨(R u106 Z2392 106),Z6212,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3456,Z7003,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3538,Z7177,(R u65 Z19 65)⟩,⟨(R u79 Z752 79),(R Z4544 u96 96),(R Z7762 u108 108),(R u79 Z752 79)⟩,⟨(R Z1631 u24 24),(R (R Z5364 u86 86) u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2514 49),Z6262,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R Z192 u84 84),Z3739,(R (R Z7275 u104 104) u116 116),(R Z192 u84 84)⟩,⟨Z1027,Z4817,Z1027,Z1027⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),Z5564,(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R u113 Z2744 113),Z6520,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z380,Z4044,(R Z7437 u104 104),Z380⟩,⟨(R Z1314 u10 10),(R Z4980 u96 96),(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨(R Z2028 u104 104),Z5765,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3025 63),Z6753,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u74 Z593 74),(R Z4290 u86 86),(R Z7662 u108 108),(R u74 Z593 74)⟩,⟨(R Z1444 u84 84),(R Z5127 u96 96),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨Z2250,Z6016,Z2250,Z2250⟩,⟨(R u127 Z3261 127),Z6920,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3595,(R Z7199 u116 116),(R u1 Z36 1)⟩,⟨(R u79 Z785 79),Z4590,(R (R Z7831 u104 104) u116 116),(R u79 Z785 79)⟩,⟨(R u106 Z1749 106),(R Z5385 u86 86),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2535 113),Z6306,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z244,Z3797,(R Z7300 u104 104),Z244⟩,⟨(R (R Z1100 u24 24) u54 54),(R Z4867 u126 126),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z1905,Z5615,Z1905,Z1905⟩,⟨(R u127 Z2837 127),(R Z6574 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4088,Z7567,(R u74 (R u65 Z441 65) 74)⟩,⟨(R u74 Z1334 74),(R (R Z5011 u96 96) u126 126),(R u74 Z1334 74),(R u74 Z1334 74)⟩,⟨(R u48 Z2050 48),(R Z5795 u126 126),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3086,Z6782,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z648 79),Z4360,Z7689,(R u79 Z648 79)⟩,⟨Z1490,Z5152,Z1490,Z1490⟩,⟨(R Z2316 u47 47),(R Z6076 u104 104),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3318,(R Z6943 u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z88,Z3644,Z7232,Z88⟩,⟨Z889,(R Z4692 u126 126),Z889,Z889⟩,⟨Z1799,Z5418,Z1799,Z1799⟩,⟨(R u113 Z2575 113),Z6416,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z282,Z3863,Z7339,Z282⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z4897 u126 126),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z1931,Z5696,Z1931,Z1931⟩,⟨(R u118 (R u88 Z2900 88) 118),(R (R Z6634 u104 104) u108 108),(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R u106 (R u74 Z500 74) 106),Z4144,(R Z7590 u104 104),(R u106 (R u74 Z500 74) 106)⟩,⟨Z1388,Z5034,Z1388,Z1388⟩,⟨(R u106 Z2167 106),Z5855,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u63 Z3140 63),(R Z6832 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u74 Z702 74),(R Z4428 u96 96),Z7708,(R u74 Z702 74)⟩,⟨Z1507,(R Z5186 u126 126),Z1507,Z1507⟩,⟨(R u48 Z2351 48),Z6190,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3399,Z6986,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3688,Z7251,(R u20 Z153 20)⟩,⟨Z969,(R Z4757 u96 96),Z969,Z969⟩,⟨Z1824,(R Z5536 u96 96),Z1824,Z1824⟩,⟨Z2664,(R Z6476 u108 108),Z2664,Z2664⟩⟩,⟨⟨(R u79 Z328 79),(R Z3986 u86 86),(R Z7388 u108 108),(R u79 Z328 79)⟩,⟨Z1283,(R Z4944 u86 86),Z1283,Z1283⟩,⟨Z1977,(R Z5730 u96 96),Z1977,Z1977⟩,⟨Z2966,(R Z6688 u108 108),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z545 79),(R Z4186 u126 126),Z7635,(R u79 Z545 79)⟩,⟨Z1406,(R Z5079 u86 86),Z1406,Z1406⟩,⟨Z2198,Z5978,Z2198,Z2198⟩,⟨(R u63 Z3240 63),(R Z6878 u116 116),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4482,(R Z7734 u104 104),(R u15 Z727 15)⟩,⟨(R (R (R Z1548 u86 86) u96 96) u126 126),(R Z5340 u86 86),(R (R (R Z1548 u86 86) u96 96) u126 126),(R (R (R Z1548 u86 86) u96 96) u126 126)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6220,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3463,(R Z7009 u104 104),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3557,(R Z7183 u108 108),(R u65 Z23 65)⟩,⟨(R u79 Z757 79),Z4554,(R (R Z7779 u104 104) u116 116),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5370 u86 86) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2521 49),Z6272,(R u49 Z2521 49),(R u49 Z2521 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3759,(R Z7283 u108 108),(R u1 Z200 1)⟩,⟨Z1063,Z4836,Z1063,Z1063⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R Z5580 u126 126),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨(R (R u118 Z2800 118) u126 126),Z6536,(R (R u118 Z2800 118) u126 126),(R (R u118 Z2800 118) u126 126)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4058 u86 86),Z7443,(R u88 Z391 88)⟩,⟨Z1318,Z4989,Z1318,Z1318⟩,⟨Z2034,Z5776,Z2034,Z2034⟩,⟨(R u127 Z3050 127),(R Z6757 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u74 Z603 74),(R Z4306 u86 86),(R Z7669 u104 104),(R u74 Z603 74)⟩,⟨Z1452,Z5136,Z1452,Z1452⟩,⟨(R u48 Z2260 48),Z6034,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u63 Z3266 63),Z6924,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3616,Z7218,(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4616,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u106 Z1753 106),(R Z5391 u86 86),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2539 113),Z6320,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨Z262,Z3829,Z7306,Z262⟩,⟨Z1142,Z4873,Z1142,Z1142⟩,⟨Z1913,Z5629,Z1913,Z1913⟩,⟨(R u127 Z2847 127),Z6588,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4104,Z7572,(R u65 Z450 65)⟩,⟨Z1356,Z5016,Z1356,Z1356⟩,⟨Z2096,(R Z5806 u126 126),Z2096,Z2096⟩,⟨Z3096,(R Z6790 u116 116),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z659 79),(R Z4380 u96 96),(R Z7694 u116 116),(R u79 Z659 79)⟩,⟨Z1494,Z5157,Z1494,Z1494⟩,⟨Z2327,Z6088,Z2327,Z2327⟩,⟨Z3324,(R Z6968 u116 116),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3661,Z7237,(R u65 Z115 65)⟩,⟨(R Z914 u84 84),Z4724,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1810,Z5464,Z1810,Z1810⟩,⟨(R u49 Z2597 49),(R Z6432 u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z291,Z3873,(R Z7346 u104 104),Z291⟩,⟨Z1236,Z4912,Z1236,Z1236⟩,⟨Z1939,(R Z5709 u96 96),Z1939,Z1939⟩,⟨(R u49 Z2921 49),(R (R Z6644 u104 104) u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u106 (R u74 Z504 74) 106),Z4153,Z7599,(R u106 (R u74 Z504 74) 106)⟩,⟨Z1393,(R Z5046 u126 126),Z1393,Z1393⟩,⟨(R u106 (R u74 Z2171 74) 106),Z5886,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R u127 Z3165 127),Z6839,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z706,Z4448,(R Z7714 u104 104),Z706⟩,⟨Z1511,(R Z5317 u86 86),Z1511,Z1511⟩,⟨(R u48 Z2362 48),Z6196,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3434,Z6991,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3694,Z7257,(R u20 Z161 20)⟩,⟨(R u20 Z978 20),Z4766,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1828,Z5543,Z1828,Z1828⟩,⟨Z2668,Z6490,Z2668,Z2668⟩⟩,⟨⟨(R u79 Z340 79),Z4002,(R Z7396 u116 116),(R u79 Z340 79)⟩,⟨Z1288,(R Z4950 u86 86),Z1288,Z1288⟩,⟨Z1983,(R Z5745 u96 96),Z1983,Z1983⟩,⟨(R Z2989 u42 42),(R Z6708 u116 116),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4260 u86 86),(R Z7640 u116 116),(R u79 Z556 79)⟩,⟨Z1410,(R Z5085 u86 86),Z1410,Z1410⟩,⟨(R Z2214 u47 47),Z5988,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u127 Z3249 127),Z6905,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4510 u126 126),Z7740,(R u15 Z735 15)⟩,⟨(R (R (R Z1552 u86 86) u96 96) u126 126),(R Z5344 u86 86),(R (R (R Z1552 u86 86) u96 96) u126 126),(R (R (R Z1552 u86 86) u96 96) u126 126)⟩,⟨(R u48 Z2468 48),Z6232,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3493,(R (R Z7017 u104 104) u108 108),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3566,Z7190,(R u65 Z27 65)⟩,⟨(R u15 Z761 15),Z4566,(R Z7795 u116 116),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5374 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2527 113),Z6280,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3763,Z7289,(R u65 Z225 65)⟩,⟨(R Z1072 u86 86),(R Z4853 u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1885,(R Z5599 u96 96),Z1885,Z1885⟩,⟨(R (R u118 (R Z2804 u86 86) 118) u126 126),Z6548,(R (R u118 (R Z2804 u86 86) 118) u126 126),(R (R u118 (R Z2804 u86 86) 118) u126 126)⟩⟩,⟨⟨Z406,Z4070,(R Z7450 u116 116),Z406⟩,⟨(R u74 Z1324 74),Z5000,(R u74 Z1324 74),(R u74 Z1324 74)⟩,⟨(R u48 Z2039 48),(R Z5782 u126 126),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u127 Z3061 127),Z6763,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z618,Z4316,(R Z7675 u116 116),Z618⟩,⟨Z1470,(R Z5140 u96 96),Z1470,Z1470⟩,⟨Z2300,Z6044,Z2300,Z2300⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z6929 u116 116),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3620,(R Z7222 u108 108),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4640,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1770,(R Z5405 u86 86),Z1770,Z1770⟩,⟨(R u49 Z2544 49),(R Z6332 u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z268,Z3842,Z7331,Z268⟩,⟨(R u88 Z1158 88),Z4878,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1920,(R Z5655 u96 96),Z1920,Z1920⟩,⟨Z2855,(R Z6604 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u106 (R u74 Z489 74) 106),(R Z4118 u126 126),Z7580,(R u106 (R u74 Z489 74) 106)⟩,⟨Z1370,Z5021,Z1370,Z1370⟩,⟨(R Z2108 u42 42),(R Z5815 u126 126),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z3119 u116 116),Z6819,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z679,Z4402,Z7699,Z679⟩,⟨Z1499,Z5163,Z1499,Z1499⟩,⟨Z2341,Z6170,Z2341,Z2341⟩,⟨Z3352,(R Z6975 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3668,(R Z7241 u104 104),(R u65 Z126 65)⟩,⟨Z943,Z4737,Z943,Z943⟩,⟨Z1815,(R Z5510 u96 96),Z1815,Z1815⟩,⟨(R u113 Z2633 113),Z6448,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z297 u86 86),Z3879,Z7352,(R Z297 u86 86)⟩,⟨Z1260,(R Z4920 u126 126),Z1260,Z1260⟩,⟨Z1957,(R Z5715 u96 96),Z1957,Z1957⟩,⟨(R u113 Z2946 113),(R Z6664 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z518 15),Z4158,(R (R Z7615 u104 104) u116 116),(R u15 Z518 15)⟩,⟨Z1398,(R Z5055 u126 126),Z1398,Z1398⟩,⟨(R u106 (R u74 Z2181 74) 106),Z5954,(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,⟨Z3196,(R Z6845 u116 116),Z3196,Z3196⟩⟩,⟨⟨(R u74 Z710 74),Z4462,(R Z7720 u116 116),(R u74 Z710 74)⟩,⟨Z1515,(R Z5327 u86 86),Z1515,Z1515⟩,⟨(R Z2373 u42 42),Z6204,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨Z3445,Z6995,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z178,Z3704,(R Z7262 u116 116),Z178⟩,⟨(R u20 Z985 20),(R Z4791 u86 86),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1832,Z5549,Z1832,Z1832⟩,⟨(R u49 Z2719 49),Z6497,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z346 79),Z4012,Z7424,(R u79 Z346 79)⟩,⟨Z1293,Z4966,Z1293,Z1293⟩,⟨(R Z1999 u47 47),Z5753,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨Z2995,Z6719,Z2995,Z2995⟩⟩,⟨⟨Z574,(R (R Z4270 u86 86) u96 96),(R Z7645 u104 104),Z574⟩,⟨(R u20 Z1414 20),Z5103,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R Z2236 u108 108),Z5996,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3253 127),Z6909,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4520 u96 96),Z7744,(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5352 u86 86) u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u48 (R Z2475 u47 47) 48),Z6244,(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,⟨Z3510,(R Z7024 u116 116),Z3510,Z3510⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3528,(R Z7035 u116 116),(R u1 Z5 1)⟩,⟨(R u79 Z749 79),(R Z4534 u96 96),(R Z7754 u108 108),(R u79 Z749 79)⟩,⟨(R Z1628 u24 24),(R Z5361 u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2509 49),Z6254,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨Z189,Z3724,(R Z7269 u116 116),Z189⟩,⟨Z1023,Z4811,Z1023,Z1023⟩,⟨Z1837,Z5557,Z1837,Z1837⟩,⟨(R u113 Z2738 113),(R Z6514 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z377 u24 24),Z4030,Z7433,(R Z377 u24 24)⟩,⟨Z1303,Z4976,Z1303,Z1303⟩,⟨(R Z2024 u104 104),(R Z5760 u126 126),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z3013 u126 126),Z6748,(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨(R Z589 u10 10),(R Z4278 u86 86),(R Z7655 u108 108),(R Z589 u10 10)⟩,⟨(R (R Z1441 u84 84) u96 96),(R Z5114 u126 126),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R u48 Z2247 48),Z6008,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u127 Z3258 127),(R Z6914 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,(R Z7195 u104 104),(R u65 Z32 65)⟩,⟨(R u15 Z766 15),Z4584,(R (R (R Z7824 u104 104) u108 108) u116 116),(R u15 Z766 15)⟩,⟨Z1735,(R (R Z5381 u86 86) u126 126),Z1735,Z1735⟩,⟨(R u113 Z2532 113),Z6300,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3774,Z7297,(R u65 Z237 65)⟩,⟨Z1084,Z4863,Z1084,Z1084⟩,⟨Z1899,Z5611,Z1899,Z1899⟩,⟨(R u63 Z2821 63),Z6566,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4082,(R (R Z7480 u108 108) u116 116),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u74 Z1330 74),(R Z5007 u96 96),(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨(R u48 Z2047 48),Z5791,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3082,(R Z6774 u108 108),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z645 79),Z4332,Z7684,(R u79 Z645 79)⟩,⟨Z1481,Z5148,Z1481,Z1481⟩,⟨Z2312,Z6060,Z2312,Z2312⟩,⟨(R u127 Z3295 127),Z6940,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3639,Z7229,(R u74 (R u65 Z69 65) 74)⟩,⟨(R u20 Z875 20),Z4684,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1796,(R Z5415 u86 86),Z1796,Z1796⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6408,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨Z273,Z3858,(R Z7336 u104 104),Z273⟩,⟨Z1181,Z4892,Z1181,Z1181⟩,⟨Z1926,Z5664,Z1926,Z1926⟩,⟨(R Z2884 u24 24),(R Z6620 u116 116),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u74 Z497 74),Z4138,(R Z7585 u116 116),(R u74 Z497 74)⟩,⟨Z1381,(R Z5028 u126 126),Z1381,Z1381⟩,⟨(R u106 Z2116 106),Z5830,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3124,Z6829,Z3124,Z3124⟩⟩,⟨⟨Z695,(R Z4420 u126 126),(R Z7705 u104 104),Z695⟩,⟨Z1504,(R Z5171 u126 126),Z1504,Z1504⟩,⟨Z2347,Z6184,Z2347,Z2347⟩,⟨Z3392,Z6982,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z141,Z3683,Z7248,Z141⟩,⟨(R Z965 u84 84),Z4749,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1821,(R Z5531 u126 126),Z1821,Z1821⟩,⟨(R u20 Z2656 20),Z6464,(R u20 Z2656 20),(R u20 Z2656 20)⟩⟩,⟨⟨(R u15 Z308 15),Z3976,(R Z7359 u116 116),(R u15 Z308 15)⟩,⟨Z1267,(R (R Z4941 u86 86) u96 96),Z1267,Z1267⟩,⟨(R u118 Z1969 118),(R Z5723 u96 96),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u113 Z2956 113),(R (R Z6678 u108 108) u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z539 79),Z4178,(R Z7631 u116 116),(R u79 Z539 79)⟩,⟨(R u20 Z1403 20),(R Z5076 u86 86),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2192,Z5968,Z2192,Z2192⟩,⟨(R Z3203 u54 54),(R (R Z6866 u104 104) u116 116),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z717,(R Z4472 u96 96),Z7729,Z717⟩,⟨Z1520,(R Z5337 u86 86),Z1520,Z1520⟩,⟨(R (R Z2398 u112 112) u126 126),(R Z6214 u108 108),(R (R Z2398 u112 112) u126 126),(R (R Z2398 u112 112) u126 126)⟩,⟨Z3458,(R Z7004 u108 108),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3540,Z7178,(R u65 Z20 65)⟩,⟨(R u79 Z753 79),(R Z4548 u96 96),(R Z7763 u116 116),(R u79 Z753 79)⟩,⟨Z1659,(R (R Z5365 u86 86) u96 96),Z1659,Z1659⟩,⟨(R u49 Z2515 49),Z6264,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R Z193 u84 84),Z3745,(R Z7277 u104 104),(R Z193 u84 84)⟩,⟨Z1046,Z4818,Z1046,Z1046⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5565 u126 126),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u113 Z2745 113),(R Z6522 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4046 u126 126),(R Z7439 u108 108),(R u88 Z382 88)⟩,⟨Z1315,Z4981,Z1315,Z1315⟩,⟨Z2029,Z5766,Z2029,Z2029⟩,⟨(R u63 Z3037 63),Z6754,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u74 Z594 74),(R Z4292 u86 86),(R Z7664 u116 116),(R u74 Z594 74)⟩,⟨(R (R Z1445 u84 84) u96 96),Z5128,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2251,(R Z6018 u116 116),Z2251,Z2251⟩,⟨(R u127 Z3263 127),Z6921,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,Z7215,(R u1 Z38 1)⟩,⟨(R u79 Z786 79),Z4592,(R Z7836 u108 108),(R u79 Z786 79)⟩,⟨Z1750,(R Z5387 u86 86),Z1750,Z1750⟩,⟨(R u113 Z2536 113),Z6308,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z247,Z3823,Z7301,Z247⟩,⟨(R (R Z1102 u24 24) u54 54),Z4868,(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨Z1906,(R Z5616 u126 126),Z1906,Z1906⟩,⟨(R u127 Z2840 127),(R Z6576 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4092,Z7568,(R u65 Z446 65)⟩,⟨Z1336,Z5012,Z1336,Z1336⟩,⟨Z2053,Z5802,Z2053,Z2053⟩,⟨Z3087,Z6783,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z656 79),Z4364,(R Z7690 u104 104),(R u79 Z656 79)⟩,⟨Z1491,Z5154,Z1491,Z1491⟩,⟨(R Z2318 u47 47),Z6080,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3320,Z6959,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3645,(R Z7233 u108 108),(R u1 Z91 1)⟩,⟨(R (R Z911 u84 84) u86 86),Z4700,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1800,Z5419,Z1800,Z1800⟩,⟨(R u113 Z2576 113),Z6420,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨Z284,Z3864,(R Z7340 u116 116),Z284⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4905 u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z1933,(R Z5701 u126 126),Z1933,Z1933⟩,⟨Z2912,(R (R Z6636 u104 104) u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u106 (R u74 Z501 74) 106),(R Z4146 u96 96),Z7591,(R u106 (R u74 Z501 74) 106)⟩,⟨Z1389,(R Z5035 u126 126),Z1389,Z1389⟩,⟨(R u106 Z2168 106),(R Z5856 u126 126),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3162 127),(R Z6834 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u74 Z703 74),Z4432,(R Z7709 u116 116),(R u74 Z703 74)⟩,⟨Z1508,(R Z5192 u126 126),Z1508,Z1508⟩,⟨(R u48 Z2352 48),Z6192,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3403,(R Z6987 u108 108),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3689,(R Z7252 u108 108),(R u20 Z158 20)⟩,⟨(R u20 Z972 20),Z4758,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1825,(R Z5540 u96 96),Z1825,Z1825⟩,⟨(R u20 Z2665 20),Z6480,(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨(R u79 Z331 79),Z3992,(R (R Z7389 u108 108) u116 116),(R u79 Z331 79)⟩,⟨Z1285,(R Z4946 u86 86),Z1285,Z1285⟩,⟨Z1978,(R (R Z5731 u96 96) u126 126),Z1978,Z1978⟩,⟨Z2976,(R Z6692 u116 116),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z550 79),(R Z4188 u126 126),(R Z7636 u104 104),(R u79 Z550 79)⟩,⟨Z1407,(R Z5080 u86 86),Z1407,Z1407⟩,⟨Z2204,Z5980,Z2204,Z2204⟩,⟨(R u63 Z3241 63),(R Z6882 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4492,Z7735,(R u15 Z728 15)⟩,⟨(R (R Z1549 u96 96) u126 126),(R (R Z5341 u86 86) u96 96),(R (R Z1549 u96 96) u126 126),(R (R Z1549 u96 96) u126 126)⟩,⟨(R u48 Z2465 48),(R Z6222 u116 116),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3465,(R Z7011 u108 108),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3560,Z7184,(R u65 Z24 65)⟩,⟨Z758,Z4556,Z7786,Z758⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5371 u86 86) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),(R Z6274 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3760,(R (R Z7284 u108 108) u116 116),(R u1 Z201 1)⟩,⟨Z1069,(R Z4849 u96 96),Z1069,Z1069⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),Z5584,(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨(R (R u118 (R Z2801 u86 86) 118) u126 126),Z6540,(R (R u118 (R Z2801 u86 86) 118) u126 126),(R (R u118 (R Z2801 u86 86) 118) u126 126)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4060 u86 86),Z7444,(R u88 Z393 88)⟩,⟨(R u74 Z1320 74),(R Z4991 u96 96),(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨(R u48 Z2035 48),Z5777,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u127 Z3051 127),(R Z6759 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u74 Z605 74),(R Z4308 u86 86),(R (R Z7670 u104 104) u116 116),(R u74 Z605 74)⟩,⟨Z1455,(R Z5137 u126 126),Z1455,Z1455⟩,⟨(R u48 Z2261 48),Z6036,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z6925 u104 104),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3617,Z7219,(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4620 u126 126),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u106 Z1755 106),(R Z5394 u86 86),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2540 113),(R Z6324 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z263,Z3830,Z7320,Z263⟩,⟨(R Z1153 u24 24),Z4874,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1917,Z5645,Z1917,Z1917⟩,⟨(R u127 Z2849 127),(R Z6590 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4112,(R Z7573 u108 108),(R u65 Z452 65)⟩,⟨Z1364,Z5018,Z1364,Z1364⟩,⟨Z2099,Z5808,Z2099,Z2099⟩,⟨Z3101,Z6809,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z660 79),Z4384,Z7696,(R u79 Z660 79)⟩,⟨Z1495,Z5159,Z1495,Z1495⟩,⟨Z2329,(R Z6090 u116 116),Z2329,Z2329⟩,⟨Z3326,Z6971,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3663,Z7238,(R u65 Z116 65)⟩,⟨(R Z915 u86 86),(R Z4728 u126 126),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1812,Z5465,Z1812,Z1812⟩,⟨(R u49 Z2598 49),Z6436,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3874,(R Z7348 u108 108),(R Z294 u86 86)⟩,⟨Z1238,Z4915,Z1238,Z1238⟩,⟨Z1942,(R Z5711 u96 96),Z1942,Z1942⟩,⟨(R u49 Z2932 49),(R Z6654 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u106 (R u74 Z505 74) 106),Z4154,Z7604,(R u106 (R u74 Z505 74) 106)⟩,⟨Z1394,Z5049,Z1394,Z1394⟩,⟨(R u106 (R u74 Z2172 74) 106),Z5910,(R u106 (R u74 Z2172 74) 106),(R u106 (R u74 Z2172 74) 106)⟩,⟨(R u127 Z3166 127),Z6840,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z707,Z4450,(R (R Z7715 u104 104) u116 116),Z707⟩,⟨Z1512,(R Z5318 u86 86),Z1512,Z1512⟩,⟨(R u48 Z2363 48),Z6198,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3436,Z6992,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z163,Z3697,(R Z7258 u104 104),Z163⟩,⟨(R u20 Z979 20),(R Z4767 u126 126),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1829,Z5545,Z1829,Z1829⟩,⟨Z2700,Z6492,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z341 79),(R Z4006 u96 96),Z7411,(R u79 Z341 79)⟩,⟨Z1289,(R (R Z4951 u86 86) u126 126),Z1289,Z1289⟩,⟨Z1989,(R Z5750 u96 96),Z1989,Z1989⟩,⟨(R Z2990 u42 42),Z6714,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4262 u86 86),Z7642,(R u79 Z557 79)⟩,⟨(R u20 Z1411 20),(R Z5086 u86 86),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2229,Z5990,Z2229,Z2229⟩,⟨(R u127 Z3250 127),Z6906,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4512 u126 126),(R Z7741 u104 104),(R (R u15 Z741 15) u47 47)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5349 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u48 Z2469 48),Z6234,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3495,(R Z7018 u104 104),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3572,Z7191,(R u65 Z28 65)⟩,⟨(R u48 (R u15 Z762 15) 48),Z4568,(R (R Z7798 u104 104) u108 108),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5376 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2528 113),(R Z6282 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3764,(R Z7291 u116 116),(R u65 Z226 65)⟩,⟨(R Z1074 u86 86),(R Z4857 u96 96),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1893,(R Z5605 u96 96),Z1893,Z1893⟩,⟨(R (R u118 (R Z2805 u86 86) 118) u126 126),(R Z6552 u108 108),(R (R u118 (R Z2805 u86 86) 118) u126 126),(R (R u118 (R Z2805 u86 86) 118) u126 126)⟩⟩,⟨⟨(R u1 Z421 1),Z4072,(R Z7458 u116 116),(R u1 Z421 1)⟩,⟨Z1325,(R Z5002 u96 96),Z1325,Z1325⟩,⟨Z2040,Z5786,Z2040,Z2040⟩,⟨(R u127 Z3062 127),Z6764,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4322,(R Z7678 u108 108),(R u15 Z621 15)⟩,⟨Z1471,(R Z5142 u96 96),Z1471,Z1471⟩,⟨Z2301,Z6052,Z2301,Z2301⟩,⟨(R u63 Z3271 63),Z6935,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3632,Z7223,(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4642,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1783,(R Z5406 u86 86),Z1783,Z1783⟩,⟨(R u49 Z2545 49),Z6336,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z269,Z3847,Z7332,Z269⟩,⟨(R u88 Z1159 88),Z4880,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1922,(R Z5660 u96 96),Z1922,Z1922⟩,⟨Z2859,(R Z6610 u108 108),Z2859,Z2859⟩⟩,⟨⟨(R u74 Z491 74),(R Z4120 u126 126),(R Z7581 u104 104),(R u74 Z491 74)⟩,⟨Z1371,Z5023,Z1371,Z1371⟩,⟨(R u106 Z2110 106),(R Z5816 u126 126),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z3120 u108 108),(R Z6822 u104 104),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z686,Z4404,(R Z7700 u108 108),Z686⟩,⟨Z1500,(R Z5164 u126 126),Z1500,Z1500⟩,⟨Z2342,Z6172,Z2342,Z2342⟩,⟨Z3372,(R Z6977 u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3670,(R Z7243 u108 108),(R u65 Z127 65)⟩,⟨Z960,(R Z4740 u96 96),Z960,Z960⟩,⟨Z1817,Z5512,Z1817,Z1817⟩,⟨(R u113 Z2634 113),Z6450,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z298 u86 86),Z3880,Z7354,(R Z298 u86 86)⟩,⟨Z1261,(R Z4937 u86 86),Z1261,Z1261⟩,⟨(R u118 Z1958 118),(R (R Z5716 u96 96) u126 126),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u113 Z2947 113),Z6669,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z519 15),Z4160,(R Z7623 u108 108),(R u15 Z519 15)⟩,⟨(R u20 Z1399 20),(R Z5056 u126 126),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u106 (R u74 Z2182 74) 106),Z5956,(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨(R Z3198 u54 54),(R Z6849 u104 104),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z711,Z4464,(R Z7723 u108 108),Z711⟩,⟨Z1516,(R Z5328 u86 86),Z1516,Z1516⟩,⟨(R u106 Z2379 106),(R Z6206 u104 104),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3449,(R Z6996 u108 108),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z180,Z3706,Z7264,Z180⟩,⟨(R u20 Z986 20),(R Z4793 u86 86),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1833,(R Z5550 u126 126),Z1833,Z1833⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6500,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨Z353,Z4014,Z7426,Z353⟩,⟨Z1295,(R Z4968 u96 96),Z1295,Z1295⟩,⟨(R Z2001 u47 47),Z5755,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u106 Z3005 106),Z6720,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z585,(R (R Z4271 u86 86) u96 96),(R Z7647 u108 108),Z585⟩,⟨Z1423,(R Z5104 u96 96),Z1423,Z1423⟩,⟨(R Z2237 u108 108),Z5998,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3254 127),(R Z6910 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4522 u96 96),(R Z7745 u116 116),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5353 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u48 (R Z2476 u47 47) 48),Z6246,(R u48 (R Z2476 u47 47) 48),(R u48 (R Z2476 u47 47) 48)⟩,⟨Z3517,Z7026,Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3533,Z7173,(R u1 Z9 1)⟩,⟨(R u79 Z750 79),(R Z4536 u96 96),Z7758,(R u79 Z750 79)⟩,⟨Z1629,(R (R Z5362 u86 86) u126 126),Z1629,Z1629⟩,⟨(R u49 Z2510 49),Z6256,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3733,(R (R Z7273 u104 104) u108 108),(R Z190 u84 84)⟩,⟨Z1025,(R Z4815 u96 96),Z1025,Z1025⟩,⟨Z1838,(R Z5558 u126 126),Z1838,Z1838⟩,⟨(R u113 Z2739 113),(R Z6516 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z378 u24 24),Z4032,Z7434,(R Z378 u24 24)⟩,⟨Z1306,Z4977,Z1306,Z1306⟩,⟨(R Z2025 u104 104),Z5762,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3018,Z6749,Z3018,Z3018⟩⟩,⟨⟨Z590,(R Z4282 u86 86),(R Z7657 u116 116),Z590⟩,⟨(R (R Z1442 u84 84) u96 96),Z5117,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u48 Z2248 48),(R Z6010 u108 108),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u127 Z3259 127),Z6917,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3593,(R Z7197 u108 108),(R u65 Z34 65)⟩,⟨(R u48 (R u15 Z767 15) 48),(R Z4586 u126 126),(R (R Z7826 u104 104) u108 108),(R u48 (R u15 Z767 15) 48)⟩,⟨(R Z1736 u42 42),(R Z5382 u86 86),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2533 113),Z6302,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3793,Z7298,(R u65 Z238 65)⟩,⟨Z1093,Z4865,Z1093,Z1093⟩,⟨Z1900,Z5612,Z1900,Z1900⟩,⟨(R u63 Z2826 63),Z6568,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4084,(R Z7482 u108 108),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u74 Z1331 74),(R Z5009 u96 96),(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨(R u48 Z2048 48),Z5793,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3083,Z6775,Z3083,Z3083⟩⟩,⟨⟨(R u79 Z646 79),Z4338,(R Z7686 u116 116),(R u79 Z646 79)⟩,⟨Z1482,Z5149,Z1482,Z1482⟩,⟨Z2313,Z6064,Z2313,Z2313⟩,⟨(R (R (R Z3316 u96 96) u112 112) u126 126),(R Z6941 u108 108),(R (R (R Z3316 u96 96) u112 112) u126 126),(R (R (R Z3316 u96 96) u112 112) u126 126)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3641,Z7230,(R u74 (R u65 Z70 65) 74)⟩,⟨(R u20 Z876 20),Z4686,(R u20 Z876 20),(R u20 Z876 20)⟩,⟨Z1797,(R (R Z5416 u86 86) u126 126),Z1797,Z1797⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6410,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨Z275,Z3860,Z7337,Z275⟩,⟨(R u88 Z1218 88),(R Z4893 u126 126),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z1928,(R Z5671 u126 126),Z1928,Z1928⟩,⟨(R (R Z2885 u24 24) u54 54),Z6628,(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩⟩,⟨⟨(R u106 (R u74 Z498 74) 106),Z4140,Z7587,(R u106 (R u74 Z498 74) 106)⟩,⟨Z1382,Z5030,Z1382,Z1382⟩,⟨Z2125,Z5835,Z2125,Z2125⟩,⟨(R u63 Z3127 63),Z6830,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z696 u10 10),Z4422,Z7706,(R Z696 u10 10)⟩,⟨Z1505,Z5181,Z1505,Z1505⟩,⟨Z2348,Z6186,Z2348,Z2348⟩,⟨Z3395,Z6983,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3684,Z7249,(R u20 Z147 20)⟩,⟨(R Z966 u84 84),(R Z4750 u126 126),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1822,(R Z5532 u96 96),Z1822,Z1822⟩,⟨(R u20 Z2657 20),Z6472,(R u20 Z2657 20),(R u20 Z2657 20)⟩⟩,⟨⟨(R u15 Z309 15),Z3978,(R (R Z7378 u104 104) u108 108),(R u15 Z309 15)⟩,⟨Z1273,(R Z4942 u86 86),Z1273,Z1273⟩,⟨(R u118 Z1970 118),(R (R Z5724 u96 96) u126 126),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u113 Z2958 113),(R (R Z6680 u108 108) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z543 79),Z4180,Z7633,(R u79 Z543 79)⟩,⟨Z1404,(R (R Z5077 u86 86) u96 96),Z1404,Z1404⟩,⟨Z2193,Z5970,Z2193,Z2193⟩,⟨(R u63 Z3233 63),(R Z6869 u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z721,Z4474,(R Z7731 u116 116),Z721⟩,⟨Z1532,(R Z5338 u86 86),Z1532,Z1532⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6216 u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3460,(R Z7006 u116 116),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3542,Z7180,(R u65 Z21 65)⟩,⟨(R u79 Z754 79),(R (R Z4550 u96 96) u126 126),Z7775,(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5367 u86 86) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2518 49),(R Z6266 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨Z194,Z3756,(R Z7278 u108 108),Z194⟩,⟨Z1048,Z4824,Z1048,Z1048⟩,⟨(R (R Z1867 u104 104) u116 116),Z5575,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u118 Z2782 118),(R Z6524 u116 116),(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4048 u126 126),Z7440,(R u88 Z385 88)⟩,⟨Z1316,Z4982,Z1316,Z1316⟩,⟨(R u48 Z2032 48),(R Z5767 u126 126),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u127 Z3045 127),Z6755,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z599,(R Z4294 u86 86),Z7666,Z599⟩,⟨(R (R Z1446 u84 84) u96 96),Z5129,(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨Z2252,(R Z6020 u116 116),Z2252,Z2252⟩,⟨Z3264,Z6922,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,Z7216,(R u1 Z39 1)⟩,⟨(R u79 Z789 79),Z4600,(R (R Z7843 u108 108) u116 116),(R u79 Z789 79)⟩,⟨Z1751,(R Z5388 u86 86),Z1751,Z1751⟩,⟨(R u113 Z2537 113),Z6312,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z250,Z3826,(R Z7302 u108 108),Z250⟩,⟨Z1129,Z4870,Z1129,Z1129⟩,⟨Z1911,Z5622,Z1911,Z1911⟩,⟨(R u127 Z2841 127),Z6580,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4098,Z7569,(R u65 Z447 65)⟩,⟨Z1341,Z5013,Z1341,Z1341⟩,⟨Z2083,Z5804,Z2083,Z2083⟩,⟨Z3091,Z6785,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z657 79),(R Z4366 u126 126),Z7691,(R u79 Z657 79)⟩,⟨Z1492,Z5155,Z1492,Z1492⟩,⟨(R Z2319 u47 47),(R Z6082 u108 108),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3321,Z6962,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3647,Z7234,(R u1 Z92 1)⟩,⟨(R (R Z912 u84 84) u86 86),Z4704,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1808,Z5422,Z1808,Z1808⟩,⟨(R u113 Z2577 113),Z6428,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z286,Z3866,Z7342,Z286⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z4910 u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z1935,(R Z5707 u126 126),Z1935,Z1935⟩,⟨(R u49 Z2917 49),(R Z6640 u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u74 Z502 74),(R Z4148 u96 96),(R Z7592 u108 108),(R u74 Z502 74)⟩,⟨Z1390,Z5042,Z1390,Z1390⟩,⟨(R u106 (R u74 Z2169 74) 106),(R Z5862 u126 126),(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨(R u127 Z3163 127),Z6835,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u74 Z704 74),Z4438,(R Z7712 u104 104),(R u74 Z704 74)⟩,⟨Z1509,(R Z5315 u86 86),Z1509,Z1509⟩,⟨Z2356,Z6193,Z2356,Z2356⟩,⟨Z3432,Z6988,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z159,Z3690,Z7253,Z159⟩,⟨(R u20 Z973 20),Z4759,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1826,(R (R Z5541 u96 96) u126 126),Z1826,Z1826⟩,⟨(R u20 Z2666 20),(R Z6482 u116 116),(R u20 Z2666 20),(R u20 Z2666 20)⟩⟩,⟨⟨(R u79 Z334 79),Z3996,(R Z7391 u108 108),(R u79 Z334 79)⟩,⟨Z1286,(R Z4947 u86 86),Z1286,Z1286⟩,⟨Z1980,(R Z5741 u96 96),Z1980,Z1980⟩,⟨Z2978,Z6700,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z551 79),(R Z4254 u86 86),(R Z7638 u108 108),(R u79 Z551 79)⟩,⟨(R u20 Z1408 20),(R Z5082 u86 86),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R Z2210 u47 47),Z5984,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u63 (R Z3247 u47 47) 63),Z6901,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4494,(R Z7736 u108 108),(R u15 Z731 15)⟩,⟨(R (R (R Z1550 u86 86) u96 96) u126 126),(R Z5342 u86 86),(R (R (R Z1550 u86 86) u96 96) u126 126),(R (R (R Z1550 u86 86) u96 96) u126 126)⟩,⟨(R u48 Z2466 48),(R Z6224 u116 116),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3488,Z7012,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3561,(R Z7185 u116 116),(R u65 Z25 65)⟩,⟨(R u15 Z759 15),Z4558,(R (R Z7788 u108 108) u116 116),(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5372 u86 86) u96 96) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2525 113),(R Z6276 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3761,(R Z7286 u108 108),(R u1 Z213 1)⟩,⟨(R Z1070 u86 86),(R Z4850 u96 96),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1871,(R Z5586 u126 126),Z1871,Z1871⟩,⟨(R u118 (R Z2802 u86 86) 118),(R Z6544 u104 104),(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩⟩,⟨⟨(R u88 Z396 88),Z4064,(R Z7446 u104 104),(R u88 Z396 88)⟩,⟨(R u74 Z1322 74),Z4992,(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2036,(R Z5778 u126 126),Z2036,Z2036⟩,⟨(R u127 Z3056 127),Z6760,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z608,(R (R Z4310 u86 86) u126 126),(R Z7672 u104 104),Z608⟩,⟨Z1464,(R Z5138 u96 96),Z1464,Z1464⟩,⟨Z2262,Z6038,Z2262,Z2262⟩,⟨(R u63 Z3268 63),Z6926,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3618,(R Z7220 u104 104),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4628,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1761,(R Z5395 u86 86),Z1761,Z1761⟩,⟨Z2541,Z6328,Z2541,Z2541⟩⟩,⟨⟨Z264,Z3831,Z7321,Z264⟩,⟨(R Z1154 u24 24),(R Z4875 u126 126),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1918,(R Z5653 u96 96),Z1918,Z1918⟩,⟨(R u127 Z2850 127),(R Z6592 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u74 Z486 74),Z4114,(R Z7575 u116 116),(R u74 Z486 74)⟩,⟨Z1366,Z5019,Z1366,Z1366⟩,⟨(R Z2104 u42 42),Z5809,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3110,Z6817,Z3110,Z3110⟩⟩,⟨⟨Z669,Z4392,Z7697,Z669⟩,⟨Z1496,Z5160,Z1496,Z1496⟩,⟨Z2331,(R Z6092 u116 116),Z2331,Z2331⟩,⟨Z3327,Z6972,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3665,Z7239,(R u65 Z117 65)⟩,⟨Z917,(R Z4732 u126 126),Z917,Z917⟩,⟨Z1813,(R Z5472 u126 126),Z1813,Z1813⟩,⟨(R u49 Z2610 49),(R Z6438 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z295,Z3875,Z7349,Z295⟩,⟨Z1257,Z4916,Z1257,Z1257⟩,⟨(R Z1948 u54 54),(R Z5712 u96 96),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u113 Z2940 113),(R Z6656 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u74 Z506 74),Z4155,Z7611,(R u74 Z506 74)⟩,⟨Z1395,(R Z5050 u126 126),Z1395,Z1395⟩,⟨(R u106 Z2179 106),Z5914,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R Z3175 u126 126),(R Z6841 u104 104),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u74 Z708 74),Z4452,(R Z7717 u104 104),(R u74 Z708 74)⟩,⟨Z1513,(R Z5325 u86 86),Z1513,Z1513⟩,⟨(R u48 Z2364 48),Z6200,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3437,Z6993,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z172,Z3701,Z7259,Z172⟩,⟨(R u20 Z980 20),(R Z4789 u86 86),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1830,Z5546,Z1830,Z1830⟩,⟨(R u49 Z2712 49),Z6494,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4008 u96 96),Z7417,(R u79 Z343 79)⟩,⟨Z1290,(R Z4955 u96 96),Z1290,Z1290⟩,⟨Z1990,(R (R Z5751 u96 96) u126 126),Z1990,Z1990⟩,⟨(R Z2991 u42 42),Z6715,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z562,(R Z4266 u86 86),Z7643,Z562⟩,⟨(R u20 Z1412 20),(R (R Z5087 u86 86) u126 126),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2230,Z5992,Z2230,Z2230⟩,⟨(R u127 Z3251 127),Z6907,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4514 u96 96),Z7742,(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5350 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u48 Z2471 48),Z6236,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3496,(R (R Z7019 u104 104) u116 116),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3575,Z7192,(R u65 Z29 65)⟩,⟨(R u15 Z763 15),Z4572,(R Z7799 u104 104),(R u15 Z763 15)⟩,⟨Z1712,(R Z5377 u86 86),Z1712,Z1712⟩,⟨(R u113 Z2529 113),(R Z6284 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3765,Z7294,(R u65 Z227 65)⟩,⟨Z1075,Z4859,Z1075,Z1075⟩,⟨Z1894,(R Z5606 u96 96),Z1894,Z1894⟩,⟨Z2806,Z6556,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z424 1),Z4074,(R Z7465 u116 116),(R u1 Z424 1)⟩,⟨(R u74 Z1326 74),(R Z5003 u96 96),(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨(R u48 Z2041 48),(R Z5787 u126 126),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u127 Z3063 127),Z6767,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4326 u96 96),(R (R Z7679 u108 108) u116 116),(R u15 Z622 15)⟩,⟨Z1478,(R Z5145 u96 96),Z1478,Z1478⟩,⟨Z2302,Z6054,Z2302,Z2302⟩,⟨(R u63 (R u48 Z3272 48) 63),Z6936,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3633,Z7226,(R u74 (R u65 Z66 65) 74)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4644,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1786,(R (R Z5407 u86 86) u126 126),Z1786,Z1786⟩,⟨(R u49 Z2549 49),(R Z6338 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z270,Z3848,Z7333,Z270⟩,⟨(R u88 Z1161 88),Z4881,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1923,(R Z5661 u96 96),Z1923,Z1923⟩,⟨(R (R Z2881 u24 24) u54 54),(R Z6612 u108 108),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R u106 (R u74 Z492 74) 106),(R Z4126 u86 86),Z7582,(R u106 (R u74 Z492 74) 106)⟩,⟨Z1375,Z5024,Z1375,Z1375⟩,⟨(R u106 Z2112 106),Z5823,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z6824 u108 108),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z691,Z4414,Z7701,Z691⟩,⟨Z1501,Z5166,Z1501,Z1501⟩,⟨Z2343,Z6174,Z2343,Z2343⟩,⟨Z3373,Z6978,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3672,Z7244,(R u65 Z128 65)⟩,⟨Z961,Z4742,Z961,Z961⟩,⟨Z1818,Z5515,Z1818,Z1818⟩,⟨(R u113 Z2635 113),Z6452,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z299 u86 86),Z3881,(R Z7355 u104 104),(R Z299 u86 86)⟩,⟨Z1262,(R Z4938 u86 86),Z1262,Z1262⟩,⟨(R u118 Z1960 118),(R Z5717 u96 96),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u113 Z2952 113),Z6672,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z524 15),Z4168,(R (R Z7624 u108 108) u116 116),(R u15 Z524 15)⟩,⟨Z1400,(R Z5073 u86 86),Z1400,Z1400⟩,⟨(R (R u106 Z2183 106) u108 108),Z5962,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R Z3199 u54 54),(R Z6851 u108 108),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u74 Z714 74),(R Z4466 u126 126),(R (R Z7724 u108 108) u116 116),(R u74 Z714 74)⟩,⟨Z1517,(R (R Z5329 u86 86) u96 96),Z1517,Z1517⟩,⟨(R u106 Z2381 106),(R Z6208 u104 104),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3451,Z6997,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z182,Z3716,(R Z7265 u104 104),Z182⟩,⟨(R u20 Z990 20),(R Z4796 u86 86),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1834,Z5551,Z1834,Z1834⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6504,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨Z360,Z4018,(R Z7427 u104 104),Z360⟩,⟨Z1297,Z4969,Z1297,Z1297⟩,⟨(R Z2002 u47 47),Z5756,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z3006,Z6722,Z3006,Z3006⟩⟩,⟨⟨(R Z586 u10 10),(R (R Z4272 u86 86) u96 96),Z7648,(R Z586 u10 10)⟩,⟨Z1424,Z5105,Z1424,Z1424⟩,⟨(R Z2238 u108 108),Z6000,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3255 127),Z6911,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4524 u96 96),(R (R Z7749 u104 104) u108 108),(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5354 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6248,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3521,(R Z7027 u108 108),Z3521,Z3521⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36139 ok36139)
