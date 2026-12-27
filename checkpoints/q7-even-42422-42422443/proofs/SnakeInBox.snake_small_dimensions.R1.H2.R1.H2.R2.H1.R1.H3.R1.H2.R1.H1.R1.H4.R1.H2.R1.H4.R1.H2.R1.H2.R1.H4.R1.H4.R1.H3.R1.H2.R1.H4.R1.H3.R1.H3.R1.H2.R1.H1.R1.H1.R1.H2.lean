import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s29204 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441021) (lf 1098959680723779604) (lf 90117)) (node (lf 2617548809) (lf 702640711539064848) (lf 2617548809) (lf 2617548809)) (node (lf 123709085573265) (lf 1008908577555349562) (lf 123709085573265) (lf 123709085573265)) (node (lf 8121147479) (lf 122607492366386) (lf 8121147479) (lf 8121147479))) (node (node (lf 9664798854) (lf 138551552344088) (lf 1098979471933243428) (lf 9664798854)) (node (lf 64325255864341) (lf 1116994970222805016) (lf 64325255864341) (lf 64325255864341)) (node (lf 68725987057755) (lf 1080983764853276744) (lf 68725987057755) (lf 68725987057755)) (node (lf 140754468946164) (lf 1004418179181199434) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 1220629) (lf 1080962877555081268) (lf 909828284765110314) (lf 1220629)) (node (lf 138001260109979) (lf 963856087936139292) (lf 138001260109979) (lf 138001260109979)) (node (lf 15638241477) (lf 1004418174752014344) (lf 15638241477) (lf 15638241477)) (node (lf 3293461) (lf 747672308961034248) (lf 3293461) (lf 3293461))) (node (node (lf 87971467575444) (lf 138549404860488) (lf 1098979471933538360) (lf 87971467575444)) (node (lf 1035945575865442498) (lf 819754092523339828) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7449960495) (lf 1044916484390510612) (lf 7449960495) (lf 7449960495)) (node (lf 3391821) (lf 114359141564428) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1204363) (lf 878297594512916496) (lf 882786895388966932) (lf 1204363)) (node (lf 1433647) (lf 927820693310537744) (lf 1433647) (lf 1433647)) (node (lf 12470404365078690807826) (lf 9298239979323086733370) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 13872528070710259515496) (lf 114361558097976) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 9887797112474236461066) (lf 927848736091652124) (lf 111056849027108) (lf 9887797112474236461066)) (node (lf 31339772796967) (lf 138546787188760) (lf 31339772796967) (lf 31339772796967)) (node (lf 778331) (lf 8855446073854818779212) (lf 778331) (lf 778331)) (node (lf 2056439) (lf 122609640112210) (lf 2056439) (lf 2056439))) (node (node (lf 5838675991) (lf 1008906383028650038) (lf 1044946171204288554) (lf 5838675991)) (node (lf 1564735) (lf 8265060165114212745244) (lf 1564735) (lf 1564735)) (node (lf 16577781927) (lf 105014500835340) (lf 16577781927) (lf 16577781927)) (node (lf 3522847) (lf 801715506637062152) (lf 3522847) (lf 3522847))) (node (node (lf 1319055) (lf 1008919577168183374) (lf 134154378182716) (lf 1319055)) (node (lf 58829979639883) (lf 963869282075672628) (lf 58829979639883) (lf 58829979639883)) (node (lf 1657395039200723048) (lf 107758515421220) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3539287) (lf 882796790993436684) (lf 3539287) (lf 3539287)))) (node (node (node (lf 4630814725) (lf 1080953530431176720) (lf 1098992668220751892) (lf 4630814725)) (node (lf 32439284441139) (lf 837755296490422296) (lf 32439284441139) (lf 32439284441139)) (node (lf 1761367) (lf 1135019264605519936) (lf 1761367) (lf 1761367)) (node (lf 17249018089) (lf 122609640030268) (lf 17249018089) (lf 17249018089))) (node (node (lf 11745222791) (lf 819750800632234030) (lf 945847186716180518) (lf 11745222791)) (node (lf 35737953558581) (lf 1135030259721961496) (lf 35737953558581) (lf 35737953558581)) (node (lf 1153045214564843680) (lf 9298276037806919712880) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 8658034753) (lf 114358336192520) (lf 8658034753) (lf 8658034753))) (node (node (lf 10330428900450345598984) (lf 1008913531397734458) (lf 882803389674061874) (lf 10330428900450345598984)) (node (lf 614467) (lf 9150666010240467468316) (lf 614467) (lf 614467)) (node (lf 131957033582820) (lf 122609103093772) (lf 131957033582820) (lf 131957033582820)) (node (lf 3162419) (lf 74772965195784) (lf 3162419) (lf 3162419))) (node (node (lf 2214797329) (lf 1080983768276009050) (lf 945863680062013508) (lf 2214797329)) (node (lf 1679437) (lf 9150503893848021368884) (lf 1679437) (lf 1679437)) (node (lf 16577896691) (lf 134148203995172) (lf 16577896691) (lf 16577896691)) (node (lf 3473761) (lf 115454224334860) (lf 3473761) (lf 3473761)))) (node (node (node (lf 11208351879) (lf 10939334680) (lf 13958987812) (lf 11208351879)) (node (lf 1482805) (lf 98960878764056) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 1117024657037197376) (lf 1794139) (lf 1794139)) (node (lf 16846250203) (lf 1044942878508122180) (lf 16846250203) (lf 16846250203))) (node (node (lf 1204243) (lf 1080971124630487086) (lf 1098969576328626214) (lf 1204243)) (node (lf 4362543129) (lf 8264952078723155656732) (lf 4362543129) (lf 4362543129)) (node (lf 1892515) (lf 1004393985495842824) (lf 1892515) (lf 1892515)) (node (lf 3285391) (lf 8559955857719852957704) (lf 3285391) (lf 3285391))) (node (node (lf 1286173) (lf 131952334995520) (lf 936856486981173304) (lf 1286173)) (node (lf 1026932878448541828) (lf 1008901980485582894) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2072811) (lf 1004393986301149204) (lf 2072811) (lf 2072811)) (node (lf 3547567) (lf 909801897694150664) (lf 3547567) (lf 3547567))) (node (node (lf 1466531) (lf 1135043458626453624) (lf 8560235117180634153034) (lf 1466531)) (node (lf 100949364644899552838074382) (lf 918834384642506806) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13724936103172250566708) (lf 1044957720237375526) (lf 13724936103172250566708) (lf 13724936103172250566708)) (node (lf 3539313) (lf 13959397388) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 155655) (lf 3359103) (lf 8560036929110215540756) (lf 155655)) (node (lf 7046750217) (lf 6862999522521609830416) (lf 7046750217) (lf 7046750217)) (node (lf 132505178579089) (lf 918836583665827898) (lf 132505178579089) (lf 132505178579089)) (node (lf 16712130791) (lf 122607492628530) (lf 16712130791) (lf 16712130791))) (node (node (lf 5033271307) (lf 878300893853155356) (lf 6174507044) (lf 5033271307)) (node (lf 64324987297813) (lf 113254932676632) (lf 64324987297813) (lf 64324987297813)) (node (lf 68725718605853) (lf 1135030259721961544) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056863) (lf 1044957722653294666) (lf 1056863) (lf 1056863))) (node (node (lf 10182836931262867980292) (lf 1116991671687995444) (lf 6174507050) (lf 10182836931262867980292)) (node (lf 137451705688218) (lf 1116978477548437532) (lf 137451705688218) (lf 137451705688218)) (node (lf 7449944167) (lf 1044940126038065160) (lf 7449944167) (lf 7449944167)) (node (lf 3473689) (lf 936839991085285384) (lf 3473689) (lf 3473689))) (node (node (lf 270363) (lf 963882481382768716) (lf 114362363183164) (lf 270363)) (node (lf 8486466157489704943750) (lf 8855256909476329340980) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194319) (lf 122606686879780) (lf 16175194319) (lf 16175194319)) (node (lf 3457359) (lf 4026826764) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1597587) (lf 89619861864464) (lf 945837291111677972) (lf 1597587)) (node (lf 11142328850567594852390) (lf 918813493921644560) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16309248211) (lf 117653516124224) (lf 16309248211) (lf 16309248211)) (node (lf 13872528070710125199416) (lf 122607895281720) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1140973575) (lf 981874339434151964) (lf 13959397412) (lf 1140973575)) (node (lf 101717107957911) (lf 1008918473160097816) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827035) (lf 9298276018015710412876) (lf 1827035) (lf 1827035)) (node (lf 2023663) (lf 127558314950748) (lf 2023663) (lf 2023663))) (node (node (lf 12282159251) (lf 1116999922186387510) (lf 134154378182698) (lf 12282159251)) (node (lf 516143) (lf 7896134290838605381660) (lf 516143) (lf 516143)) (node (lf 7584161895) (lf 105015708942348) (lf 7584161895) (lf 7584161895)) (node (lf 3309861) (lf 7231952413996934955016) (lf 3309861) (lf 3309861))) (node (node (lf 1269903) (lf 1117005970372755534) (lf 1099005860212703292) (lf 1269903)) (node (lf 99740291233316286277107722) (lf 1116991671687970868) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194345) (lf 111057050353700) (lf 16175194345) (lf 16175194345)) (node (lf 3473755) (lf 1098969576328445964) (lf 3473755) (lf 3473755)))) (node (node (node (lf 107762072748165) (lf 1135014318145765392) (lf 828753594659684388) (lf 107762072748165)) (node (lf 92487031319405306755432466) (lf 981870486713761816) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12618104422856248672326) (lf 1117005965339246656) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9445854497302812360888) (lf 127558314950716) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 9346855575561) (lf 107214061174830) (lf 828753594928267302) (lf 9346855575561)) (node (lf 4362543159) (lf 6641611578635998052380) (lf 4362543159) (lf 4362543159)) (node (lf 876647) (lf 122609103093823) (lf 876647) (lf 876647)) (node (lf 17249050873) (lf 1098953083653816328) (lf 17249050873) (lf 17249050873))) (node (node (lf 6107144219) (lf 10939334720) (lf 945853784457363506) (lf 6107144219)) (node (lf 1663171) (lf 810743594733699118) (lf 1663171) (lf 1663171)) (node (lf 1925227) (lf 115455096930316) (lf 1925227) (lf 1925227)) (node (lf 3506487) (lf 7453367386077380771848) (lf 3506487) (lf 3506487))) (node (node (lf 6509830161) (lf 1135026965952036954) (lf 9003056050843736145988) (lf 6509830161)) (node (lf 51132458639373) (lf 9150548929844295155764) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577880243) (lf 860285396503117862) (lf 16577880243) (lf 16577880243)) (node (lf 3162467) (lf 114362363183116) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13356032135) (lf 113260637044760) (lf 114361155076132) (lf 13356032135)) (node (lf 64325255864371) (lf 1080962874132037656) (lf 64325255864371) (lf 64325255864371)) (node (lf 104576584825608357357961242) (lf 963882476215304264) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2072701) (lf 1099000917779185732) (lf 2072701) (lf 2072701))) (node (node (lf 3422773267) (lf 1135014320159031342) (lf 882796792604295206) (lf 3422773267)) (node (lf 136901614297269) (lf 7527091322972686172188) (lf 136901614297269) (lf 136901614297269)) (node (lf 1990851) (lf 1004403881100640264) (lf 1990851) (lf 1990851)) (node (lf 3178765) (lf 801715503818375176) (lf 3178765) (lf 3178765))) (node (node (lf 33537319477261) (lf 138549404860480) (lf 936857586492817464) (lf 33537319477261)) (node (lf 47833655336967) (lf 918829986596061230) (lf 47833655336967) (lf 47833655336967)) (node (lf 2072817) (lf 122605479100436) (lf 2072817) (lf 2072817)) (node (lf 3293509) (lf 114358336847880) (lf 3293509) (lf 3293509))) (node (node (lf 3691372583) (lf 79169132363792) (lf 1044950576230367314) (lf 3691372583)) (node (lf 131405666967751) (lf 1116992771199598646) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104664576181) (lf 6375833642) (lf 139104664576181) (lf 139104664576181)) (node (lf 3342709) (lf 127550328897548) (lf 3342709) (lf 3342709))))) (node (node (node (node (lf 1138821) (lf 3539327) (lf 9002812830075578630164) (lf 1138821)) (node (lf 7046897673) (lf 8264952072126085890064) (lf 7046897673) (lf 7046897673)) (node (lf 1080978823360118928) (lf 7896125300132025040954) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16577880247) (lf 101161445589048) (lf 16577880247) (lf 16577880247))) (node (node (lf 13624270987) (lf 878304192388087836) (lf 909834881834975268) (lf 13624270987)) (node (lf 134702591025301) (lf 136347495432216) (lf 134702591025301) (lf 134702591025301)) (node (lf 68725718491165) (lf 8265069198701746569292) (lf 68725718491165) (lf 68725718491165)) (node (lf 974943) (lf 13959422044) (lf 974943) (lf 974943))) (node (node (lf 12147925139) (lf 100066497396790) (lf 909834881834975274) (lf 12147925139)) (node (lf 33539064504349) (lf 981870486714122268) (lf 33539064504349) (lf 33539064504349)) (node (lf 6912794663) (lf 1098953083654496264) (lf 6912794663) (lf 6912794663)) (node (lf 3391773) (lf 828737101985300488) (lf 3391773) (lf 3391773))) (node (node (lf 221207) (lf 1080976071694614604) (lf 1098986069003108412) (lf 221207)) (node (lf 57729259970569) (lf 7527109350565335220276) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911023) (lf 122607492284452) (lf 16040911023) (lf 16040911023)) (node (lf 3195219) (lf 115454224138252) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1409359877) (lf 918823943845543952) (lf 7305793440084505690132) (lf 1409359877)) (node (lf 16040452263) (lf 1134986279256653840) (lf 16040452263) (lf 16040452263)) (node (lf 1728661) (lf 136347495497792) (lf 1728661) (lf 1728661)) (node (lf 136905775456441) (lf 107764957872188) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3154239495) (lf 1080953531236483100) (lf 1044950569250865188) (lf 3154239495)) (node (lf 100617327796375) (lf 963883575726948376) (lf 100617327796375) (lf 100617327796375)) (node (lf 70925010313249) (lf 8265123247394833252438) (lf 70925010313249) (lf 70925010313249)) (node (lf 9445859000902036996286) (lf 666607512983797768) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14429905047) (lf 107214866481210) (lf 9002839868166017318962) (lf 14429905047)) (node (lf 11806208975238779568160) (lf 8043744272225569259548) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 8121098345) (lf 6375833612) (lf 8121098345) (lf 8121098345)) (node (lf 3244331) (lf 828737104401334280) (lf 3244331) (lf 3244331))) (node (node (lf 1826967) (lf 1008923977362178134) (lf 9002902928456405270596) (lf 1826967)) (node (lf 120410282221707) (lf 981883680853655604) (lf 120410282221707) (lf 120410282221707)) (node (lf 1974481) (lf 14966980644) (lf 1974481) (lf 1974481)) (node (lf 3244381) (lf 882806686598234124) (lf 3244381) (lf 3244381)))) (node (node (node (lf 2617368583) (lf 107214061027352) (lf 114360349671460) (lf 2617368583)) (node (lf 102816485367955) (lf 1134992876326060056) (lf 102816485367955) (lf 102816485367955)) (node (lf 16577650887) (lf 1117010363385823296) (lf 16577650887) (lf 16577650887)) (node (lf 8255266907) (lf 1004413780731969604) (lf 8255266907) (lf 8255266907))) (node (node (lf 1224996691971784712) (lf 927837191689322542) (lf 8560118003799113007142) (lf 1224996691971784712)) (node (lf 8120639543) (lf 8264925057125391384604) (lf 8120639543) (lf 8120639543)) (node (lf 1892581) (lf 122604673400840) (lf 1892581) (lf 1892581)) (node (lf 17249018081) (lf 6567707497755597504520) (lf 17249018081) (lf 17249018081))) (node (node (lf 12550643867) (lf 113260637044800) (lf 882806686598266936) (lf 12550643867)) (node (lf 11953940561512800755778) (lf 9150395804158429397038) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 13355992209000575352874) (lf 14966030348) (lf 13355992209000575352874) (lf 13355992209000575352874)) (node (lf 3277117) (lf 9002893888271801679880) (lf 3277117) (lf 3277117))) (node (node (lf 15100813457) (lf 1117015865977405536) (lf 1098992671576195142) (lf 15100813457)) (node (lf 13758980293) (lf 8855446060660679245876) (lf 13758980293) (lf 13758980293)) (node (lf 9224480056519836713138) (lf 882810541465698342) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3506539) (lf 1098986069003108364) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1677860873) (lf 119859854393368) (lf 101159096746020) (lf 1677860873)) (node (lf 29140480991253) (lf 100060390408216) (lf 29140480991253) (lf 29140480991253)) (node (lf 120410684874907) (lf 1117004865827602504) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329235005) (lf 108858027245638) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10403094675) (lf 107214463893556) (lf 909818390368567334) (lf 10403094675)) (node (lf 16644513974) (lf 7527109337371195686940) (lf 16644513974) (lf 16644513974)) (node (lf 7852597349) (lf 882780300131205128) (lf 7852597349) (lf 7852597349)) (node (lf 3326221) (lf 891787497707962376) (lf 3326221) (lf 3326221))) (node (node (lf 51131384569877) (lf 113260637044808) (lf 909828285973217336) (lf 51131384569877)) (node (lf 98531217821735768226848834) (lf 8265060175009817395246) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 2072781) (lf 1004411578487455764) (lf 2072781) (lf 2072781)) (node (lf 3375433) (lf 8560235080896750436360) (lf 3375433) (lf 3375433))) (node (node (lf 127005338427527) (lf 981863889643962384) (lf 1099005866386817128) (lf 127005338427527)) (node (lf 8191291231262545068174) (lf 1135007169977581622) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104933028021) (lf 13959421994) (lf 139104933028021) (lf 139104933028021)) (node (lf 3449251) (lf 801722100888141844) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138823) (lf 107212047581200) (lf 936849887495389204) (lf 1138823)) (node (lf 58827831894059) (lf 837748699823554576) (lf 58827831894059) (lf 58827831894059)) (node (lf 1728595) (lf 9298077849736501100602) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 1004410481391730744) (lf 2039929) (lf 2039929))) (node (node (lf 42333143965709) (lf 107212853280796) (lf 1098986069003108388) (lf 42333143965709)) (node (lf 1098979476296319124) (lf 119852807815192) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12839492372788972978204) (lf 8855401037858544992332) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 2105591) (lf 127558315802728) (lf 2105591) (lf 2105591))) (node (node (lf 12147925125) (lf 918841538581725238) (lf 1044942872669356074) (lf 12147925125)) (node (lf 68723839311925) (lf 1134992876326420508) (lf 68723839311925) (lf 68723839311925)) (node (lf 15638257831) (lf 122605478772748) (lf 15638257831) (lf 15638257831)) (node (lf 3522845) (lf 909801896485928968) (lf 3522845) (lf 3522845))) (node (node (lf 778255) (lf 1135019269370642508) (lf 1044946171204288572) (lf 778255)) (node (lf 1663051) (lf 9297996781644673400884) (lf 1663051) (lf 1663051)) (node (lf 1657395039200723048) (lf 12818284580) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3359063) (lf 91262283989004) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2483134469) (lf 963877532305375248) (lf 8560181044298291658772) (lf 2483134469)) (node (lf 16174669969) (lf 8265123208911926280208) (lf 16174669969) (lf 16174669969)) (node (lf 1613973) (lf 981896874993221696) (lf 1613973) (lf 1613973)) (node (lf 141303956283577) (lf 111057050353724) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 9731956871) (lf 1134996726765027356) (lf 1099005860212703268) (lf 9731956871)) (node (lf 9076653869361651925142) (lf 1008926169741606936) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12987084341976450695200) (lf 9298167939321234718810) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067553) (lf 74770817318920) (lf 8658067553) (lf 8658067553))) (node (node (lf 84626873552489231146975240) (lf 927843788759089210) (lf 1044932977064640562) (lf 84626873552489231146975240)) (node (lf 11806492703664705568800) (lf 8855419025868775440412) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 136905372803303) (lf 122608700391436) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359023) (lf 891787497708158984) (lf 3359023) (lf 3359023))) (node (node (lf 2214830105) (lf 1135024764781297750) (lf 8560199085085080240196) (lf 2214830105)) (node (lf 8043708269824413548682) (lf 1135006070465953844) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7852679251) (lf 127556167467044) (lf 7852679251) (lf 7852679251)) (node (lf 3318163) (lf 1044936275599491084) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9597689991) (lf 107214597963800) (lf 1098969576328445988) (lf 9597689991)) (node (lf 8929061901273753084066) (lf 1135002771930857496) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 2040023) (lf 1135026961187029056) (lf 2040023) (lf 2040023)) (node (lf 16980599003) (lf 1004418178778546244) (lf 16980599003) (lf 16980599003))) (node (node (lf 10805715081) (lf 981880387217866798) (lf 114360349851686) (lf 10805715081)) (node (lf 66524816023605) (lf 810733699665920028) (lf 66524816023605) (lf 66524816023605)) (node (lf 1876131) (lf 1004384089891045384) (lf 1876131) (lf 1876131)) (node (lf 3187075) (lf 7305577260705321746440) (lf 3187075) (lf 3187075))) (node (node (lf 12550627467) (lf 119857706909760) (lf 1044936275599523896) (lf 12550627467)) (node (lf 11953940561512599404548) (lf 7527109347266800336942) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040943819) (lf 134155384815628) (lf 16040943819) (lf 16040943819)) (node (lf 3440961) (lf 891787499184635912) (lf 3440961) (lf 3440961))) (node (node (lf 319523) (lf 1117024662070427760) (lf 9003056051943247773766) (lf 319523)) (node (lf 61028197556295) (lf 9298239976024551850036) (lf 61028197556295) (lf 61028197556295)) (node (lf 13724936103172250681444) (lf 945860936248999974) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3441009) (lf 114362765885452) (lf 3441009) (lf 3441009)))) (node (node (node (lf 79174032212100) (lf 131954482479128) (lf 114361557778468) (lf 79174032212100)) (node (lf 33538930286613) (lf 1116992771199516696) (lf 33538930286613) (lf 33538930286613)) (node (lf 1126021967331868826) (lf 981902372551442504) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 14020102025499227422780) (lf 1044957722384859206) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 14161207443) (lf 963877534721294388) (lf 1098969576328888358) (lf 14161207443)) (node (lf 32439015923739) (lf 9150422815860589019164) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852564517) (lf 1004413776705437704) (lf 7852564517) (lf 7852564517)) (node (lf 3490065) (lf 74772964999176) (lf 3490065) (lf 3490065))) (node (node (lf 85837127663781805736280084) (lf 123158389325896) (lf 1044949475108126776) (lf 85837127663781805736280084)) (node (lf 98531217821735768159698950) (lf 8265123225404600696878) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584211047) (lf 122609506353172) (lf 7584211047) (lf 7584211047)) (node (lf 3244363) (lf 81366276538380) (lf 3244363) (lf 3244363))) (node (node (lf 1035923583015338118) (lf 1134986279256260624) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 123709085573325) (lf 8265123229802647207990) (lf 123709085573325) (lf 123709085573325)) (node (lf 16980549813) (lf 127556167467050) (lf 16980549813) (lf 16980549813)) (node (lf 3187075) (lf 114359141695508) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 155653) (lf 3473789) (lf 6789149498030877360148) (lf 155653)) (node (lf 7046750245) (lf 7526974222785304559632) (lf 7046750245) (lf 7046750245)) (node (lf 132505178595473) (lf 1080966172667019322) (lf 132505178595473) (lf 132505178595473)) (node (lf 8121147447) (lf 882810542271004722) (lf 8121147447) (lf 8121147447))) (node (node (lf 9664798852) (lf 783715955829489692) (lf 107756703416356) (lf 9664798852)) (node (lf 33538661720085) (lf 1135009369000722456) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332555816989) (lf 1135026961187029064) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056891) (lf 111057050501194) (lf 1056891) (lf 1056891))) (node (node (lf 29139004497941) (lf 1080971125033140276) (lf 101161244229674) (lf 29139004497941)) (node (lf 104466155454618) (lf 981870486714056732) (lf 104466155454618) (lf 104466155454618)) (node (lf 2007269) (lf 74772965220360) (lf 2007269) (lf 2007269)) (node (lf 3326229) (lf 7231871349203642138632) (lf 3326229) (lf 3326229))) (node (node (lf 10738704538) (lf 138551552344136) (lf 9003056044246666379320) (lf 10738704538)) (node (lf 963883583311200390) (lf 7527091336166825705524) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7449731119) (lf 1044957719029415956) (lf 7449731119) (lf 7449731119)) (node (lf 3359055) (lf 1044916484389896204) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1335435) (lf 878300893047848976) (lf 891794094777925652) (lf 1335435)) (node (lf 25841409253391) (lf 1080943082922835984) (lf 25841409253391) (lf 25841409253391)) (node (lf 12470512451469747699730) (lf 9298276008120105762874) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13872528070710259515448) (lf 122609506648120) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 9887797112474035109892) (lf 963859940924637212) (lf 1044946171204288548) (lf 9887797112474035109892)) (node (lf 93696104730989123407855638) (lf 927853678659469336) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778327) (lf 9298167931624653324364) (lf 778327) (lf 778327)) (node (lf 2056431) (lf 1044957723190165586) (lf 2056431) (lf 2056431))) (node (node (lf 5838659603) (lf 1008913531129298998) (lf 1098989367538040874) (lf 5838659603)) (node (lf 532543) (lf 8855355975473992138780) (lf 532543) (lf 532543)) (node (lf 15503777959) (lf 122606686879756) (lf 15503777959) (lf 15503777959)) (node (lf 3178789) (lf 8560090965708674318344) (lf 3178789) (lf 3178789))) (node (node (lf 1564833) (lf 1008919579315667022) (lf 1044950569250865212) (lf 1564833)) (node (lf 99740291233317385855918146) (lf 981883680853590068) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 202318730371176) (lf 122608700391460) (lf 202318730371176) (lf 202318730371176)) (node (lf 3359067) (lf 909818389160312844) (lf 3359067) (lf 3359067)))) (node (node (node (lf 10000343173) (lf 1080971122617221136) (lf 1044916484390486036) (lf 10000343173)) (node (lf 32439284424723) (lf 85766202163224) (lf 32439284424723) (lf 32439284424723)) (node (lf 65426781003847) (lf 963883575726948416) (lf 65426781003847) (lf 65426781003847)) (node (lf 141303956185273) (lf 6376095804) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 13892706439) (lf 878301994572759086) (lf 91265639464998) (lf 13892706439)) (node (lf 3825655861) (lf 1117024657037197336) (lf 3825655861) (lf 3825655861)) (node (lf 843877) (lf 12818571276) (lf 843877) (lf 843877)) (node (lf 8657969249) (lf 945830694041518088) (lf 8657969249) (lf 8657969249))) (node (node (lf 10330428900450345582600) (lf 1080966176089964602) (lf 8560172053591711318066) (lf 10330428900450345582600)) (node (lf 680003) (lf 9298239962830412316700) (lf 680003) (lf 680003)) (node (lf 136355080093924) (lf 13959421964) (lf 136355080093924) (lf 136355080093924)) (node (lf 3227955) (lf 1044909887320457224) (lf 3227955) (lf 3227955))) (node (node (lf 4362346521) (lf 1080983770423492698) (lf 8560235113882099269700) (lf 4362346521)) (node (lf 51132458688581) (lf 9298077846437966217268) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846332147) (lf 134155384815652) (lf 16846332147) (lf 16846332147)) (node (lf 3490145) (lf 127550328635404) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13355835527) (lf 13086818328) (lf 6174359588) (lf 13355835527)) (node (lf 33538930286643) (lf 918833285130780696) (lf 33538930286643) (lf 33538930286643)) (node (lf 51133398278219) (lf 1135039055815114816) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250171) (lf 1044942872669577284) (lf 16846250171) (lf 16846250171))) (node (node (lf 3422724115) (lf 1116988376039227438) (lf 7305793449980110340134) (lf 3422724115)) (node (lf 8120705081) (lf 8855247889082935050268) (lf 8120705081) (lf 8120705081)) (node (lf 1990891) (lf 860285394489851912) (lf 1990891) (lf 1990891)) (node (lf 3293443) (lf 9002677715489687502856) (lf 3293443) (lf 3293443))) (node (node (lf 15944730714125) (lf 131954482479168) (lf 882806688208945208) (lf 15944730714125)) (node (lf 1630279) (lf 1080959575597252654) (lf 1630279) (lf 1630279)) (node (lf 1925325) (lf 1004400583371014164) (lf 1925325) (lf 1925325)) (node (lf 3178821) (lf 8560199052099731406856) (lf 3178821) (lf 3178821))) (node (node (lf 6778429477) (lf 702640708586242064) (lf 1044946171204436042) (lf 6778429477)) (node (lf 114912858300615) (lf 963870381587300406) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104933028083) (lf 1098983323579875366) (lf 139104933028083) (lf 139104933028083)) (node (lf 3178869) (lf 127557308317708) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 155659) (lf 3383707) (lf 909808493555695636) (lf 155659)) (node (lf 3825508361) (lf 810727102059282448) (lf 3825508361) (lf 3825508361)) (node (lf 132506252353681) (lf 1008908577555415098) (lf 132506252353681) (lf 132506252353681)) (node (lf 16712130775) (lf 1044940128856637490) (lf 16712130775) (lf 16712130775))) (node (node (lf 2885804043) (lf 819744752848519196) (lf 127550328635428) (lf 2885804043)) (node (lf 101716973740181) (lf 117653516058648) (lf 101716973740181) (lf 101716973740181)) (node (lf 68725987057741) (lf 1117024657037197384) (lf 68725987057741) (lf 68725987057741)) (node (lf 1007735) (lf 1099000918181838922) (lf 1007735) (lf 1007735))) (node (node (lf 10182836931263069331460) (lf 1116999922052169780) (lf 127550328635434) (lf 10182836931263069331460)) (node (lf 35738222026805) (lf 1134992876326354972) (lf 35738222026805) (lf 35738222026805)) (node (lf 7986815079) (lf 1044909887320743944) (lf 7986815079) (lf 7986815079)) (node (lf 3490073) (lf 7748380183268449107976) (lf 3490073) (lf 3490073))) (node (node (lf 270359) (lf 963882483530252364) (lf 945863679390810172) (lf 270359)) (node (lf 57729259987013) (lf 9150404814656219037748) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175194287) (lf 12818137124) (lf 16175194287) (lf 16175194287)) (node (lf 3490127) (lf 107756703219724) (lf 3490127) (lf 3490127)))) (node (node (node (lf 7158066364012550996100) (lf 107212047908880) (lf 81370034962452) (lf 7158066364012550996100)) (node (lf 11142328850567594852366) (lf 1008885487811231760) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8929206034056095482002) (lf 119852807815232) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130805) (lf 1044940129259290680) (lf 16712130805) (lf 16712130805))) (node (node (lf 3154255887) (lf 981891931620196380) (lf 127557308317732) (lf 3154255887)) (node (lf 135802102669491) (lf 1080976068271767576) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827031) (lf 8265105228598277226574) (lf 1827031) (lf 1827031)) (node (lf 2023647) (lf 134155384815708) (lf 2023647) (lf 2023647))) (node (node (lf 14429642899) (lf 1135007172595253302) (lf 828760191998033970) (lf 14429642899)) (node (lf 1564859) (lf 8043708243428550230044) (lf 1564859) (lf 1564859)) (node (lf 7584161893) (lf 101161445556236) (lf 7584161893) (lf 7584161893)) (node (lf 3326245) (lf 7305739390291907379208) (lf 3326245) (lf 3326245))) (node (node (lf 1564827) (lf 1135020366734786638) (lf 7453376426261984362564) (lf 1564827)) (node (lf 99740291233317385788735498) (lf 1135006070465888308) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175145169) (lf 122609103093796) (lf 16175145169) (lf 16175145169)) (node (lf 3490139) (lf 4026875916) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1105927) (lf 89620666875928) (lf 91263491948580) (lf 1105927)) (node (lf 102816619602099) (lf 1008892084880637976) (lf 102816619602099) (lf 102816619602099)) (node (lf 12618104422856248672278) (lf 1135020364117164096) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056315) (lf 891820491177246788) (lf 2056315) (lf 2056315))) (node (node (lf 18143082815497) (lf 95668450951214) (lf 7231952430489609371686) (lf 18143082815497)) (node (lf 35737953558553) (lf 783712101364776988) (lf 35737953558553) (lf 35737953558553)) (node (lf 942187) (lf 127558314950719) (lf 942187) (lf 942187)) (node (lf 17249050865) (lf 666607514057605128) (lf 17249050865) (lf 17249050865))) (node (node (lf 6107389979) (lf 13086818368) (lf 1044932977064902706) (lf 6107389979)) (node (lf 1728707) (lf 7527082325669036064814) (lf 1728707) (lf 1728707)) (node (lf 7449960523) (lf 122609640030220) (lf 7449960523) (lf 7449960523)) (node (lf 3522871) (lf 936856483759947784) (lf 3522871) (lf 3522871))) (node (node (lf 6510092321) (lf 1080987066810892384) (lf 909835982554611782) (lf 6510092321)) (node (lf 1495245658989871172) (lf 8265123228703135580212) (lf 1495245658989871172) (lf 1495245658989871172)) (node (lf 16846315731) (lf 1004400584578973734) (lf 16846315731) (lf 16846315731)) (node (lf 3309923) (lf 945863679390810124) (lf 3309923) (lf 3309923)))) (node (node (node (lf 7305658333200028598407) (lf 113262784528408) (lf 945853783786012708) (lf 7305658333200028598407)) (node (lf 33538661834789) (lf 1116991671687872536) (lf 33538661834789) (lf 33538661834789)) (node (lf 104576584825608357357895706) (lf 981896874993221704) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727732084829) (lf 1004413780866187334) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 5570256915) (lf 837768497676632116) (lf 8560172046994641551398) (lf 5570256915)) (node (lf 12416630964) (lf 8264961085922410414108) (lf 12416630964) (lf 12416630964)) (node (lf 1990819) (lf 105012487749640) (lf 1990819) (lf 1990819)) (node (lf 3244301) (lf 828737101985251336) (lf 3244301) (lf 3244301))) (node (node (lf 51129505521677) (lf 138551552344128) (lf 8560181064089500958776) (lf 51129505521677)) (node (lf 56630687948871) (lf 1008901980485648430) (lf 56630687948871) (lf 56630687948871)) (node (lf 1974477) (lf 882810540257738772) (lf 1974477) (lf 1974477)) (node (lf 3342661) (lf 1044949471886901256) (lf 3342661) (lf 3342661))) (node (node (lf 3154436103) (lf 79169669234704) (lf 1098993771758911570) (lf 3154436103)) (node (lf 114912858267791) (lf 1135007169977516086) (lf 114912858267791) (lf 114912858267791)) (node (lf 16443662517) (lf 107764957872170) (lf 16443662517) (lf 16443662517)) (node (lf 3252619) (lf 134148203970572) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204357) (lf 112161125400643) (lf 828743699323617300) (lf 1204357)) (node (lf 1333122668064718856) (lf 8855247882485865283600) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 8855446076609906966672) (lf 8265060181606887161914) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16577781975) (lf 122607895019576) (lf 16577781975) (lf 16577781975))) (node (node (lf 13624369291) (lf 89620667170844) (lf 114362363183140) (lf 13624369291)) (node (lf 101167217918100) (lf 138546787123224) (lf 101167217918100) (lf 101167217918100)) (node (lf 12839492374438441861196) (lf 8855365009061525962828) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 909407) (lf 14966980700) (lf 909407) (lf 909407))) (node (node (lf 99516339626117) (lf 107214598045750) (lf 114362363183146) (lf 99516339626117)) (node (lf 68723570860085) (lf 1008892084880998428) (lf 68723570860085) (lf 68723570860085)) (node (lf 16040927463) (lf 1099000913752653832) (lf 16040927463) (lf 16040927463)) (node (lf 3440925) (lf 74770817564680) (lf 3440925) (lf 3440925))) (node (node (lf 221199) (lf 1117004868713644108) (lf 114362497417276) (lf 221199)) (node (lf 12101532526851584983048) (lf 8264979113515059462196) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16040714415) (lf 105015708942372) (lf 16040714415) (lf 16040714415)) (node (lf 3227987) (lf 6174310412) (lf 3227987) (lf 3227987)))) (node (node (node (lf 2483101701) (lf 918841536031588368) (lf 936856484565254164) (lf 2483101701)) (node (lf 1071961176664227982) (lf 7896125277042280857616) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443400389) (lf 138546787188800) (lf 16443400389) (lf 16443400389)) (node (lf 16712130745) (lf 107758515421244) (lf 16712130745) (lf 16712130745))) (node (node (lf 5301723143) (lf 1080971123422527516) (lf 1098993765584617508) (lf 5301723143)) (node (lf 135801968418983) (lf 981897974504865816) (lf 135801968418983) (lf 135801968418983)) (node (lf 1585337444088922204) (lf 8855446079352376918102) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2105473) (lf 74769206706184) (lf 2105473) (lf 2105473))) (node (node (lf 963870385950048390) (lf 102265520717882) (lf 882803388063383602) (lf 963870385950048390)) (node (lf 11806492703664705601592) (lf 8265105201110486532124) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7584161865) (lf 14965768204) (lf 7584161865) (lf 7584161865)) (node (lf 3260715) (lf 8560117987306438590472) (lf 3260715) (lf 3260715))) (node (node (lf 1564815) (lf 1080981569252753494) (lf 936859786321412164) (lf 1564815)) (node (lf 129207314800843) (lf 1008905279020531764) (lf 129207314800843) (lf 129207314800843)) (node (lf 17248952553) (lf 122609640030244) (lf 17248952553) (lf 17248952553)) (node (lf 3277149) (lf 909828284765110284) (lf 3277149) (lf 3277149)))) (node (node (node (lf 4764852231) (lf 98966985670680) (lf 945847186716147748) (lf 4764852231)) (node (lf 133603213615283) (lf 95661806960664) (lf 133603213615283) (lf 133603213615283)) (node (lf 14430036119) (lf 1135024762163740736) (lf 14430036119) (lf 14430036119)) (node (lf 8255135803) (lf 114362363404356) (lf 8255135803) (lf 8255135803))) (node (node (lf 1224996691971768328) (lf 927848737299611694) (lf 9002839861568947552294) (lf 1224996691971768328)) (node (lf 66524279136281) (lf 6715425576528734748700) (lf 66524279136281) (lf 66524279136281)) (node (lf 1925349) (lf 666607515869544456) (lf 1925349) (lf 1925349)) (node (lf 17248952545) (lf 6789068426640514777096) (lf 17248952545) (lf 17248952545))) (node (node (lf 14698127515) (lf 113262784528448) (lf 891813885987225656) (lf 14698127515)) (node (lf 11953832472922519257092) (lf 9297969756748374245422) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1958123) (lf 127550328922124) (lf 1958123) (lf 1958123)) (node (lf 3350935) (lf 7453376393276635529224) (lf 3350935) (lf 3350935))) (node (node (lf 123156108116112) (lf 1135030262339436640) (lf 8560235114981610897478) (lf 123156108116112)) (node (lf 14027432133) (lf 9150593965840568942644) (lf 14027432133) (lf 14027432133)) (node (lf 2007157) (lf 1004410480183771174) (lf 2007157) (lf 2007157)) (node (lf 3285391) (lf 909835981346619404) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40133852274697) (lf 123156241842200) (lf 882806686598234148) (lf 40133852274697)) (node (lf 64324987412517) (lf 918834384642424856) (lf 64324987412517) (lf 64324987412517)) (node (lf 138003407790235) (lf 1135019264605519944) (lf 138003407790235) (lf 138003407790235)) (node (lf 14020102025499227619420) (lf 122608834805830) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 12013707411) (lf 918833290969448500) (lf 8560199068592405823526) (lf 12013707411)) (node (lf 16644513972) (lf 7896044218846057807900) (lf 16644513972) (lf 16644513972)) (node (lf 7047258181) (lf 1004410478170505224) (lf 7047258181) (lf 7047258181)) (node (lf 3375377) (lf 909801896485879816) (lf 3375377) (lf 3375377))) (node (node (lf 51131384569869) (lf 113262784528456) (lf 8560199078488010473528) (lf 51131384569869)) (node (lf 98530627489893313900199942) (lf 8855355985369596788782) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1135039063198040268) (lf 909808494965243924) (lf 1135039063198040268) (lf 1135039063198040268)) (node (lf 3424585) (lf 1044909887320719368) (lf 3424585) (lf 3424585))) (node (node (lf 127005875298439) (lf 1008885487810838544) (lf 1044950569250947154) (lf 127005875298439)) (node (lf 8781650092566125297806) (lf 7896125297933001785398) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16712114405) (lf 122609640030250) (lf 16712114405) (lf 16712114405)) (node (lf 3473785) (lf 828743699055018004) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1204359) (lf 734172510832263184) (lf 828743701471100948) (lf 1204359)) (node (lf 10994520702000933650442) (lf 9297996761853464100880) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 63228026216531) (lf 8265123232001670463546) (lf 63228026216531) (lf 63228026216531)) (node (lf 66528440393833) (lf 1004411580903374904) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 9887580933094851559428) (lf 918823944650850332) (lf 114362497417252) (lf 9887580933094851559428)) (node (lf 134152566751380) (lf 123151745351704) (lf 134152566751380) (lf 134152566751380)) (node (lf 12839492374438441746460) (lf 9298122895628379537484) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 2105583) (lf 134154378182751) (lf 2105583) (lf 2105583))) (node (node (lf 810733704834072708) (lf 927848737836482614) (lf 1044943972181000234) (lf 810733704834072708)) (node (lf 68723839311901) (lf 7600977378459460927516) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040911047) (lf 12818087948) (lf 16040911047) (lf 16040911047)) (node (lf 3359007) (lf 114358336438280) (lf 3359007) (lf 3359007))) (node (node (lf 86441664369572614215221262) (lf 963883583041880142) (lf 115462680231996) (lf 86441664369572614215221262)) (node (lf 50033081294923) (lf 98960878862388) (lf 50033081294923) (lf 50033081294923)) (node (lf 1657395039200723048) (lf 6375833636) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3424599) (lf 801731996492808204) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4630618117) (lf 981891930814890000) (lf 9002920916466635718676) (lf 4630618117)) (node (lf 1974417) (lf 783712100156669976) (lf 1974417) (lf 1974417)) (node (lf 2007189) (lf 1008918473160097856) (lf 2007189) (lf 2007189)) (node (lf 16712114409) (lf 13960208444) (lf 16712114409) (lf 16712114409))) (node (node (lf 11745239183) (lf 1135014318951071772) (lf 828753594659717158) (lf 11745239183)) (node (lf 9076653869361651826838) (lf 1135026961187029016) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1585337444088922144) (lf 9298239996915272777818) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8658067521) (lf 882780298318807048) (lf 8658067521) (lf 8658067521))) (node (node (lf 10330320810210796666888) (lf 963877535123947578) (lf 1098976173398392882) (lf 10330320810210796666888)) (node (lf 1597507) (lf 9298140883638609985564) (lf 1597507) (lf 1597507)) (node (lf 136905372803301) (lf 108858027065356) (lf 136905372803301) (lf 136905372803301)) (node (lf 3440943) (lf 909801896486076424) (lf 3440943) (lf 3440943))) (node (node (lf 2214830097) (lf 1135024766928781398) (lf 114362363379780) (lf 2214830097)) (node (lf 8634004080183119200394) (lf 8043699249423435006004) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7852679219) (lf 127550328922148) (lf 7852679219) (lf 7852679219)) (node (lf 3375457) (lf 1098979471933243404) (lf 3375457) (lf 3375457)))) (node (node (node (lf 10134560903) (lf 107214866432024) (lf 101158828195876) (lf 10134560903)) (node (lf 8929043885775664726162) (lf 819754091852234776) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16711950551) (lf 1080987063388209216) (lf 16711950551) (lf 16711950551)) (node (lf 16980598971) (lf 107764958068804) (lf 16980598971) (lf 16980598971))) (node (node (lf 14026940553) (lf 1008901984982138926) (lf 945847186716327974) (lf 14026940553)) (node (lf 3825639449) (lf 7527082315773431414812) (lf 3825639449) (lf 3825639449)) (node (lf 1925351) (lf 105012487553032) (lf 1925351) (lf 1925351)) (node (lf 3219847) (lf 7453151213295266594824) (lf 3219847) (lf 3219847))) (node (node (lf 14698111115) (lf 119859854393408) (lf 1098979471933276216) (lf 14698111115)) (node (lf 15369609413) (lf 95662343979054) (lf 15369609413) (lf 15369609413)) (node (lf 16846250187) (lf 122605478903828) (lf 16846250187) (lf 16846250187)) (node (lf 3473729) (lf 8560181037701221892104) (lf 3473729) (lf 3473729))) (node (node (lf 352291) (lf 1135039058432458864) (lf 114362766032970) (lf 352291)) (node (lf 43435743043599) (lf 9298276004821570879540) (lf 43435743043599) (lf 43435743043599)) (node (lf 13724936103172250681396) (lf 1004418176765280294) (lf 13724936103172250681396) (lf 13724936103172250681396)) (node (lf 3457393) (lf 945866977925742604) (lf 3457393) (lf 3457393)))) (node (node (node (lf 79174032212100) (lf 136350381572120) (lf 945857082320945188) (lf 79174032212100)) (node (lf 64325524332597) (lf 1135007169977434136) (lf 64325524332597) (lf 64325524332597)) (node (lf 1126021967331803290) (lf 1008923970718318664) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 14020102025498824769596) (lf 1099000917913403462) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 12013756563) (lf 981891933230809140) (lf 97860561813546) (lf 12013756563)) (node (lf 67623924949035) (lf 9297996768450533867548) (lf 67623924949035) (lf 67623924949035)) (node (lf 6778560549) (lf 114362028195848) (lf 6778560549) (lf 6778560549)) (node (lf 3522833) (lf 1044909887320260616) (lf 3522833) (lf 3522833))) (node (node (lf 85837127663781805736280076) (lf 131952334995528) (lf 1098992670636671032) (lf 85837127663781805736280076)) (node (lf 127008023109831) (lf 9150593962542034059310) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211023) (lf 1004418175557320724) (lf 7584211023) (lf 7584211023)) (node (lf 3260747) (lf 747678904554258444) (lf 3260747) (lf 3260747))) (node (node (lf 1035927981061849222) (lf 6641530507245635469328) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 132505178595533) (lf 8855446061760190873654) (lf 132505178595533) (lf 132505178595533)) (node (lf 16443547829) (lf 127558314950698) (lf 16443547829) (lf 16443547829)) (node (lf 3375485) (lf 945837291111481364) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 286725) (lf 3506557) (lf 747678906030800916) (lf 286725)) (node (lf 3825524745) (lf 8264843985735028801552) (lf 3825524745) (lf 3825524745)) (node (lf 132506252353741) (lf 1116994970222854202) (lf 132506252353741) (lf 132506252353741)) (node (lf 7986667575) (lf 1004410480989077554) (lf 7986667575) (lf 7986667575))) (node (node (lf 1138699) (lf 878297595318222876) (lf 111055640952868) (lf 1138699)) (node (lf 64325524299813) (lf 4832362520) (lf 64325524299813) (lf 64325524299813)) (node (lf 68725718605901) (lf 1080987063388209224) (lf 68725718605901) (lf 68725718605901)) (node (lf 1056887) (lf 122609103241290) (lf 1056887) (lf 1056887))) (node (node (lf 10182836931263069331474) (lf 1116991671687872547) (lf 1044936275599491114) (lf 10182836931263069331474)) (node (lf 137451705688242) (lf 1008892084880932892) (lf 137451705688242) (lf 137451705688242)) (node (lf 1876165) (lf 74773166784520) (lf 1876165) (lf 1876165)) (node (lf 3375385) (lf 7305658325498614562824) (lf 3375385) (lf 3375385))) (node (node (lf 10537353364) (lf 927853684363739212) (lf 891820483057057852) (lf 10537353364)) (node (lf 1035941177349128326) (lf 8043600170231632674868) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194347) (lf 1099000914557960212) (lf 16175194347) (lf 16175194347)) (node (lf 3408207) (lf 91262015537164) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1597579) (lf 878301992559493136) (lf 909808493555843092) (lf 1597579)) (node (lf 61026049810471) (lf 1116971880478670864) (lf 61026049810471) (lf 61026049810471)) (node (lf 12470512453668770955282) (lf 112155286896704) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13872496543863466164280) (lf 1004418177973239864) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 9887797112474236461060) (lf 963877533110681628) (lf 1098989367538040868) (lf 9887797112474236461060)) (node (lf 93696104730989123407757334) (lf 963882476215304216) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778319) (lf 9150666036628746534988) (lf 778319) (lf 778319)) (node (lf 2056415) (lf 1099000918718709842) (lf 2056415) (lf 2056415))) (node (node (lf 5838659591) (lf 1080963977066709046) (lf 13959397418) (lf 5838659591)) (node (lf 516155) (lf 9150503880653881835548) (lf 516155) (lf 516155)) (node (lf 9076870068535266164902) (lf 6375686156) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227941) (lf 9002812823478508863496) (lf 3227941) (lf 3227941))) (node (node (lf 1826977) (lf 1080977171206242382) (lf 127550328897596) (lf 1826977)) (node (lf 99739700883462732043010058) (lf 1008905279020466228) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194345) (lf 108864469516324) (lf 16175194345) (lf 16175194345)) (node (lf 3391835) (lf 91265639432204) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221568645) (lf 1116999919636250640) (lf 9003056024455457079316) (lf 13221568645)) (node (lf 92487031319406406334308386) (lf 85766739034136) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 47834326425623) (lf 1008919572671742016) (lf 47834326425623) (lf 47834326425623)) (node (lf 17249018041) (lf 14966030396) (lf 17249018041) (lf 17249018041))) (node (node (lf 13892968591) (lf 837765199141748782) (lf 801731997163995174) (lf 13892968591)) (node (lf 31339772813337) (lf 1135039055815114776) (lf 31339772813337) (lf 31339772813337)) (node (lf 876645) (lf 122605479125012) (lf 876645) (lf 876645)) (node (lf 8657969217) (lf 74772964802568) (lf 8657969217) (lf 8657969217))) (node (node (lf 1269787) (lf 1116999922454822970) (lf 891810588928819250) (lf 1269787)) (node (lf 1614019) (lf 9298275991627431346204) (lf 1614019) (lf 1614019)) (node (lf 136355549880550) (lf 14966980620) (lf 136355549880550) (lf 136355549880550)) (node (lf 3277107) (lf 1098953083654209544) (lf 3277107) (lf 3277107))) (node (node (lf 6509830169) (lf 1117012567442522202) (lf 1044942872669552708) (lf 6509830169)) (node (lf 42336231399437) (lf 8265069185507607035956) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443662515) (lf 105014500868134) (lf 16443662515) (lf 16443662515)) (node (lf 3514795) (lf 134148203708428) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208417415) (lf 112161125400600) (lf 828760191729549348) (lf 11208417415)) (node (lf 31339638579237) (lf 981883680853491736) (lf 31339638579237) (lf 31339638579237)) (node (lf 67626206978123) (lf 1135043453861691456) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846119099) (lf 1044957722250641476) (lf 16846119099) (lf 16846119099))) (node (node (lf 5570207763) (lf 1116999921649516590) (lf 7453367402570055188518) (lf 5570207763)) (node (lf 66524816023577) (lf 9150395794262824747036) (lf 66524816023577) (lf 66524816023577)) (node (lf 1925315) (lf 1004400582565707784) (lf 1925315) (lf 1925315)) (node (lf 3318163) (lf 747672307484622856) (lf 3318163) (lf 3318163))) (node (node (lf 51129237069845) (lf 136350381572160) (lf 8560172056890246201400) (lf 51129237069845)) (node (lf 47834058006599) (lf 1116988373153087534) (lf 47834058006599) (lf 47834058006599)) (node (lf 1974501) (lf 1004403881905946644) (lf 1974501) (lf 1974501)) (node (lf 3195205) (lf 9002920909869565952008) (lf 3195205) (lf 3195205))) (node (node (lf 10773348927598900822020) (lf 810727101253746704) (lf 9003056054142271029322) (lf 10773348927598900822020)) (node (lf 131405666967755) (lf 1008906378532094006) (lf 131405666967755) (lf 131405666967755)) (node (lf 16712114419) (lf 1099000915765919782) (lf 16712114419) (lf 16712114419)) (node (lf 3277173) (lf 134154378182668) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441023) (lf 801722101559345172) (lf 77978150488493595035746308)) (node (lf 7046897701) (lf 810727102596153360) (lf 7046897701) (lf 7046897701)) (node (lf 1080987069898670284) (lf 1080966172667084858) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16712130743) (lf 1044957721042681906) (lf 16712130743) (lf 16712130743))) (node (node (lf 5033287691) (lf 878301993364799516) (lf 134148203708452) (lf 5033287691)) (node (lf 134702591025331) (lf 123151745286168) (lf 134702591025331) (lf 134702591025331)) (node (lf 53332555702301) (lf 1135039055815114824) (lf 53332555702301) (lf 53332555702301)) (node (lf 1007727) (lf 115462680338514) (lf 1007727) (lf 1007727))) (node (node (lf 99516339626131) (lf 1135006073083625524) (lf 134148203708458) (lf 99516339626131)) (node (lf 35738222026781) (lf 918820090991411228) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047274567) (lf 1044957718224109576) (lf 7047274567) (lf 7047274567)) (node (lf 3522841) (lf 747672311108517896) (lf 3522841) (lf 3522841))) (node (node (lf 270351) (lf 1008918477656555596) (lf 107758314094652) (lf 270351)) (node (lf 40136939708425) (lf 837768491032854580) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943823) (lf 6375686180) (lf 16040943823) (lf 16040943823)) (node (lf 3539279) (lf 111055640756236) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1089541) (lf 89619861930000) (lf 1044916484390223892) (lf 1089541)) (node (lf 11142328850567594819598) (lf 1080943082922901520) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1728709) (lf 123151745351744) (lf 1728709) (lf 1728709)) (node (lf 136905775554745) (lf 1098979471933562936) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5301739535) (lf 1008895937198424092) (lf 134154378182692) (lf 5301739535)) (node (lf 101717107859607) (lf 1117004865827602456) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827023) (lf 8855401038958056620110) (lf 1827023) (lf 1827023)) (node (lf 2023615) (lf 1099005860212703327) (lf 2023615) (lf 2023615))) (node (node (lf 12282159239) (lf 1135014320695902262) (lf 936849889508655154) (lf 12282159239)) (node (lf 1564855) (lf 8265069172313467502620) (lf 1564855) (lf 1564855)) (node (lf 66527500738633) (lf 122607894986764) (lf 66527500738633) (lf 66527500738633)) (node (lf 3424553) (lf 936849886690082824) (lf 3424553) (lf 3424553))) (node (node (lf 1826971) (lf 1135020368882270286) (lf 936857587298123844) (lf 1826971)) (node (lf 120410416455883) (lf 918833285130944564) (lf 120410416455883) (lf 120410416455883)) (node (lf 1974505) (lf 13960208420) (lf 1974505) (lf 1974505)) (node (lf 3539291) (lf 97860561813516) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2617319431) (lf 107212852920344) (lf 882796790993436708) (lf 2617319431)) (node (lf 100617462112403) (lf 1080949679992307736) (lf 100617462112403) (lf 100617462112403)) (node (lf 12618104422856248573974) (lf 1008923970718318656) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389615707) (lf 1004411581708681284) (lf 8389615707) (lf 8389615707))) (node (node (lf 1224988445433233416) (lf 107214061240366) (lf 936849888703348774) (lf 1224988445433233416)) (node (lf 66524816023607) (lf 7527055294175667142684) (lf 66524816023607) (lf 66524816023607)) (node (lf 876579) (lf 105012487356424) (lf 876579) (lf 876579)) (node (lf 17249050849) (lf 6124985639985762959368) (lf 17249050849) (lf 17249050849))) (node (node (lf 10537361555) (lf 112161125400640) (lf 1098976173398655026) (lf 10537361555)) (node (lf 1613893) (lf 8043591159733843034158) (lf 1613893) (lf 1613893)) (node (lf 8255266891) (lf 12818546700) (lf 8255266891) (lf 8255266891)) (node (lf 3359035) (lf 882780299929878536) (lf 3359035) (lf 3359035))) (node (node (lf 10805813393) (lf 1080987068958376032) (lf 8560199086184591867974) (lf 10805813393)) (node (lf 114912724082885) (lf 8855419039062914973748) (lf 114912724082885) (lf 114912724082885)) (node (lf 16846315699) (lf 860288695038050342) (lf 16846315699) (lf 16846315699)) (node (lf 3342691) (lf 107758314094604) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1122313) (lf 117658683621400) (lf 97862709297188) (lf 1122313)) (node (lf 33538661834773) (lf 1135006070465789976) (lf 33538661834773) (lf 33538661834773)) (node (lf 104576584825607806998102042) (lf 1008918473160097864) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 70926889558109) (lf 122609506762822) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 5570453523) (lf 98966985769012) (lf 8560181054193896308774) (lf 5570453523)) (node (lf 136351858475188) (lf 837755296893321244) (lf 136351858475188) (lf 136351858475188)) (node (lf 8929278100447367282850) (lf 122604673794056) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260685) (lf 74770817515528) (lf 3260685) (lf 3260685))) (node (node (lf 33537050976269) (lf 112161125400648) (lf 9002902921859335503928) (lf 33537050976269)) (node (lf 47834057990151) (lf 1135002771931070510) (lf 47834057990151) (lf 47834057990151)) (node (lf 2072805) (lf 1004410478975811604) (lf 2072805) (lf 2072805)) (node (lf 3162439) (lf 1098992667415445512) (lf 3162439) (lf 3162439))) (node (node (lf 100617059360903) (lf 918813493921251344) (lf 127557308317788) (lf 100617059360903)) (node (lf 131405532717255) (lf 963870381587365942) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104933028069) (lf 107758515421226) (lf 139104933028069) (lf 139104933028069)) (node (lf 3375481) (lf 1099005860212703244) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1335429) (lf 113262784528419) (lf 7231952420594004721684) (lf 1335429)) (node (lf 1333122668064702472) (lf 9150395787665754980368) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 1080987069898670224) (lf 8855355991966666555450) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16577781943) (lf 882810542673657912) (lf 16577781943) (lf 16577781943))) (node (node (lf 111061010333835) (lf 107212853215260) (lf 107758314094628) (lf 111061010333835)) (node (lf 134152768102578) (lf 112155286896664) (lf 134152768102578) (lf 134152768102578)) (node (lf 12839366271999406604316) (lf 8043744298613848326220) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 115457138689183988937637950) (lf 127557309030504) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10537312389) (lf 107214598111286) (lf 945863679390810154) (lf 10537312389)) (node (lf 68723570860061) (lf 1080949679992668188) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577798375) (lf 105013292728332) (lf 16577798375) (lf 16577798375)) (node (lf 3473693) (lf 882780298319052808) (lf 3473693) (lf 3473693))) (node (node (lf 188431) (lf 1117004870861127756) (lf 1044943972181000252) (lf 188431)) (node (lf 1477237857281687560) (lf 8855274923874838855732) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 8855513644349823500462) (lf 101161445556260) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3277139) (lf 127550328438796) (lf 3277139) (lf 3277139)))) (node (node (node (lf 4630585349) (lf 927831143100301328) (lf 882786896999645204) (lf 4630585349)) (node (lf 1433745) (lf 8265060158517142978576) (lf 1433745) (lf 1433745)) (node (lf 14161584277) (lf 927853678659469376) (lf 14161584277) (lf 14161584277)) (node (lf 141303956283625) (lf 122608700391484) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5301985295) (lf 1116982328255512604) (lf 127550328897572) (lf 5301985295)) (node (lf 7010591510958326464662) (lf 1008919572671741976) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1585320401457348640) (lf 9150593984532266614870) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 8658067577) (lf 747672307484426248) (lf 8658067577) (lf 8658067577))) (node (node (lf 31337759301653) (lf 107214866546746) (lf 114361155158066) (lf 31337759301653)) (node (lf 96718788228421268288241696) (lf 9298122869240100470812) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8121032777) (lf 107764957872140) (lf 8121032777) (lf 8121032777)) (node (lf 3309867) (lf 9002839845076273135624) (lf 3309867) (lf 3309867))) (node (node (lf 8191210140627507527822) (lf 1080981571400237142) (lf 7748542345840383574084) (lf 8191210140627507527822)) (node (lf 120410416439435) (lf 1080962874132201524) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175145169) (lf 6376095780) (lf 16175145169) (lf 16175145169)) (node (lf 3293533) (lf 114361557778444) (lf 3293533) (lf 3293533)))) (node (node (node (lf 4764917767) (lf 107214463729688) (lf 91265639432228) (lf 4764917767)) (node (lf 133603213631667) (lf 918829986595848216) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798001593970114710) (lf 1008926169741606976) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599027) (lf 122609506746436) (lf 16980599027) (lf 16980599027))) (node (node (lf 9731956873) (lf 963865988708352046) (lf 882796790993616934) (lf 9731956873)) (node (lf 4362543157) (lf 6862999529118679597084) (lf 4362543157) (lf 4362543157)) (node (lf 1990885) (lf 860268901815189512) (lf 1990885) (lf 1990885)) (node (lf 1157563659344281824) (lf 666607515668217864) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 12550627475) (lf 117658683621440) (lf 114361557811256) (lf 12550627475)) (node (lf 97926681079912863791333380) (lf 819750793988456494) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2056427) (lf 127558314950668) (lf 2056427) (lf 2056427)) (node (lf 3375425) (lf 936857583271591944) (lf 3375425) (lf 3375425))) (node (node (lf 1335331) (lf 1135030264486920288) (lf 1044943972181180486) (lf 1335331)) (node (lf 114362968260804) (lf 9298167918430513791028) (lf 114362968260804) (lf 114362968260804)) (node (lf 68727597867061) (lf 1004413778718703654) (lf 68727597867061) (lf 68727597867061)) (node (lf 3375473) (lf 108857825738764) (lf 3375473) (lf 3375473)))) (node (node (node (lf 4899086345) (lf 123158389325848) (lf 891813885987192868) (lf 4899086345)) (node (lf 64324987412501) (lf 927841584031383576) (lf 64324987412501) (lf 64324987412501)) (node (lf 1126021967331868874) (lf 981897974504865864) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 14020102025499227619388) (lf 1044943978019749958) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 14161191059) (lf 918841538447507508) (lf 1044949473900167206) (lf 14161191059)) (node (lf 1531963) (lf 8264979100320919928860) (lf 1531963) (lf 1531963)) (node (lf 7047258149) (lf 891817738707189768) (lf 7047258149) (lf 7047258149)) (node (lf 3440913) (lf 114358336389128) (lf 3440913) (lf 3440913))) (node (node (lf 85835946946058649289785356) (lf 117660831105096) (lf 9002920936257845018680) (lf 85835946946058649289785356)) (node (lf 98531217785703672605851654) (lf 9298077843139431333934) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1957999) (lf 1004413777510744084) (lf 1957999) (lf 1957999)) (node (lf 3490121) (lf 1098953083654471688) (lf 3490121) (lf 3490121))) (node (node (lf 819750800901554310) (lf 1080943082922508304) (lf 9003056058540317540434) (lf 819750800901554310)) (node (lf 8781650092566125265038) (lf 8265060179407863906358) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16712114357) (lf 6376095786) (lf 16712114357) (lf 16712114357)) (node (lf 3506553) (lf 81367887282196) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1335431) (lf 878287698908119056) (lf 8560117993903508357140) (lf 1335431)) (node (lf 10994736874783047434250) (lf 79169669562384) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 50033618214931) (lf 8855446063959214129210) (lf 50033618214931) (lf 50033618214931)) (node (lf 70926621122665) (lf 909828286174543928) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 81000833945388945089052676) (lf 918841536836894748) (lf 1044943972181000228) (lf 81000833945388945089052676)) (node (lf 134152768102548) (lf 131948912115736) (lf 134152768102548) (lf 134152768102548)) (node (lf 1826911) (lf 8265123241897275113548) (lf 1826911) (lf 1826911)) (node (lf 2105567) (lf 134155385569396) (lf 2105567) (lf 2105567))) (node (node (lf 1237015) (lf 981884785264377910) (lf 114362765885482) (lf 1237015)) (node (lf 68723570810909) (lf 7896125283639350624284) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040911015) (lf 6375637004) (lf 16040911015) (lf 16040911015)) (node (lf 3440927) (lf 74772965048328) (lf 3440927) (lf 3440927))) (node (node (lf 1319067) (lf 981897979403911246) (lf 13959397436) (lf 1319067)) (node (lf 58829979623499) (lf 918833285130879028) (lf 58829979623499) (lf 58829979623499)) (node (lf 202317723713640) (lf 14965768228) (lf 202317723713640) (lf 202317723713640)) (node (lf 3473751) (lf 828753594659684364) (lf 3473751) (lf 3473751)))) (node (node (node (lf 2483200005) (lf 1008895936393117712) (lf 114359142154260) (lf 2483200005)) (node (lf 16107552912) (lf 810733698323546136) (lf 16107552912) (lf 16107552912)) (node (lf 16443285653) (lf 1080976068271767616) (lf 16443285653) (lf 16443285653)) (node (lf 136905641238713) (lf 13959422012) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 13892722831) (lf 810743601377476654) (lf 91263491981350) (lf 13892722831)) (node (lf 9076653868811560468630) (lf 1080987063388209176) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17248821457) (lf 9150666047623862812768) (lf 17248821457) (lf 17248821457)) (node (lf 8658034801) (lf 891787497707765768) (lf 8658034801) (lf 8658034801))) (node (node (lf 10330428900450345598996) (lf 981886984287633466) (lf 7453367409167124955186) (lf 10330428900450345598996)) (node (lf 565315) (lf 8855446047466539712540) (lf 565315) (lf 565315)) (node (lf 1117024664621465828) (lf 122608834625548) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3457327) (lf 114358336585736) (lf 3457327) (lf 3457327))) (node (node (lf 4362346525) (lf 1008926174237950042) (lf 1044949475913433156) (lf 4362346525)) (node (lf 8634058123378647646346) (lf 8265060178308352278580) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8255332403) (lf 127558314950692) (lf 8255332403) (lf 8255332403)) (node (lf 3408225) (lf 107756703416332) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11208302727) (lf 10939269144) (lf 4026875940) (lf 11208302727)) (node (lf 8929061900174174208146) (lf 837768490630152216) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 2040033) (lf 1117015860944044096) (lf 2040033) (lf 2040033)) (node (lf 16846315739) (lf 107758515617860) (lf 16846315739) (lf 16846315739))) (node (node (lf 14027071633) (lf 1008913530592428078) (lf 91265639612454) (lf 14027071633)) (node (lf 8120639541) (lf 7600869292068403839004) (lf 8120639541) (lf 8120639541)) (node (lf 1990887) (lf 74773166325768) (lf 1990887) (lf 1990887)) (node (lf 3227907) (lf 936830095480487944) (lf 3227907) (lf 3227907))) (node (node (lf 14698373275) (lf 123156241842240) (lf 7305793459875714990136) (lf 14698373275)) (node (lf 13758931077) (lf 918829986595995694) (lf 13758931077) (lf 13758931077)) (node (lf 16980517099) (lf 860278798225293332) (lf 16980517099) (lf 16980517099)) (node (lf 3506497) (lf 9002902895471056437256) (lf 3506497) (lf 3506497))) (node (node (lf 417827) (lf 1135039060579942512) (lf 1044949476316086346) (lf 417827)) (node (lf 12322920488879339945998) (lf 7527109351664846848054) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13724918087124272316468) (lf 105014501277734) (lf 13724918087124272316468) (lf 13724918087124272316468)) (node (lf 3482023) (lf 1044946171204288524) (lf 3482023) (lf 3482023)))) (node (node (node (lf 79174032212100) (lf 136352529055768) (lf 101161244229668) (lf 79174032212100)) (node (lf 31339638464533) (lf 102258876825624) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224371956382669815962) (lf 1080981565829988424) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599029) (lf 122609506795594) (lf 16980599029) (lf 16980599029))) (node (node (lf 14161240211) (lf 1008905283517022260) (lf 909824986230177834) (lf 14161240211)) (node (lf 94905178124558541550665754) (lf 85766739329052) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1908965) (lf 114358336872456) (lf 1908965) (lf 1908965)) (node (lf 3178773) (lf 1098953083654012936) (lf 3178773) (lf 3178773))) (node (node (lf 87971467575444) (lf 131954482479176) (lf 8560235107285029503032) (lf 87971467575444)) (node (lf 118211393151111) (lf 9298167915131978907694) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584210991) (lf 81370236551188) (lf 7584210991) (lf 7584210991)) (node (lf 3293515) (lf 828743699054886924) (lf 3293515) (lf 3293515))) (node (node (lf 8486322024707295297670) (lf 6862891436130552741904) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912858316945) (lf 102259413745722) (lf 114912858316945) (lf 114912858316945)) (node (lf 9298276040563618513076) (lf 134155384815658) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3391869) (lf 81370034765844) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 90119) (lf 3539325) (lf 747678908178284564) (lf 90119)) (node (lf 7046897703) (lf 9297861653864642740240) (lf 7046897703) (lf 7046897703)) (node (lf 123709085556881) (lf 1135009369000771642) (lf 123709085556881) (lf 123709085556881)) (node (lf 16712130803) (lf 1004411580500721714) (lf 16712130803) (lf 16712130803))) (node (node (lf 2885787659) (lf 810737553593761820) (lf 13959135268) (lf 2885787659)) (node (lf 64325524299797) (lf 112155286831128) (lf 64325524299797) (lf 64325524299797)) (node (lf 51133398229021) (lf 1117015860944044104) (lf 51133398229021) (lf 51133398229021)) (node (lf 1056879) (lf 1044946177043005514) (lf 1056879) (lf 1056879))) (node (node (lf 10182836929063844724740) (lf 1116991674574110772) (lf 111055640952874) (lf 10182836929063844724740)) (node (lf 1126004372998078618) (lf 1080949679992602652) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1892455) (lf 122604674056200) (lf 1892455) (lf 1892455)) (node (lf 3424537) (lf 7453232278088559411208) (lf 3424537) (lf 3424537))) (node (node (lf 10738704532) (lf 927853686511222860) (lf 909834881834975292) (lf 10738704532)) (node (lf 1035945575395639430) (lf 8264961099116549947444) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175194343) (lf 105014500835364) (lf 16175194343) (lf 16175194343)) (node (lf 3440975) (lf 101158828146700) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1335443) (lf 837759150552727568) (lf 114359141892116) (lf 1335443)) (node (lf 61026049810447) (lf 1134986279256588304) (lf 61026049810447) (lf 61026049810447)) (node (lf 14698602707) (lf 113254932742208) (lf 14698602707) (lf 14698602707)) (node (lf 13872528070710259417144) (lf 101161445851192) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1171471) (lf 981870486713819164) (lf 115462680231972) (lf 1171471)) (node (lf 101717107957927) (lf 981896874993221656) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843423) (lf 9298239989218691383372) (lf 1843423) (lf 1843423)) (node (lf 2056383) (lf 127550328922204) (lf 2056383) (lf 2056383))) (node (node (lf 5838921751) (lf 1080971125167358006) (lf 127557308317738) (lf 5838921751)) (node (lf 516151) (lf 9298077833243826683932) (lf 516151) (lf 516151)) (node (lf 1908841) (lf 105015306240012) (lf 1908841) (lf 1908841)) (node (lf 3260709) (lf 828737102253850632) (lf 3260709) (lf 3260709))) (node (node (lf 1269911) (lf 1080977173353726030) (lf 134148203970620) (lf 1269911)) (node (lf 99740291179273090748661770) (lf 1080962874132135988) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1974511) (lf 122608834625572) (lf 1974511) (lf 1974511)) (node (lf 3440987) (lf 1044926379994693644) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13221666949) (lf 1134996725959720976) (lf 91262283989028) (lf 13221666949)) (node (lf 92487031301390908245950482) (lf 918820090991050776) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 65426780905495) (lf 1080977167783411776) (lf 65426780905495) (lf 65426780905495)) (node (lf 16712016057) (lf 127556167467068) (lf 16712016057) (lf 16712016057))) (node (node (lf 1187857) (lf 95668450885678) (lf 7453286337776762372134) (lf 1187857)) (node (lf 66524279136309) (lf 1135043453861691416) (lf 66524279136309) (lf 66524279136309)) (node (lf 942181) (lf 122608700391487) (lf 942181) (lf 942181)) (node (lf 8657838145) (lf 1044909887320064008) (lf 8657838145) (lf 8657838145))) (node (node (lf 3959660571) (lf 1135009371618508858) (lf 1098992670234017842) (lf 3959660571)) (node (lf 1630403) (lf 6862999539014284247086) (lf 1630403) (lf 1630403)) (node (lf 136355549880548) (lf 115461539381260) (lf 136355549880548) (lf 136355549880548)) (node (lf 3424567) (lf 7305793433487435923464) (lf 3424567) (lf 3424567))) (node (node (lf 4362346513) (lf 1135026963804553306) (lf 1098986069003305028) (lf 4362346513)) (node (lf 51132458688525) (lf 9150512901047276126260) (lf 51132458688525) (lf 51132458688525)) (node (lf 16577880275) (lf 122606686912550) (lf 16577880275) (lf 16577880275)) (node (lf 3539297) (lf 891820483057057804) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13355901063) (lf 112163272884248) (lf 97860561813540) (lf 13355901063)) (node (lf 31339638579221) (lf 1008905279020367896) (lf 31339638579221) (lf 31339638579221)) (node (lf 50033349713947) (lf 927853678659469384) (lf 50033349713947) (lf 50033349713947)) (node (lf 9298289549712696230074) (lf 1098986074036666436) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5570224147) (lf 1135002774548742190) (lf 936856485773213734) (lf 5570224147)) (node (lf 8120639513) (lf 9297969746852769595420) (lf 8120639513) (lf 8120639513)) (node (lf 1925283) (lf 860288693024784392) (lf 1925283) (lf 1925283)) (node (lf 3326211) (lf 74769609555976) (lf 3326211) (lf 3326211))) (node (node (lf 18143888187405) (lf 136352529055808) (lf 9002893914660080746552) (lf 18143888187405)) (node (lf 56630687899719) (lf 1135002771931004974) (lf 56630687899719) (lf 56630687899719)) (node (lf 16980517069) (lf 81368088805396) (lf 16980517069) (lf 16980517069)) (node (lf 3260741) (lf 945870280084570120) (lf 3260741) (lf 3260741))) (node (node (lf 1368103) (lf 837748699420622864) (lf 115462680313938) (lf 1368103)) (node (lf 114912858300559) (lf 1080963973643763766) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980549875) (lf 101161445556266) (lf 16980549875) (lf 16980549875)) (node (lf 3309941) (lf 1044950569250865164) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1106053) (lf 3506559) (lf 936846588960456724) (lf 1106053)) (node (lf 7046733833) (lf 8043591143241168617488) (lf 7046733833) (lf 7046733833)) (node (lf 1008921229322190992) (lf 1135009369000837178) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16577880279) (lf 1099000916571226162) (lf 16577880279) (lf 16577880279))) (node (node (lf 5033517067) (lf 837759151358033948) (lf 891820483057057828) (lf 5033517067)) (node (lf 134702322573461) (lf 131948912050200) (lf 134702322573461) (lf 134702322573461)) (node (lf 68725987057693) (lf 8043708269816829296716) (lf 68725987057693) (lf 68725987057693)) (node (lf 974959) (lf 122609641062482) (lf 974959) (lf 974959))) (node (node (lf 10537312403) (lf 1135014320561684532) (lf 891820483057057834) (lf 10537312403)) (node (lf 68723839311931) (lf 963856087936204828) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047274535) (lf 1098983321566609416) (lf 7047274535) (lf 7047274535)) (node (lf 3375389) (lf 8560036922513145774088) (lf 3375389) (lf 3375389))) (node (node (lf 778273) (lf 1008918479804039244) (lf 1044942872669356092) (lf 778273)) (node (lf 57729259986953) (lf 837768491569725492) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911055) (lf 105015306240036) (lf 16040911055) (lf 16040911055)) (node (lf 3162451) (lf 13958938636) (lf 3162451) (lf 3162451)))) (node (node (node (lf 872488965) (lf 107212047974416) (lf 1098959680723976212) (lf 872488965)) (node (lf 11745419407) (lf 1116971880478736400) (lf 11745419407) (lf 11745419407)) (node (lf 2007251) (lf 131948912115776) (lf 2007251) (lf 2007251)) (node (lf 16712130793) (lf 1099000916973879352) (lf 16712130793) (lf 16712130793))) (node (node (lf 5301723147) (lf 1008913529384468508) (lf 115454895603748) (lf 5301723147)) (node (lf 135802102669479) (lf 1135019264605519896) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843297) (lf 8265123242996786741326) (lf 1843297) (lf 1843297)) (node (lf 1827007) (lf 1099005867393450088) (lf 1827007) (lf 1827007))) (node (node (lf 14429642887) (lf 102265520652346) (lf 828760194145517618) (lf 14429642887)) (node (lf 1564847) (lf 9298086840443081441308) (lf 1564847) (lf 1564847)) (node (lf 66528037642313) (lf 12818284556) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162411) (lf 7748461248061741924360) (lf 3162411) (lf 3162411))) (node (node (lf 1237135) (lf 981902379597906006) (lf 7748524331441874059332) (lf 1237135)) (node (lf 113813212455051) (lf 927840484519903284) (lf 113813212455051) (lf 113813212455051)) (node (lf 17248952529) (lf 13959421988) (lf 17248952529) (lf 17248952529)) (node (lf 3178845) (lf 101159096745996) (lf 3178845) (lf 3178845)))) (node (node (node (lf 4764803079) (lf 95668450738200) (lf 909818389160312868) (lf 4764803079)) (node (lf 133602945179827) (lf 1116978477548142616) (lf 133602945179827) (lf 133602945179827)) (node (lf 14430134471) (lf 1080981565829988416) (lf 14430134471) (lf 14430134471)) (node (lf 8389615675) (lf 909834883244310596) (lf 8389615675) (lf 8389615675))) (node (node (lf 1224996691971784716) (lf 918829992434565166) (lf 828753597075750950) (lf 1224996691971784716)) (node (lf 3825655833) (lf 7600842270470639566876) (lf 3825655833) (lf 3825655833)) (node (lf 106994141370981130044981282) (lf 74773166129160) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018097) (lf 666607514460258312) (lf 17249018097) (lf 17249018097))) (node (node (lf 10537361547) (lf 112163272884288) (lf 9003056040948131495986) (lf 10537361547)) (node (lf 55530505183301) (lf 8264952088618760306734) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181262891) (lf 6376095756) (lf 7181262891) (lf 7181262891)) (node (lf 3522875) (lf 8560172030501967134728) (lf 3522875) (lf 3522875))) (node (node (lf 15100813469) (lf 1117015863829921888) (lf 1044949476047650886) (lf 15100813469)) (node (lf 14027432139) (lf 9150566944242804670516) (lf 14027432139) (lf 14027432139)) (node (lf 16309182643) (lf 105014501015590) (lf 16309182643) (lf 16309182643)) (node (lf 3211625) (lf 1044942872669356044) (lf 3211625) (lf 3211625)))) (node (node (node (lf 40133852209159) (lf 117660831105048) (lf 1098976173398310948) (lf 40133852209159)) (node (lf 64325524299827) (lf 100059853537304) (lf 64325524299827) (lf 64325524299827)) (node (lf 138003407855819) (lf 1080976068271767624) (lf 138003407855819) (lf 138003407855819)) (node (lf 70926889558077) (lf 1004418178912763974) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 10134659219) (lf 107214463828020) (lf 7748542329347709157414) (lf 10134659219)) (node (lf 136351858475188) (lf 837755297430192156) (lf 136351858475188) (lf 136351858475188)) (node (lf 1876069) (lf 882810539452432392) (lf 1876069) (lf 1876069)) (node (lf 3293453) (lf 882780298319003656) (lf 3293453) (lf 3293453))) (node (node (lf 51129237020685) (lf 112163272884296) (lf 936859785516105784) (lf 51129237020685)) (node (lf 56630687883271) (lf 7600977388355065577518) (lf 56630687883271) (lf 56630687883271)) (node (lf 1876173) (lf 891794096455729172) (lf 1876173) (lf 1876173)) (node (lf 3211591) (lf 945830694713180168) (lf 3211591) (lf 3211591))) (node (node (lf 127005875364007) (lf 927820693310210064) (lf 134154378182748) (lf 127005875364007)) (node (lf 8781650092566125297862) (lf 1008906378532159542) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980582645) (lf 122608700391466) (lf 16980582645) (lf 16980582645)) (node (lf 3424633) (lf 747678904554389524) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1597573) (lf 89619861536784) (lf 7305739396888977145876) (lf 1597573)) (node (lf 32438747488267) (lf 9297969740255699828752) (lf 32438747488267) (lf 32438747488267)) (node (lf 1080987069898653840) (lf 9150503897146556252218) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 16577650871) (lf 882806688410271800) (lf 16577650871) (lf 16577650871))) (node (node (lf 42333143932939) (lf 89620667236380) (lf 1044942872669356068) (lf 42333143932939)) (node (lf 1098979476296319124) (lf 117653516124184) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12839492374438441861148) (lf 8265105227498765598796) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2105595) (lf 127557308317791) (lf 2105595) (lf 2105595))) (node (node (lf 12147990677) (lf 918834390481076278) (lf 107758314094634) (lf 12147990677)) (node (lf 35738221977629) (lf 1116978477548503068) (lf 35738221977629) (lf 35738221977629)) (node (lf 15638257863) (lf 81370235961356) (lf 15638257863) (lf 15638257863)) (node (lf 3490077) (lf 891787497708011528) (lf 3490077) (lf 3490077))) (node (node (lf 778263) (lf 1135019267223158860) (lf 114362765885500) (lf 778263)) (node (lf 1477237857281671176) (lf 9150422829054728552500) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 1974385) (lf 122607894986788) (lf 1974385) (lf 1974385)) (node (lf 3342675) (lf 134148203511820) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1409392645) (lf 927848735286345744) (lf 8560172037099036901396) (lf 1409392645)) (node (lf 1974447) (lf 9150503874056812068880) (lf 1974447) (lf 1974447)) (node (lf 2007237) (lf 963882476215304256) (lf 2007237) (lf 2007237)) (node (lf 17249018101) (lf 122608834625596) (lf 17249018101) (lf 17249018101))) (node (node (lf 9731956875) (lf 1116999920441557020) (lf 134148203970596) (lf 9731956875)) (node (lf 9076653869361651925158) (lf 1117005965339246616) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12987084341976450695200) (lf 8855446081551400173658) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067569) (lf 828737101985054728) (lf 8658067569) (lf 8658067569))) (node (node (lf 31337759285257) (lf 918836589504331834) (lf 97862709379122) (lf 31337759285257)) (node (lf 11806492703664705601568) (lf 8265123215508996046876) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 108807751488355205487820872) (lf 107758515421196) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3326251) (lf 882780298319200264) (lf 3326251) (lf 3326251))) (node (node (lf 1318945) (lf 1117010368419266646) (lf 909834883042984004) (lf 1318945)) (node (lf 8634058124478226456770) (lf 1116991671688036404) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1990771) (lf 14966030372) (lf 1990771) (lf 1990771)) (node (lf 3342685) (lf 101161244229644) (lf 3342685) (lf 3342685)))) (node (node (node (lf 4765048839) (lf 100066497314840) (lf 1044926379994693668) (lf 4765048839)) (node (lf 6863008549520194945170) (lf 1116988373152940056) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1843415) (lf 1117012562409111616) (lf 1843415) (lf 1843415)) (node (lf 16980599019) (lf 945863686705791044) (lf 16980599019) (lf 16980599019))) (node (node (lf 14026940559) (lf 963877534318641198) (lf 909818389160493094) (lf 14026940559)) (node (lf 35737953542169) (lf 810733699129049116) (lf 35737953542169) (lf 35737953542169)) (node (lf 1876163) (lf 666607518017028104) (lf 1876163) (lf 1876163)) (node (lf 3162371) (lf 7231790284410349322248) (lf 3162371) (lf 3162371))) (node (node (lf 14698111123) (lf 117660831105088) (lf 101161244262456) (lf 14698111123)) (node (lf 11953940559313576148996) (lf 837765192497971246) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925323) (lf 134153237331980) (lf 1925323) (lf 1925323)) (node (lf 3408193) (lf 7748524298456525225992) (lf 3408193) (lf 3408193))) (node (node (lf 303139) (lf 1117024659922944112) (lf 1098987168514932806) (lf 303139)) (node (lf 1695823) (lf 9150666023434607001652) (lf 1695823) (lf 1695823)) (node (lf 68727329300533) (lf 122609506500646) (lf 68727329300533) (lf 68727329300533)) (node (lf 3408241) (lf 1044943972181000204) (lf 3408241) (lf 3408241)))) (node (node (node (lf 4899151881) (lf 131952334995480) (lf 909828284765110308) (lf 4899151881)) (node (lf 33538930286629) (lf 1080963973643681816) (lf 33538930286629) (lf 33538930286629)) (node (lf 999919527894007962) (lf 1080977167783411784) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 114852675792889672658288700) (lf 1044943972181205062) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12013723795) (lf 927848737702264884) (lf 1044926379995136038) (lf 12013723795)) (node (lf 33539064487979) (lf 8855274910680699322396) (lf 33539064487979) (lf 33539064487979)) (node (lf 7852564549) (lf 1004411577682149384) (lf 7852564549) (lf 7852564549)) (node (lf 3457297) (lf 945830694041714696) (lf 3457297) (lf 3457297))) (node (node (lf 85837127537679366701088780) (lf 119859854393416) (lf 114361558073400) (lf 85837127537679366701088780)) (node (lf 98531217821732469624815622) (lf 9298086850338686091310) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584211051) (lf 114359142178836) (lf 7584211051) (lf 7584211051)) (node (lf 3162443) (lf 9003056017858387312648) (lf 3162443) (lf 3162443))) (node (node (lf 1035927981531652258) (lf 1116971880478343184) (lf 1099005860212703324) (lf 1035927981531652258)) (node (lf 8781650092016033906830) (lf 8855355989767643299894) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980549861) (lf 14966030378) (lf 16980549861) (lf 16980549861)) (node (lf 3539321) (lf 909808493555646484) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1597575) (lf 783715955024183312) (lf 9002839851673342902292) (lf 1597575)) (node (lf 10994736881380117200906) (lf 918813493921579024) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12470512453668972421186) (lf 9298167921729048674362) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 66528306077753) (lf 114362028589112) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9887797105876965343236) (lf 927831143905607708) (lf 114362765885476) (lf 9887797105876965343236)) (node (lf 1499191) (lf 136347495497752) (lf 1499191) (lf 1499191)) (node (lf 794719) (lf 9298140910026889052236) (lf 794719) (lf 794719)) (node (lf 2105535) (lf 115455097012306) (lf 2105535) (lf 2105535))) (node (node (lf 3691192343) (lf 981891933365026870) (lf 945866977925742634) (lf 3691192343)) (node (lf 11658900734477227950108) (lf 8043699236229295472668) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 16577781959) (lf 14965571596) (lf 16577781959) (lf 16577781959)) (node (lf 3490079) (lf 1044909887320309768) (lf 3490079) (lf 3490079))) (node (node (lf 1319063) (lf 981897981551394894) (lf 127557308317756) (lf 1319063)) (node (lf 50032947060747) (lf 927840484519837748) (lf 50032947060747) (lf 50032947060747)) (node (lf 202318730371182) (lf 107764957872164) (lf 202318730371182) (lf 202318730371182)) (node (lf 3490135) (lf 91263491948556) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630683653) (lf 1008913528579162128) (lf 1044949472692207636) (lf 4630683653)) (node (lf 1466419) (lf 819740897712504856) (lf 1466419) (lf 1466419)) (node (lf 134154513055892) (lf 1117004865827602496) (lf 134154513055892) (lf 134154513055892)) (node (lf 16712114361) (lf 14966980668) (lf 16712114361) (lf 16712114361))) (node (node (lf 13892706443) (lf 878300895061114926) (lf 909818389160345638) (lf 13892706443)) (node (lf 1515577) (lf 1117015860944044056) (lf 1515577) (lf 1515577)) (node (lf 15101206689) (lf 9298240000213807661152) (lf 15101206689) (lf 15101206689)) (node (lf 8658034785) (lf 909801896485683208) (lf 8658034785) (lf 8658034785))) (node (node (lf 10330428896601853558792) (lf 1008908582051905594) (lf 7748515314347014651954) (lf 10330428896601853558792)) (node (lf 581699) (lf 9298167905236374257692) (lf 581699) (lf 581699)) (node (lf 1117024664621465828) (lf 111057050353676) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3522863) (lf 945830694041911304) (lf 3522863) (lf 3522863))) (node (node (lf 6509830173) (lf 1008926176385433690) (lf 1098992671441977412) (lf 6509830173)) (node (lf 8634058124478159274122) (lf 8855355988668131672116) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7718199347) (lf 134153237332004) (lf 7718199347) (lf 7718199347)) (node (lf 3440993) (lf 13959135244) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13355786375) (lf 13086752792) (lf 111055640805412) (lf 13355786375)) (node (lf 8929061901273685835922) (lf 98960341893144) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16644833494) (lf 1135030259721961536) (lf 16644833494) (lf 16644833494)) (node (lf 16846315707) (lf 122608700588100) (lf 16846315707) (lf 16846315707))) (node (node (lf 936836693155233928) (lf 1080959579020197934) (lf 1044926379994873894) (lf 936836693155233928)) (node (lf 66524279119897) (lf 8043591149838238384156) (lf 66524279119897) (lf 66524279119897)) (node (lf 1892547) (lf 122604673597448) (lf 1892547) (lf 1892547)) (node (lf 3260675) (lf 666607517815701512) (lf 3260675) (lf 3260675))) (node (node (lf 8043618171440365453450) (lf 123158389325888) (lf 7453367412465659838520) (lf 8043618171440365453450)) (node (lf 15369543813) (lf 963865983540789294) (lf 15369543813) (lf 15369543813)) (node (lf 1974507) (lf 747678908379611156) (lf 1974507) (lf 1974507)) (node (lf 3522881) (lf 7748542312855034740744) (lf 3522881) (lf 3522881))) (node (node (lf 1368227) (lf 1135043456478969976) (lf 1098992671844630602) (lf 1368227)) (node (lf 12322920488879339913230) (lf 100060390490166) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13724936101522781798452) (lf 122606687322150) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 3506545) (lf 1098989367538040844) (lf 3506545) (lf 3506545)))) (node (node (node (lf 9195012228) (lf 138549404860440) (lf 1044936275599491108) (lf 9195012228)) (node (lf 64325255864357) (lf 918836583665713176) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332555817037) (lf 1008926169741606984) (lf 53332555817037) (lf 53332555817037)) (node (lf 17249050869) (lf 945866978798223434) (lf 17249050869) (lf 17249050869))) (node (node (lf 14161436819) (lf 1008913530995081268) (lf 101159096746026) (lf 14161436819)) (node (lf 94905178124558541550600218) (lf 918820090991345692) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16443580645) (lf 122609506254856) (lf 16443580645) (lf 16443580645)) (node (lf 3277077) (lf 6789149491433807593480) (lf 3277077) (lf 3277077))) (node (node (lf 87971467575444) (lf 136352529055816) (lf 1044936275599786040) (lf 87971467575444)) (node (lf 127007486173319) (lf 6863008549512073887796) (lf 127007486173319) (lf 127007486173319)) (node (lf 7449960527) (lf 122605479362580) (lf 7449960527) (lf 7449960527)) (node (lf 3342667) (lf 882786895388639244) (lf 3342667) (lf 3342667))) (node (node (lf 3825524773) (lf 702640711002193936) (lf 3825524773) (lf 3825524773)) (node (lf 132506252353743) (lf 918836583665762362) (lf 132506252353743) (lf 132506252353743)) (node (lf 2023543) (lf 1004403883919212594) (lf 2023543) (lf 2023543)) (node (lf 3416479) (lf 1044916484390027284) (lf 3416479) (lf 3416479)))))))
set_option maxRecDepth 524288 in
private def p29204 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7c2938c5cf24e148de19e9236a49f0c94927524b868a492a90ec32b243908ce197823287ef12b41fb4361868a0d8223ac4a908e90efe1a483be87730d241dc43b786920eda906c1e124190fc625683f087df12b41f743f5895a0fd215bc32d056d0aee19682ba857b0cb415e430586560c12181c32b060507ee0ef81fa83ef077c0fb41fd83be07f212bc1e104ad096e0f0825a88570d2c21541f583be07d21c3c347070d11562558454856b0cb415a42b9865a0ae212fc1e104bd09660f0825884bb078412e4385868e0e121c0c34707010e0e1a3838287770d241dd43bd86920ef223ec4a908f911e6254847888ef12a423b447b895211ea904c3492411130625384c087130d1c1c4418783c2061a91dc32d247549e6071824724f2042296dc13d25b31efc383c7f10e0d4b5e01f8356a5ab0424969d28706ad4b4626e85fc8e5b1fc4396479f8f8a1e7a3a3c7f10e8d4b2696485dca59f05440be52cd8bba4b2e1ab92c98ed21f9a963c7010fcd148629085190c91020e0ad8082871301a42918388a58b078432d865504bd0d5e19e8356a587137c00f81f8a53f127c36384b697bf2f7c170929e947f0b841648a3ea58319643404bdf950a0b3c5ef52bf837a0c3495ec14702f14aee27e85428e331d8438c52b983964aaa95bc65b060912ee24f84ba8b0f14642a145858b0e161427652b58f7e1fbe3f887eea5670b9c16882e314dd4ac617382e310bd4abe7a18ec702da3b825f4cbe9255e05c40b98eb0a55f3b7c0b68ec497d33b5475c816f1e8129e65f48a78a5534aa445b4a2f953e01c451752ad92ce0b8443e52ab893e1b1c25b9255066d4aa64b3830d1289401e8038fa502da4372183c32b060d1cde3a9873697d30b841678be894f329e41648a90a54f005c00f8078a54b01740fd52a38a421474358424783ba091a950c65b060d305e61f8b25061a305a94fca7105922a1294ec04300fd4a6e15d812d00fd1e560ef851903ed1ce63ca8738a53302ac116430986560c2294bc32b0cb60c2294ac15103054a4e35a85d50ced4a460ed808704354a3e0ed8087043d4a361c884f306ad2e2e39786e8858f0b1c946928f17020b945c5528f85960b4c5d4528d858e29ac52d82cd14bd1df61a0854f0efa4a2e0ed808f043d1da63dc8768a457039401e8289246648ac08347018f721c02944c33d079205bc91b9247250f1dac381c7530e054a1676383c91e9d4a0e26d84dd0ccd48462919210a50313f428c8656a4ff1a9c35186a103de0af40d7823283e31a9c35181f104650fce2538401017a0fca3ebc59f0ffa1ffc3eb527d8d760cd225cc49f0d8612e293dc72f0e4549e63a086fc8c87195c36486b08c6318c432186b0a4ef08cc04880c507750876047821c8e831fe43a05275817a037a826d275041608148265275a1960804839527389da178c2b9527181fe10aa151c327054549461919250a4df00d41aa526d854e4842935c3230d86494c92c92698eaa06ce40587388347068c0d980de82ef127c25c817724cf1ef4388c7ff0e2149963ca87828caf195c32a84ec83f3077c0fc521183be4842931c4ff0bde14fa930c4ff0c7a14fa92fc193019d49760a4846aa4b715f42d052598afa07a4116521b895a031490d5257893e072c92884b924ab1d743e1c7c50f85494e19382c924a3072c19c524f8ca6052c17e524d89520cac33286b0a497011c1b052498bde1a020c3c5cf01fe096a0c2c185033a061a923c27501c60422922c2e1059e2f82921c79910161c12920c6d90ec50d4619e8350a47f075c01c81e4a47b075c14281e486b30cf41ac523b8c2e04c415c47778eee1fe43b152398eee1fe4391523789ee00fc1ac523581ca0422919c4f905120792918c1bf033612dc38d880b0f7548be1a185b901ca1092916c10924571c9c37fc7d30dfd48a63bb87f90dd1489e09086010282489631392238e161f143fa40838cb211e2040c083001e0202910c62f0c821ac290fc0ef02354876331830481e313b42ca85c30d6103be07880ef0369486e2c983f2a43312b42c983f6a4170784147920a8f9f12b41f9479590161f523b6c7f90eed1b6636c876c800b0014001826f24311cbe3fc872e8dc31b843ca46db8db61f3a90cc2f70b7609223a2c6e10e891dbe36d876e8efb0e9c37287348e8716d42a046e58dca1df2398c7430fd61cc290bc0d30f821bde3ee86f6825704ac097802a825304b4094802aa42b19640a98478a42702ac068521180d207ea907c74d10161fea19bc323066d483614580f304b50b1e906920f05be0b1c537520fa41a2fa41628a90a41b0b6416082d714f1482e07985c504b5458e0cf81a70305457e8af9163078a45c28afc3c70792457a904c14f02a60ef2903c69d0d360d1c1a483f6a40b4814903912d04de45ea903c27b04c6451a902d13522aa09a48d05203834206a40c15201a3020a1483e425583be137412a81fca26344c49019200a3fb47f4902826304ee41a2902d13504ca421a7d6cfad1f1209cc7e25203a4064234132913aa26344c413d826304ee41ba901c26904fe419a900d201226344c4137828520c944c6840826b22614806838912b04e6456a8ffc2d705b221f28fed12d20f209ac8aa4353867a0d4a8fdd1fb23fa00bc0198f78a3fb47ec76580391d6147ee0188037007a3aca8fcc1cb0669) (q (ReplayFast.packedGroup 6 0x1b1c05586f517824e4425b87c10dee4c6c06846f5942a4d1c11b8b5117522f4c0e483fb269a2edc5e386f50de61bdc03a85830e5a06cc3ad880f24a207fc1039348a72f05340878180a68f2f4c5eb8ba90d8628540e49347272b4c9c19c51f9a68e47e29c9c1cf0b064e3c1ee8bcf0732054c23b843103014e46245856917b5183e30786b0a71f0e6c9c5c58307b917262e486b08457160c11553418dca1c7a990c03b014549763628bc9039e285492e833726174a541878b96a5fb1204958d2b103052f262d88bd7179228545728bb7037614cc03a859d25024bf290bc31b26812f2650a8ae517922f0404c81bb17a612340678bd717521b1c0bbc4b70f8208dc98540cf891a02640dd86c32516485c3e086f7019e064c0bb8ba923f204dc535530b96a21bdc98552dd862a4b72985c0ab019d2f2650a8ae527162edc99086f30f064c2c5e4538b95ca2f4c9c5938d8ae22f6a9c5d38717514e263e087db0dee1eec0d980ab0afa496c407820901a14e1e18d92aaa70b051c9c1c64f05fd4e0636984c0a6ff1aec9bec3370cf24dee3e98756a67b196499e53798f964dde3cd844ca6b301cc068525d8eb61f6c3ae878b0df20fe49ac925ca6eb4c0c2cf537389764b640a05371822a05fa9b7c6c526a14db6366932aa6d71c1c37a53698e561daa9b3c653073611aa9b2c335260205029b1c12905754d8605a83dea55706f4955535f8cca11f29aec56509d94d6e1b28605024e113296ec64f091e1ae496e535987f22edc5e3857b26af02b41ef838f0b414d5619b9319019d4d4e2be9351a63e4c1c2cf534f8cf21c6638c88068e2b1c54067534d87f62edc5e3807524ad4aae24792aaa697052c2355349842a4d1e1708a6aa68b01740fc525fa4be05ea9a1c51903f14d0635d83369793115c5e4533f839e130299ec15308f54cee0df84baa67315ec1ee533780ea034299ac523070d4cce0d480dea6632b945d4931f0eb61f6c5db853324b608d45a8532f82921224996c64d08d54c8e2bd932316a14cae0e8840709814ca619b93278eba4c963e184baa6472f1c1d6921aa643101c50a81bb00ea4bf2343c3ad0b470574332847a8b3b168c343859ca63f06f498ec6c5066d4c6e0388a6aa5f30ff497c8bb6a6331be43ae53178d8e0cda98ac0ad260b4c1406853138dee0342988c4ff0a854c3e3ed85a0a4cf499c25b530d8cb211ea985c3f9080a2f1c5eb80ad261315ec1b283dea60f1d7c3f053058dee1f0425d5303a5e212ea980c70b0eb94bfe1b28394a5fb034406980ad01322f1c1fc8bc0a5f7102c2008bd725f32f1c97bc53325eb15ec2d052f3896e4bc63e187dea5df036c04052ed847608d45eb8b5125d714cc92d52e98b0608b2952c51925494b9e06892810b411c5637b8714a5cb1b843b352e3878a424a970c1090016028a96fc4b725bb19e4959c7d30f7948f6090923c8e6f1cdc39052b182a62f3a956c6e70f754a6e02c805b03694a66371871ea51b13f429f5217a42e4a2a944c19b0f994a0637d87e0a4fb16241fa5277803201e2939c4f7259949be32687f0a4bb2f1c92bc0ad01a1494e35c848f096d49260909230a48f03fc2e7825ca47b1c1c0a052338a0649ca918c49f246148ae196929a82ef06fc0bb5213869249da8fcc32324ad29e601a928c8efb023c3be4811a5624ab2407c329253120369598a789017077c9404809864649f23ffc1d724551ff619e926e8ff300fc944421d8a9e08723f8c4a124b91fae01e92328fcb13e491e47dd8d8e494a3e2c03f248d1ee6364924886730c8c19c422b865208aa10fc1db043d0eae1a083aa8f57071c9094371867e0dc21bbc33f06ed0a9619382a4845b0ca411643a786820e9a114c3290451086e0ed821a83cb075c0f2424983ba0922122c1dd04891d8619191f8866b0c8c19a433386460cca198c32306610d5619e835488470d0c2114373867e0dca1bac33f06e90de619f8378883f0d0c20f442186861082235c4a108d50f7625283dc8e3b1d8438e475f8ec21d7a3a7c7610e9d1d2e3b0874a8e7f1d8439f470d8ec21c3237dc7610df5066e3e2819a8e2f1f1438b478b8f8a1e2a3bac7c50f551be63e286f88ea71f143ba470b8f8a1c2a006c75300191cae3a9872a8de31d4c37846e38f721b8a3dac7b90f691bbe3dc86ee8fb71f743ed47898fba1e2239ec7dd0e791e6e3f8879a8ee71fc43b947d38ffe1ff23d2c7ff0f491e063ff87808f93202c3e446e790161b9a3d1c80b0f451e6640587988f07202c3c1474d90161d323e8c7d30fc91ece3e987b28ea31f4c3a847b18fd61ec23bcc7eb0ef11bae3f586ea899f1fe426746d78ff21b5a3c7c7f90f1d1a5640886948f9b203c34a47cb901a1a523e4c8090d2915463e88550899f1f2426747218f9a133a38fc7cb099d066e38f819a8e3b1c840cd471b8e3a066a373c71b03350036373800c8dc71b8c00646df8dbe003236ec6dd00191b5e36b800c85fb0c9417e42ff864a0bfa236c4a108d911a625084688893128c224444b8946112a226c4a308990f8625283e087bf12941ef43a586820e921d4c34107510e8e1a083a2884b0d0c21244b7893e12da259c49f096512d624f84b4810712a4041529f83964a7a95bc32b256d4a960ef92a4a5430cac950526d8a4649b2945c1c909714946363925083e3153c94540c18182) (ReplayFast.packedGroup 6 0x17c1c34de3811e153c1d44dcf8112028a6e4cddd1b0e075c9f98de30fd6361c6e4803d1b8a09846e78728a7e7361c01e8dc504c210dc6e884fb27e5373e3808dcea7e7079439487011b92373e6e781089bb305b40844dcf82e2373a6e4c0e501c637646e485cf86560cb407fc0ff0b9e097a9f8c5570ae54fbe0228360a7db041c96385dca7d7171412c4b99861a2e629ebc08701451c96375872495cf0cb49eb4ad595ae2b541878ae6a7d3145c1c353d98b7e03b421153d594ca12045364dcd8fa217726e2c32b065a4f646c38dc51b9209640c392b127aa17146ec8d5d1702378c3ff82e11b994f6e3e887269b8b361c9ed93d91b9e0cb41958b7f05ee37126e6c2eb1b994f9e9ee82eca7cb13e42dd93e38bba4f863f493df8e5607929ecc32d05d64f646e682c9059e297a9eec69f065a1ab41758648a7b74f546e4832d04ca09cc6e693d71bc54f669ea8dc91b0e09ac6e753d78c7e0bb29eac32b065a096495885c51aba378c1448d86a7a70cb419793d180ba07d29e7c57d0b3d49f6201927ca79b0c6440453cb864a193c3e453c9a7922e6c1878b8ea7930c4c18c8bfca6ab071c9aa53c795b22ee418a8b8e8b9317342e453c58c9e19e29e1d01922f60a2483c53c18da6074420584c0a77f1804310538b816a4e2a9dec1cd03054eee09086bf277307149dbc13d0e0e1efc25d53b582ba199423c51f98d7247e29d9c0b7017200aa98cd31906710bf60a3864f05f94ec630a82bca75f11fc1cd91daa75b072425d42a58c0a049c15253ab891e05ea9d4c1210c02112a9d3c491172f0c545cb53a58f7e1f049d1c7ef0fb6189c347859881fb0b4c07e53a185a6047c30182a4a5eb14c497a539f826211529cec48114a14e6e300862281fb047c9c140f981fa03e40da43958a660e5259dc48b091a11fc59d5399808a01fa9cbd3970916123c5235397955e1234528539387ee10329c6c11702f92fce08f812117e54e0e35f9373838a4dca9c0c1c306321aec16b8334a6ef0cac0a881b4a6a301cc92e425584aa4e629a7d371272e00aa9a4c593018a0fd25e0c12717814cfe13092b122614c5e0e59316a663194c9a552a182a24a822a3c1cf252915162a284d10a8d497e0dd86f90e2e497a991c1c926094ab624f8121255a12ea98dc5030bf94bf60398140a5f3040c0dc8178a4a706fc92952df8c9a19e23c4c7890f814ace0f3823f05792f6e0938bdaa56303cc12b51f9896e4acc33b4bdb89460c94302824105461d2c34a4bd7885610fa5e9c6b925bd2f3e1a5834908ed2f0630282a297530eb45d44787a6ee1e1a5dbc71d0f192ea634b869b08f606a43e74b97828e193c9a7817a95cb01345724b5184221682572c50f253129ae04f8a158de21daa483c481253d241602f929c8deb010c94d802a8af31c1c21ac7590671033e0d982288097033c21a81cd0dea08d411d8ba916a22f5c0258bc717a6072c2bc92b10ae22f02025cbdb120a2f4c067823b17ae2ea421a92f900952416067823b17ae08d45a88ba9086a07340e592fd0af110d657280cf175208ec5eb823516a224145e0890717a610d437a80cf12170744484c6cd0981241e0de848d0af124162b884348af31b1c25b87c10fb6496c2998bb6886b2f6c572843506362ea221ac0cf04762ea45eb86bb26610bfe7b58ef504063c22067c6f5019e0bfc2b88bc117522f1c5e986c7030a47e437a8bc717a62ea4958847f034a2f3c53582f3242a0b8421a8fb50792458217fcbdb05fe2f5c06786f526362f4c2bbc1cf27010bfe5d48a15038e033c98d8bd30097073c35d86f51216241c4848905030a060c94a814502a605340a78b97179e0c3c32783371f7e1d543ab875b0e9a1f4c3ed924f05fe045421c8431010e00ac33a859f2312466c02584f70b7615dc2bc803b01da4a6298dcba90d7628540e380cf26520c3c5cb8151061219945e7848123f14c2e19b817b25f71c5c3ae40cfa5f62f6c5d48a1515ca1bd49858bc101323efc1868b97019e2f4c36686f5252e05de0ce84c0819f28545728099175206ec36380cf091a05dc5eb530ba71a4bee5d48a1515ca06ec90b875d0df24bec5eb823716a24c6c3d552fb942a1aec18d86f51f7e02645e0919d09122f3c9a8935326452f269b48356978f1b3499f46f58dea08ec9858bd717521b1437a8bc908022f1c2bd8bb7046a2d4405a853325f61f643ea87e10e5a06cc3af822d067208140ff9348a6172ea497cc1c314d54a160a3928497932f4c97c8bc8a5db15f492c87390b3d2f265e48bc117ae2f4c36186f526162b940e692b1096e1f043ed92ed0de94d360a6814f00554c2e36186f5091a12dc3e087db25db4bb45db52b188fe4ac25e4cbd317924be60e28a6a97932f245e95285862a4e0a92ec11f02812f265eb86f50d864c0c97c46f5942a2f2437a925d080a0ffc5e08bb7178e02b411b8ba916a201d43d586f30f064e4a92eca15269a497291ec0712479497692e8bd717921bd40e78ba9176e14cc9858bdb142a2edc03a8bd70a662f040c2843927360204942856d0a8d4e6e50a8bb700ea2ea453582f301020b84798530b8b3a1f843af930b26394e66158825aa7231e943c2525d942a49749a6c1c114d5497692e8bd6a5cf14cc03a92e6a4bb1bd42b88bdb24ba2ea29a3c151252d1bd69a38a1517a6072411b8ba916a2))) (q (q (ReplayFast.packedGroup 6 0x7941bbc2851da90dbe26d854906861e3c26786d7084611041b7837686d7177430c8542812f3bf40228ee71e8a343c7a284f905120114773855709b615242dc835d005a003c1a187970fd21c8421185dd088218641c38f650a1a0dbc1b583670fd6136c39180970dae319c044858d07de173c7b14f65801e136c22083870512155c022802d1ea6503c7ac4f45808a155c2a485b91de63d143c987791df2348604483c71a413d16022842508c63be2773c1d703b63b9a774d40f1df13b46768827304ea3b2a768ced105123ba277ec045280e3d9477e80471dc603941ae802d0022155c1de846128061e3c21284c7245a3d12a01c0451dfa011c77180e5005a501437e94030211504628a92baa80f01140238ee3005a501c7ba940f811203940b783c708c6042437e876d0f1e0ea4a06c4cb084950262d5857309b615542a986310b9d501e02280471dc63bf4a02c2831e89500e0b78f74a7ff145c1c246ed82121bfc37653fda46a10943c786fc86ef0e1c76c4009884600241bb53f789f20a149fb81e4a7f70a1c0b69234a7c3196423a522d850605b491681e4a7bb155c1dd53d38a1a0e3c0278374a6170a9c0fd52e5854e096a935c79724171c0c0834e878c2e4e7a73ac4d309a20f8c1c28019077538ae01c80331d75351e0ac83029a5f03b413582491c560792693c03d05ee038c10f87330e5e1d143918249098e079268dd2e506b1345668d808d1a6a010427d8d271a2a34bc13880e303ca1ca43808d470211398627d8e5b80820792725cb7f0c4538ae3a087229c1706f49854df981da16fc2124dc99ba21f325bfc75f0fed2d1e5a381e916fd36fe0e1833881171b0419c405183b2022c028800c9b0f2ba45f0830d17b9355e23184249a9b1b5c37e4d4782e23532046cd1b047e0bbc04684fb09f237e2694c1ff1c55343e39587ea9987137426a85428643191c19682f0811b0bbc0ff83211a1e361c04645cf89fa36fa046cd1505de01042e781d91986351c6948dc51aae0a2404687ea9b8b0cac19685c5051a0962190cd0f047e35ac6e48dc4811b16e4072834305de076419087230e521c9c3c787010fa2108c2129235020e17742ef860102421934244814903721ad431392270fea01343ba819b0dae02342354df9a7d6399c1468d989b93098414493ea9b8b38c401e85cf1cae07943948701246a05c472d4d0f85de0cac19692b10516343c6ccc1ff1c29362e11d85409a1f0cb419592b104c201049f0832d06564ac41308d0f0b6e482c6ab8d2f0bbe19c46a64d8784060bba690c46307512e3e0b793d685df2e3c17783d31a424f4c0d1832f199b15ac11e4b8f971e361c1078ccd1b1633345c78d8709ea0bbc1e08d211b8a1ca43b48d9927fe34826ccd3fd06a9362e5c78d8709ea4fec6908d9903c9333669093d3171e00cc01c8ccc9b0f34849e98d8727f60bbc6c58cee9b0f4fec5c78d09006634846c381e5280a382c13594069b0f4fec17787290ed2361c7308d8b87a63a526c3cb8f00660bbc1e08d8706a92e3e69093d3171e336c0178d1a971f2e3c1778d9f07a636b267ac0b524d52e3e9fd8db9065e348419681f70a0e13cc17783c11b8a4f4c67a83550eca1b6c3b586f11b1637242cb85370c322e3a6e4c3c1065e08f406394011a35361e9fd8d211b8a0e441c68e7485df34846c382ee9b7f16ac29e47378a9e1cdc0f84cf587160e4467a42ef9b920bbc677ccef09ea13cc6cf4cef9cc213ec6dc42ef9b9234846cc82ef19de4f4c6e28e751cc234241c6804f00820cb419781f503ee501400c84db0a0e382c6fc81e51c8e1c8c17b872f0db207c41ba8e8707ae0eea6d2c4db0ae5363e14e8d0f052933be6908dc91b8a392c6908dc905de3664677804127e933be6e48cef1a41343e195832d15cf03cc12f42ef85de36646cf8ae7171f0cb440682f11b252b9e6e28da51b720e2c30c93d319b6501401a8d8f0bea0d5c6df87670b763732177cae71b322e3c177863f15ce4f4c6dc8d930422336a177c32d058e0bba5c7cdb9065a36fc9ee804b0c3e0bbe1778d9295cf3664573832d171e4f749e982ed1a12082c7154ce3865a0baa5c7c32d05d61a7c356864900964f4c1078d0f0c3e339a573cd992806338c5739409071a083c6fc8b8f1c8d50266e2820f1ce92e3e19582f7171d2b9e57393d31a112b9e10693d315ce339aa01ccef1cc14f9e30c82c705de38526ccc261280650246c78d991b264f9ca0482612806363c6cc8ae71b25502e36b86e9013536661318d98a8130984671826b27a6501e723820f19d5338ea018e0b041e4f4c67153e7865a4f9a677d3d3041e33baa02c32b065a0cbc0fa801b04be13740fb540386560cb4197825904ae137400d81fca7d70cac1968e6727d6380a725d4031c960e3c9ff54039b8a4ff61c5839127f95006043809ea7ff4f4c67753fda7a633d26e4cd211b920cbc19684d103ed4fee6c38d20a7f3003c1b043a78a9e0e9a992c4db07751d269d093250e9137762318b1e9b9334846e483609ba3129405a819a9b930cb4197800f03e9025e39187290dae1c0404b81089b8b0cb4197852300d207f26c3c32d065e1e526aec6690bbd34866e48d5d1a4210e46e84d219bba361c1e48d209b0f361c02084fb1b8a09849efc35927be1daa9fbc7290dde028a9facbc903c90dc62868370a7e7) (ReplayFast.packedGroup 6 0x48c9bc4d838ce238d26aac28b171f060c08d476580ba01fa07ac4ab095203d236dc0f304b914de742843300a23aac5c784391cbe0f1427883590eca1b6c3b586f11a1a186429b8d07041e36da29bce851cbe0f1404484a7095a35541ea85370b2e2cc606d84148a6f2cc429b838b120a39ca6aac4a7095a3a4c20780c7013d34362538ccb8956117a5c7c03b0872397a598c4ab095a143c2868ddf071239ca595d2f10b3d15461ee878b0aa110ce028843b1afe35d41e38089166210cc6b684f300764dec3b586f116552cc66bf81a5035a05fc5988503078e12a46bd8463171e358c2e28d5b1ad205cc58f8adf0ae209dc2fe863f1ac92e3e28887970e56356c3a7826b1ad12cc604483c704c2356c01c874f0e521bbc595c0a3114f05cc6b4474f89ea48fa288c4631bf10a3e2e280f3051e0972249c173014501462498e651b7a13ec6aa803b1d524dec0288ea91b061dac37885111bf5014621d80508e371dac37880a28a2314446aa84931cca00ec5c746df8c421fbc3e54511892639941e083c32665124e21b805080af015c2888374888b16e4963923480a301446aa806f1d120f1c754406f87822002028c0511cca01bc9fb8e791aaa12ac0d281ad095212b421684391d523a8c6c1817f02de1114744846316562cc41b28b10888b12a425683d1076e134c9f7406f80a239940378e891d5235540d281ad0872360c0bf816f1d3212ac25683cd16362c749be8b0d06ca39e2037cd551a1a00bc0288e651d5e3ba40d281ad09520d040448ea9085a10e47518d8302fe16e423180e502de229c588842500de1b8436f40519da201420b4d2b50c4d01460288165894e12aca0140519d5e01442dc816509ee0d643b387d10ed61bc42ec8ea9095212b423184891d12155c1df8d55010a028a028c1651d5e13dc1ac87670fa21d8c3a0876b1dd2332c255849d09523a8c1a592711c1a11142dd870309ee0cf413a87c501c6177c2ee81b9029205a41248247091211a418a811f0f4e1eb43a3874f0e3a4e84028938482cb3abc27b83590ece1f443b587030ec61d0419e8ee9199612ac25484931d460d2c9388e0d03ba16ec75484311b0609d43e280e30bba06e40b282470e36123c2ef471b894e12ac24e84a9095a32c46578127275202bc3cd871a8927124c75452db8242071435c92db096d124e2498eae9c930b9c913449389ee0d642dc87670fa2124c99a85de892713dc1ac87630f1e16e421280e51dd2107c3b38e49266a1ecc3e884f709264eec2ec54038c32117a9fbc4ab095a1b8a9facbbd15b6120c5dd520b878a0d62724c27b1c9111162188d828887482c3b543d98b8a0972059c44508860f6c1ec9288815f02bc05986d69dd33aa477484a7095204949cec1a5035a060a9cac4ab0952340a9bec4ab095212b41c0838309b600641df537b87920d62774d37b0d4a1a74774537b9c923aa425381a5035a12a46c1818102e2292c524847f0ae2291a963d2c70bbd4cd63388e48824b049499a8ab9091e2aea99ac48309122b02999c8011d1108ae05a822a993712ac2548c950902326a987c3c702de2c727b2c6a50d3a3d162fc86809dfb340c21f4ee988761a02773c1bf1db71bac25b4ed1808236f2767c6c71d9b072c9ca4d338d8a15ec0e38d3306711bae97885a08dbb027c37586dc9d971b141994d33a61e1d6a687d37b0ced03d607a842a99ab0a0c72d4cd1854e0baa390cd550e4233441078d1e8e43347c0208d1f1a661c842798cd51a320a0c9fa4d03869649c266acd1f0406348c669c05d2539200625484ad0fff155c1db4721895612b41c8838b19a234f4371c05f070519ee35c867a8cdf180409086c105ca0ce43ac87070f361fbc0a085bd889a0e3c31344678cca0574184437786360c5453e436f8d7619349be435f880a15da0b4c5bd0c9e09220b3c06926690496524939d149502a60ce9332812f1b449954053808a011c77e809700a63b2c05482871dd902a602280471d9603942dc835d005a00440928ef3077a118421287970e0602a2092c045008e3b2c0168ee881534fec7764053805a0ddc77e84f9015248b414481d70b7201141a187eb0ffe1c8c39487270f1e1c043e88425084648d42ef85dd094204840b3816302de1ad432686010cf22004402879b0eea113423580890dc6014c681819a81530ddc77e84f9012e16e41ae8045008e00b400880a91da20492054c3771dfa13e404b85b906ba0114023802d002202a4769827f024b04940f240a98022011c022809706ee3bf41ae835f005a0054009800f068a02a2092c7230f1e109423083bd1db6118c76f40a999b2335405484ed0b9a4c2c1b78ecc8153334c66b84f903ae16e41a185070e420ef476d80891a1e09840f28ed50e461ca4393878f0dae133c37787d1084a108c2a5854d0bbe17741ce8467024a19bc30093f7013e1f340b480a90335343e28384dd03ae097417a87371d9d1c8627c85b908c210943cb872b0e4118c62a085430b1218c21bbc047008a039477e8377008e011407284f90b7200b40f287270fa2177c68786711dbd343e023804501ca3b5204bcefd008a011c01685490aae025c0728ecb1db6343c391876d1a423b7a687c4f90e410dbe1018ee10a8615042d48630812f3bf42ab85b9008a011c016800f012e3b2c76d81d709f202241b787230e43)) (q (ReplayFast.packedGroup 6 0x11ec35187ce8a9b01049ef454b837e05e229bc6bf2735143e3e3875f24a1143601e82890889142e2dd82468a13129c2548c7f1622123c64144cf851209d46c844cd87164b5a232c481155d112e0728d56886717142fe43a1874210cc22584f5007a10bc21b8e591c6a34e4072922c889710dc6d144338192149c279838b08ca10cc1068d9d1a3e002401b816d01ca09e496a44338a4e133421d836d007e03241c584f306ae1dac395870308ca109421984cf0896396a267c0e5007e347c6ce844b1bb113366cb85271a5a002401b84f308ca03949168e1288cb03241c584f3085e149c6a58009006e0d5c3b5872b08c913263cc87ec88cb149c00484f3085e36cc66a8e4088670a34219444b889636441418e00889709c41368d9c88671a940d685c5054e0c2412c44258a4e10940048d22884b377c064844b1ba60e2c2198ddb084a11944008dd488cb12a423183c318d51096064844b1ba60e2c21284f306ae1dac37883c11a4605bc23244b188c650346904465a7ae371a225cdd707a6129c25684498b621032219c0c9085a374c2798425071610b46e984ab09520d2c9388dcb094e10bc6f282750b76500c9664425808236221c4c1d70fd649ec10e40c9871203221edc28707b5032625584ad01910e26212820f07110bb615382ec884b4fdc73680db27ee39b425384ad0b62105220fc03d24590f76022876487b705c433884448743149c1d04389895612b467b838919c10ea62ef804125950e8621d836c86eb1c8469c436d80123462075c2d701d304f4065d301066900860658b4280130024010880107a203a440083d107820f3c028836d0de21dac0758e5486db12a42568557077e021440083c1079e3a4c2498e3e82d71bc4a0040cb9976120c65f4021801220041e083cf0072014427a80210ed6032c0b54021895200242568557077e0084042801110020f0401c80510de21cac051874f04c2058408d88a71afd05ae2548009095a155c1df8021010a004440083d100a206940d68d6d1cbe05ac37787290cd61d3a0b5c3c10072028c0b98e3482cb03cc08d41238e360d62075c4f3019503a601d8da281cf0a846e940cb86aa0e441c58e6d27ee33fa064cd890712369a02ac1cb0d8e0ce492a929e809b28541aa400980a212ac2568433001235fc6ba804d00aa35c41c493f71ac2082466c40559b0a35fc6b684f100764dec3b1876d078e02240d281ad02fe01541d4854d0a96133426583a5068212ac254838b07b6032c63c84f100764dec3b1836d01921b5a065c419087d032609184f100764dec3b387b30fa23314255849d095235ec1a592711ac603a406586010191032e22587a10f361c743e5816b0962125202ac0e709e200ec9bd87670fa21d8c36c8341198a12ac24e84a908c611946bd834b24e2358c0ee85bb0196186c30e84cf0a960e843e6879f01d61124225838b00aa0dd2075c4a7095612b465584831651039e25584ad0a1e14346b083891ae1032e2dd80c98bb2015e3388d68809b0f1c25584a9095a10b46bd84631af201346b883d3192a323c1b28c6a809b12ac256838107061344007800d87a60d82004c4390a6e10cc02884310a120cf4279803b079200240068e811d1616e41ac8763009a133c0eb8daa809b12ac256850f0a1a37541c48e6a801b01442798431009a00341078db2809b0f2401d8d210eee0d62006c4311a024bbc747400988620024740854f1be500262658537086614241e4803b00a213cc24e83590ec61dac3c786f102ca3324745800919f20e4400684250016039c075804d0afe015c05780c9013d02be5db83dc80af0f2401d816b01960272026c4a9095a31d2006c3c9007613cc1ac87630db212ac256800d27a639ac1c482091ba90036328839119920f2401d84f306b21d8c3b584cd067a127402b804d083a02bc006404d894e12ac63d400d895612b420e850b001a39ac02683891ba9015e2bf8651079200ec27983590ece1f4426584810bb2186c30e87c90f9a1eec264818d0975002621981651d1614dc28483c90076014427983590ec61e3c36c84cd09960cf420f865127ee39ac1c580570012107428580af815e021c2bf855089931e2c1ee400989961324004450b883a0db436b4057a7ee39ac02b8cd31ba9107e03683c9007613cc1ac87670f661f443b586f10ec61e3c25384a9095a107c212800b01c2048c3368caf1566071409d87050e0e31d43cc87bf071612ec342844c82cb14dc2198509079200ec02884f306b21d8c3c784cb0d3a129c25581a5035a1aac2318511084a03840b28e0f1b86083c689804308be35543244165899610cc29b8509079200ec02884f306b21d8c3c78463084a03843b68089074a1d9c3d987d10ed61bc4285871f02ca1764338820f19d91c7e044866d894e12ac0368043280617642ee866d04c2046c0b0809d092a1b9605693228a17132c21985370a120f2401d805109e60d643b1878f08c6109407087670fa206940d6850b008605942ee866b84c22e3a285c4330a6e14241e4803b00a213cc1ac846301121d9c3e8876b0de2129c25584a919be0e4463f9403099617642478a9900e20272284c4a709563944a018e69086239640288cc7093a368c0eb85090a9e37ba284c4630b7213c41a08d210ef61b943e886e10e3e176420f84250a12142c286866b0cda) (ReplayFast.packedGroup 6 0x50de2a9857296071204581512ba02644ac1389070a86b072c25d54338ada13b2a18c7d30ce5459e79a838d22cd50bea179431144a0b7c4f4543185ae0b644fb542f8096282c17289e4a757092c9d58306814b07240524e0d8d8238321bec37d06320c6c4fd437d940e0c5c50b417d86fa01aa086c10d02f950b69d082cd10b150ae35a8c5ea853259c1658928a84f0f0c7eec3c91fb950961888c04a847092c6a3542186ca30daa0fc6c5066950765828c01062a317aa0dc4831871505ea0b8b2728330c3c5785417a5aa0c3460c5147a28e09ac8565135a10e44d413991a09e8b1a8c34d8f44a82b4b545624aef861e2bbaa09c0bd07e12e565ca8ba718060c44583540f8d7e1b0462d4ee98d823ba2a06c31b197d501e246847f167150160e581bf038a290a5d8cbb9176612045d854038a360e029e9c4d127a54ffe6318b07062a300a9fdca5f14860c745494c599616120c62c4bed8242047c5f653f7a7ee47fc02582e510a94fde477896705be217a57dc30b062e0c6457d53df951a06e458240e9824203a29e9c4d30b292f665ec831b15c54eee248848919392d4e564831b16a52e569dd8ae3061a2e529ddc31706162bda8eac52f1ee647541c691c4a4b318041b2925908992f061208bc0a757069c15c45bd85ca16f2907d20f27892eee24584811775499e2418149246135fe24792671afd4ea66e58624a743217c1698912a6c30d949b084baa73f144c2a053618f124d829c7c1bd062e0cd284dc4dd09c616522dec1210c02070c360831b1012426c3ac879b0fde16f2096c2b9056e04b40fc51cf8d72040c24791cea70b4dec15e4e4b85ca4e042ea8e4aa5271ad40df9292a6fb0c3c6f0537b834e0c1a214c429075a11d29bcc24b060d4dce0ef81e1056d4a4e18e9292a39f06e425b87bf0f7a1c1c38891cf02794a4e24785d5252612da2bfc58f0afd490e0e09242a5b34b6409d5223a4461c7a314c629258d03a60e180e8a13b14bc05040e982060c5c07440a1859a0282342d09d071a425a314c6010f321fb431346258c521a1431253678c02189a8e6cf53239a0e448d553658d72122c25952938f7e1ef43f787d30c461a2c9494cf999f24d5e9c88d18a64702d4302c1270c091c6638c81788f0f1fbc3e985d5264518161b286050f0d43ae43690eaa6a71ae49b95169a2f245a41c59160a6a30c646f0524380e6490a99ac6bf09754cce125923aa227449c1c89112a64f04c415e53238cea1a2c31152d784960a6a3c3c78707bd2e3e5c790aaa4870484963924302814b56247831b1bdd4b36080843e9ba31af46e84ab3956646fa5c7cb8f21254b2e08f9372a58f048495652b5834e0af2151c11f05454ab61b2927d8c0211323a4c1c50e9149de36184baa4e31b0c2595259832a0f7a847c391071e423a91fcef521260e44855523580820d62916c60305a6189a375c6c30dd612ea912c6c726e5032e0e18103062e032c09f52178d864dca90ac42708bd1d4e09882ba872f0e5c3a987dea4274584796838d22d1482e0de91d1863620223d2c7a50ead050e3238544827f050c0c5813ea39f06440bc51ad8d82426a876c2e7151d426e0e193649ebb011403d40a58d7e02927a8c06903f135d630192251ae93ba676883349cb73bd472d90929da32dfc3134eaf9eba3ddc1c58f509d53019c22983869d470714301811f0d7e12ec3df87070e8e1fbc151813d04ea188a74cc6b50baa188a744c011003201fa740c603023e4a2273cc05d00b60af2736c6bf1cd7071425d4e41a0e639047754e65802249da72dc38d213539561b292ff089a1dc63cc87709c830e3483a4e2b885a3a1a706c1cb014937ee3028df986ca11326f0c1cb1bc137ce079825a9bdf4a7c92a87609bc31b1c99387609bb3117420a416981f210aa052c1690975028630186268003029400080a09baf017c9ff4dd5a56a12ea6e8c5990c4e372e3f787d89a9b35340844dc7839a05f26dec12126e536ae02f83849b4f038c2854d2f8b7e34ba693c26d1a4d1cde1a087369b13071495648a7914e46f2249c0870925095603282549aff06fc9d54d7583824d426b4c6c526a5355e19792128f4303ec3d0466d837e19b26aac03b2415133627984cc9a9700dc9fd4d2980764dea691c3291ba1346605a938e99f3052c9b34cf786524962663c4fb198d1c6e30b871a94f3010471542fd862a0bf23f5c1bd242d0cf619e8a78843b076c10e41d783ae1faa3b0c6c70ec115461fc855099c302f493e4cd589524852664c4251bc1331e0208354998b33146638947061a22e2663c30f0636223a662c92f12d20c54449454d89f615322c3c4ff0c76161a65dc5130a2a1ac264ac50127dd0a8e30182a2991f12dc3c483de98f3054c23c4c7589be135c29e4c6b80ce0e0a5dbc1a7033e05fa031c063036902e60e680b9036921be5db886f114e0e3c8de486f90de3d2a5dbcbb710de3d1a5dbc8a723592ea617481f6971f0e2c84d4ab3a3a20e2c8f848a787220e348e7486f9ed60e2c7aa486d87220e3487647cb85de080c69447a1835a06ac3bbc5c904b91c8625680bd03691c7e0e1813c8e3710bc9cf466d890612da335c86d10de13b2328c1bd038e070c4f1461d8f621e4a30dc30b061a2b822e2c57b015a1d743ad86f90f161f6c9ab80d08aff16342764551875a2ea4260819d0342)))) (q (q (q (ReplayFast.packedGroup 6 0x34a2a85c0bd07e9542622c8542aa0f08d47a8550580721f921d5c4a50942023c2a783aaaa07017c03f5501894a1284a804371894a128c1b8550181120e9230ec16f0842187424a54fd82de1252210c4a109460394210535d874a1db43d7400d8a0a003293dc5bf048d157e2af935c9c9307040388e48a23301a493d510f8a7614e4276508f8da6162426081a107e93c568879119071e3c527eacfe91faa0e3c1c58ec51eba3f32342d4fd211e1a12a7fca6100e2283293dc5230709087677d8f631d8e3c7c27c8039043a49ec0f254fd9df63bbc1c58ef0a9f701dc03a89e4a9f30f0c2a653e389f24f8aa7bc0711489171e2e585c70d6128a654a8071145117062e185c10d6110a632e8428a66f071c99b52e9816a4ba2a2ac31b28a953d629794f3a3161a3c3134ecd8d8a3b32303c6090c0e13b2a78c339032a1d64a77c70725f953b62bc813ca8671584a19459f8af6167a98cc1c7263153ae0e3807126334c64068527d824249f2981d30324b54bf60e092fca6034c04a16521780ee485aa74c6c32759539e01183bc97b70b045ed40cb85ae032aa72c557077d538e1c0940329c3147c358453d997614f28fad3c923e9459e8b3916ca9bf0fe49a454dd83be08caa6dc1c7290d5366203823ca9a71c949eb54578a5e15f4a6993bea3eb30cc1858c0ea3cb47948fb846323e91ce62be859f0e7208b28c5c6bd28ad1e6e2bd86bd0a5e16843ec87df0f36536279fd18b23460e4479f54d98f164962a6bc52f0c4d53562bd948680b301f402c805f07e9534e6e585a09da33b4419c4113834206a46e3810d02264ecaa68c55b076d533e2f78648a99b1b0476643a182024afa085c53b0a72195a082c3a100a1000e08580030209532e28b85409dcf1b0c773513f81ca038c89f54c98a0a0f4c2b9541d861e2d0a60fcc1f2839531e36186b918c5531665b8cbf09122cf2a61cc89185a0c6c58954c18a661672286c4f90a19095607b8254a8571afca15540f8d7a503a151c2d305451d4e30b87529ea3148c7a840b3894a02ca057c4a5015d502627e94088c6312b431852ed86524bb2a5fc5f90539518e2d29462a96f52fca5b8c3ea97f0b8c1738a86a19b45e4866820320f152f60e884c0a5b3071496c54bba1ea07fc85550d3a1a6080c84054b987923ed2a5bc2e1155952d6009801b00fd52ce109872d0eb1305661e8c15061a2c8aa58c015003a01faa57d0d9295e421a9edd3db0bc152be101919ea95b0504a55d30106610fb628d83ed1b5552a602e946c9fb30f0c7ec447188e2057aa53d47b1f1152960ac8308a35346a487082032119528e86a90830406463aa50c16f0212002c04e549fa126439c10191bc9f433e847c582031f9d5276874909504064712957c2e3157d49d60de947ca0132fa48048173041e51d2938c1d1080249d2804d465255e51e40b68fff04024022595c6c3165649c2a39c30d18253c367869473041e080487b4c0b96260c34605549b80ee4abaa4cc0771e9d525e05a8cf68a3b14740fb4be382422f8aa44d489285952565f382cf151d524e8648f27040241c2979c6c325e6167aa3ed47d28595246351869b0d01523e12592b6a91b0464024548b8b7600ec9394eb580ee2a3a2cacec7040e3ad21f4c51b07d21652a44d3072895521ea3e931ca90b3adc1c88fb0a90701dc0a04ebd9d7a0e2c76351d987220e348ec54818a6a14cc561466f838619baa3fc52f0d7a18a2a3ed30728a50e9e04783a6a8f7420c1e290848107020c9ee4f0d9e1a3be41018f72a8f33e541008fa6a8ef3ad41018ec6a8eb3e541048f84a8e742d410490549793398427d80411791415e82b82f0a8e313dc85c5369a14608248274cc79cc24da4663546f853a415e153829a9dcb415c77f8efb1dca081c7754eff9dfe08340ff8f0e9dff3bfc7995057a8de0844102820b20ad51be8689049041241fa868c20f04024342a36c51d03f151ae28e823103f13bfe1018efea8d316ec2ef54678b72177aa32d4651e863bb41018f00a8cb5194845820920955196100820f21bd518e289945b89fa150276dc6c31db53c26784945aa8c330941708a949e1351847848ef4a8c308141059050a8b7433483c82011e590bfea2d82fe9e1307fc784545fa2c23cb41c89178a8bb14d42998ca4a8b7516c104820f20a1516e855820121e9444e8898f1aa8533cf48cf839123114f7ea1493de8f131e249c554598ca611aa9efd40527bd515e29785a0a743072c439c1c310e52d169d08b44a8ab0524241854aa85b1b1419c53a1a85a0b949d054538d8a167a978d27125e216721cbc3970b393f5e1c68fd6a8a3045c14e544f8d864dd2a26c1cb26531b1c994544b8d8a166aa24c5f10c91511e362859b288b4c1c98e5443833e06bc06f5429a80a070c0de8a4a983f307c187831b15e9307e60f830d167d1c6632781470e3111a63268149091211a238cc7190cf1308e12f829a968b50a443e4af9968a0c3c18d8af8968b2d141868c228867140c219516f878a45ba6eac6bf1baa14da513ca19144d51061cd8fd8a87f289c18e8a0a9b1305246c4543d822e061272ac0730a5e18040908e54a513128c3009288943327f44ff83151431483e90792848bd317a414d543b86220c4c585542b8d8250aa4fec30f063627f25bfc5d50d6a071c16c93cd16fe4e6aa1cc2832081) (ReplayFast.packedGroup 6 0x255c22e895f091e1ae4a9488c906520d1c1a4834b26be24c423a8bcf028e1a8c0d483f712a602d4924885e8b1319a426585890e2a4f04415471586960d242c486690996552c4a9935726be24c4a9488c9016a253c24881bb01321c522c4c66909960d1c1a4954d0b1216c41f7554d92be06fc35c894f092254a446483490696254c25b87bb0f7a1e0c3e98d1912b64d7ca978930a6af256c4a784912a5223241cd935724dd552e1a383490b120ffc1f755498802504aa9cd3912a7222eaa94c2352a51551e7558ea0a8f321c49af885a926b0d241a5893526be25daa3ad475041e51e2aa2c3470696047c09095439246550674389b0aa7f01ec437553daa7a274436189d8aa7b1af435f89ccaa7354e44ea553b911a3a1c452553989062722724c6bd0a623922a9bc57b289d4b7696e9252a7234e44244848f137d4e46457848111551fc699c93910fe154d61a3834928e2256c4a5839b090a472ca99c36508ae255a38ac7152a6302640bd552b868e0d2c301860112263a1c4ab5529846e54a2a20c117087d4c364a7882b06922f1c986889512b60264a205529aa46254c4b1857b105602b4a94896b0d6e54ac973894aaa5f0c549e25529aa5254b69f0895aaa534a9c415952900ea252aa94c9632a46254c056952926721e3437d80d12a57070442f552992c6135c26f834b129615042998f732a4f118c7b853e186920d2c9f055238b26548aa92c9310c9a4d7c4ad5523868e0d2406283f6a9db0d1c1a4858907ed535e08094eca99f16241f7547182a62f3aa0ec30f25714ffe1fd83eea433031490c53fd8c1a0adc290812c97330c6c56a4afb95aa2bec5cc53ed85ce0b8c54953eb830a057a9f3d17b215a09dc8d053a385d24cca837d06f050a3a82837d06f200209bc7f8506f84da0a1c837533587c64f72993c24b05e54c8e227843ea6230c3c9e253038d92533a73ac3cd1ce911be237843e87b30bac1ec82bca41f154c2aa86b0984315bc2b184ec980f0a441794b89a33a46241e48fbe95ef1ae4247920e8bdb4ffc2f68af7063630822f6c30d28390b165c48c0705960b145d345e38bc617b427652e395260c4c53e4c0794d20b045474be7863a301a5c4cb8914ee0b5c5f352d3807e0d52201c0bd0b12100c3e752b1891a4bca1cad2770f7e1dcc1ca527b8a661b0c981526583924cd292ed2d30005488e30b9326a2df3a1c178513b87c64462876c5b50a8939d673a83e306c2003c0089325070940462dc93e2a01b0f8c1c247978f2e108a755c273050a0a248064ea19d4209c4141913a9d4340bc13590109d271804a6b4e85861a4c7a739c2cb28f905ee0a3831502f52bb6165925c95ab2b5457d943b15d9028e0448173078e028a733c4fd0b5615ca307c4ab0c1d397e26a85729caf16e407293ec9c8b08bc0fc40d381ca107c14184c727f90336066818d01a538c635e875927461d6a193c327023e1c72705c6bb029212247054e29840a08243134e158d6e4f12704d2651a31380e1719250848b16ec17b82449bef0b6c173804a9bd7253c4a6802a90cf219c432802a8af3070c2bc4ddf91e2012c47b92c711f137161e084ca9b6f03b493d4d9fa5c6427a6ccc55707792f865438be1058a2e7250acfb522de458204eca15013935aea7283d49a6b13cca38472580720794392809a9a2b0b8c8764d0795860b846304cef89c2136429f4b4789ce13642b944cb89ca135c2b9421b8d8204849119366811b0ffc2bb400b9c6237ac6cf82ef00160bdc701808d1cce37146cc408d80160bdc701808d1b3e00e4196832b01fe395c5a382ef0fca1ca43808d4b1ad60a2c6cc400b968e367c195832d0016380c07f808d1cae00e4265828b1b8a086c6b58e670e521c046a544cb9b3e3664177400b9b3e0bbc6cc800b1b3e086c01c8d3484372d1c1308d9f03ca1f946778e670b5a18f42a2400b968e09846cf82ef0e461cbc3a081ff1c2a341c2658249048a002c0f4821a9a0f1d043978b4704c24a3c10f8d1500160a446838248968f367c177832b065a0cbc6db8ddf1c6209ac5a34ddf9b6e38c417b8dea9b6f367c195832d1c064fac04692b104b200e46b585b705124f9c9f14d51862a2ffa683c5bb1ccd2cc631d93109013160c991406f80de36da212c4ab095a546a037cd510072109474985b5095a01bc6838e93094e2cc2037cd511c523aac6ef8e85007210940378e5f10120f3474948098a0212a425683b900220d82037cdf7010e13e401c88091c1201bc535ca6b0ff938262568039084a129c0638e930b6a0f3c2094ddf9c523aac27c8d51007210941008ddf0a32382472f8809078a1ff43b5872b1cc20a147224e098a0238242a04e299aa200e421282010416377c714851924c238262da8e92901312ac2568391071a0144a8d8e72884b014410782031a0e04142128eab1012382414493e30a6a2f241ee8e5e9c1300246a848098b7616e470493951d411e1e35d82d910121d643c38756aa4314149f8551f891e06fc8fc5255a9d24954a16551d82a6073c0c045f38be617942764591865e1644358551b8a2e0e020abc15b02ad54662818572aa2f0574183c665060d545628b93f282af055c01555138b124e7a6bac2d31ae9539ea7384ec88fb06a423e535f82ba4d7a986c6cd02ee4c32a88c65d0cc213b2a87c4f90ce20a14a33550d89ee)) (q (ReplayFast.packedGroup 6 0x1a0c345848f0d7206fc25b87bd0e2202cc0bc88710c9a05244468cf90d7206fc4428d7e82f30d141a4834b26be216c21f8315028e04040bc488da8aa0f2a442c48f0d7206fc25b87bd0fa605b433c468b81660d141a5868b28822132345c0b3068a0d2c3459441116d1a2e34587070f7e39b2345c0b3068a0d1c1a5868b1d0e0b9ca2081c5068a0d2c4528121259a04f2345c2e7038a0d141a5843f0202045c09e811f11191a0e440867313c207140598345069610fc0808e6d0f7e1c1c173813c8ce70d1c1a58121023e1a0a059c0b313c222042e9868b0fea0b9c339468b8f8639b2339c6bf068e0d2c31185370c061a0a059c5d30d7202cc3459529115619cc426888505ca188c3fa87c3286919ce1a4834b06364b54247867305ca192c326847510e122ae1a4834b116e0c6c24786730c96193423a89c48d1702cc35c85d3095e0d241a5868b08ea54e41e59405253e1efc3de87c70fde1f4c3af88ab116e271418d8676915722ac426888505ca188a455c31b23a219dc172887091230d1c1a588c31d0e235a345c5d3095e192c3458bcf2a7219cc4488cf9109922462e9864b0ce61ae40e284b70f7e1fbc67c88b7110a0b9c3114885868e0d2c30086032a751a2e351864b0d421ae424f834706920d2c0a281a7035211541fb8891091e213445b8885114a22840e28329024218043454891868e1a841a581a708aa192c2e9867307964a7c18d87bf109a22dc45287ef05ca14da345c5831b9102ce0598101030902cea1e843b016519cea8f91f9038a2132059c6b9095e0d1c1a4834b0ce640948118d67205240ac2479391109a2f3c23a81c5028a069c0d486a10c961a8c22a83f7114a02cc45046738d72174c25788912a7219cc42688ab038a193425b94310f7919ce35c85d3037e12dc3df87bd0fde1f4c339868b0c9a271431182e710e122461a4834b26be257c4488cf986360f2a5e9d52910a11cc618d8e0a8b7f16fc3984b99881a105c595c0bd07ed2bee19183292a5223724b5c57b0afa259e4d1952311b9258e18d92f925f64e024afc30f0795256e1cd926e92af06f40a481788cef193435d8676843f02242a7821e92a700e4808494f835a1ac2288c04109f60f0c68d85109297183415b473181da092617b82490e6207c2498c76d0ec63552496c1510605244e13b854c91df1ba43b68d2091932e6457d489584960adc15a86a126f5217e11d897c905715f42bd89a90fe3548c472478183860b84a1647159d0e26da341c92d1d0e26ea2c4c85101fa230a1e5c029003e009400b858912d61fc438a83470796257c3418895037e123425a87bb0f0654a4464878112b634644a980bd06920fdc67089630aea2caa3c0c58927c225aa341d52911920ca41a387151056254c67089630afa0f2c4af86c3069216244b5933d12b61a0c1fe894f08fe12cc3dd849f017a0fdc3c089310ca61f24a9589670d461ee2415c71510561e04498482baa5223241a4858912d64cf44ad83cb12be00a400f8025002e1e143f8c5711bd51e1623f8cf88f0305449de46838796257c38a858912d60d1c1a4941312a61a0c4a78781112a4cf49d7895a8f031a0c4a783cb12be0d1c38a83492826254ca9488c90b1225ac0df848d096a1eec3c18d192a591a0e1a387150692504c2c4896b27c200941a28d6a8797252c2c4896b0e2a0744484858912d64f844ad871526da253ca9488c9068e0d24205840112c6254c2be80b5073634643c287830f021f5442f882b112a121c3f88683079616641c591ca905716244b593e112b61c549b6894f2a5223242a38931105633e242fc58912d64f844ad871526da253c1cd8347069254cc7e9482b926213a4014834506920f1c1e49111230e50f417b825d22791c56a94823d0b1225ac00f80170052009438a85671bd51c561e0858912d64f844ad85b126ae4d944a9930d12bd162638a895f0d72162444a952528e2256c240882b0ce6244c402482baa52232419495250e2a257c41592670b122254a38895b09024f3ca95896708b2255c1a2834b0ba610fc080811710be23bc0e292db04f62f4a9e7c6b9093e1f34489c7c3096520ae4a7882b12c6162444a9529119251c44ad89130f761e0c68c8953240653b29b2c34926ae4ebc4a95357868e0d24a6749138e2a4d944af482b8e2a257c41581c510bd20ae38a895f0b122254a38895b090254a4464871d8afa4bca38ac589112a54a4464834506921c5438e935706be217c4b186b707aa101c41593cf0fbe1be49ac894a8e2b1c5438ec94f0b12225433484cb2a6a552c4a94715868a0d2442f81c10e3916261a283490b124ffc4af871503761c76415840707a91c56a9488c906521c544b3952b0d6a54942c4926727fe257caa686951226051c38e554d894212944ad855112a5244e48981b910bd244ea92834b069224c49af895b02921c544b386b52a5654a446483290b12499c25086950e3b4d5c38e89132a9a255a489c34706963a1c489811f10bd54961a4834b0c9e54929ffc58924ce1c544b386b52a5654a4464832906920d2c24f81bf091e12dc3dd87c30f9a4f2ca925267aa5223241a383490aea15f42c1896327fe254a38ac58926ae11744af86b90e2a256c22c89572a52232419492672a9b048442f5357aa5223241a38349015602d4415895324930ff4a09471588b2) (ReplayFast.packedGroup 6 0x10d416f87070fde04f41438622866b070c36082df068a0d2c19a80eb0eb204043f783a18742188a339c6bd28ad0e862e9843e81670e84059890f13c2220416f867309d2135c2fe834506960f2c36081c329ae10fa287c9150a5e249a1d0c3a10652143c05984e909ae139426f93f70f0e21f42de86b51d321fb43ce887508ae19ac25187f10f924f2c34147f18afa160c43c954b10d51e762de8e990fea1f0c35a9293109a51c4438848109651e1e1e587f10166143c9fb84e909ae17f418c93810eb21c1c3c3879d116d1fc61a284e909ae02cc2fe834b002e00a43f847f380fe21ba341c64d0d050e8628783a123fe54a442882df11c90e8628784e909ae02cc2fe83a110fa23943f995288f3b51c43ce89c513a212046f743a18a1e1ad42ea881506322074a9188210c022dfc9cd8e4b10321fd43fb886b0f3e1d7c9e68761031621d46fc83a12782371454a482189d2135c27284df0f0e19ac22b935110e91e1e18c81c30f0d207635a88511c9618043018890902b54a442885d50d6a0d1c1a488cd102a237422b88d702424e6c3fa879f0e164b1c97e88d32a92208240ad52910a212bc22f84411d462242287c0b310aa0f2c059804b05ca207447f850f10292076059804b05ca1ad427484d70bfa115c47888f9103a1c1438587990fea377c749954b120520761a2834b087e115c08086df11f1205694f848125aa23eca3888888fe74e043ac875d0e0e1f0c3f988b70f3a51c44e8890713891fce0148345002e0d2c3f8c161023610fa3cec345069610fc22b8101136e1b7e090871e8b7b13a426b84e509be0d1c1a586010c0619ac74388588677343c3f541798b064d82059c0b3067627440bc89cd079621d411d862113aa1ad441f85bd29d5188617283ca82f3165c0bc44cb868e0d2c30086032a8505e6059833b02f222bc08b89cd12d627544e886b515f60d141a3834b12f214bca38843f08be26fc2e98e870942193436f860312450cee0bc862106761e741d084ca8f3b05e4310833b003e0d1400b8347069231d403d84570f3a50f44268899103a22cc452868b10de14bc03988a11ee63d3c7b183f9078622723cec179287a22da20ec845135202ac3f8439f8a5e35d21b3c345068e0d2c1b3836906ca0e7c20d879d00e6210c20e88448f3b0d141a3834b10fa21e420ec52f23aa118c8e9441b868e0d2c7ac84631ead0e7e41d89c310e239544e2436989d2135c272834509be0d1c1a5866b136e20e44da89af00e614bca9391d486cf13a426b84e509be0d241a783650cd626dc41c89b500e614bc7b1434f868a0d1c1a491cc86770d1c1a4954b06764f0440e882f106e51c41af8457107620cc1a788388677552c2748029003e135c01284e509be005c1a3834906762134431886b08ae51c41af866b10e2219c1a7c365073612148e5433b818e552c00f833b068a005c1a38349069601ec22b879d1142266c40a89730ad651c408b8073130e267c2428f611ede3d6476f8f4d073e0e7420e841b06ce0da401f834f25311e761a4879d113251c41af897712de0e6c24280711ec11e761a28347069201cc3ce83650d163d547a38f53080a3d641e189948f3b115c1a488a528e20d7c4d7898b073612147b0468b80e602b40e08121255a4c4c3ce462182f2007c1a28017068e0d241a5888113c222eca388117139210fc2e98457130626ec31089dd2a964f041af89ad109201ec4cc836500e60e6c7a946218c021af429786210fea1fcc3cf87db258e26b4a91925b11d105e60598345068e05e44ea888113c206e434583cb05ca1b0445588492782277422b898318ea26ec29792270c52229c20089ac915726646e2954b135a22044c1924308ae26ea345c9e111020e842b589dd109219cc1e582e5285a1d64a7789828743101c4944179816605e41d0887513a2263c455883f1186237449a89a3016a160c3454935868e0d2492448c3915620fc35a834706920d2ca91952913460c6c44284a50eaa1d5c3e98239139a25ac46189bf26be11d44a08bcf0d424f2c0d384550c0226c2494c34506920f52461c48925bd22aeaa285bd0d1625ac4e688ab1346160c46e952906360b948d6807312f122ae1fd9356910b0b94905468b8d6a06e4aa28afb068e0d241a5868b137e2f3c23a8145034e1a843258455251226c2345c6b50372551457d834706961284326814903363a043e689230c0255022dec0ad0156259a1d0c179068a0d2422b868b07aa0fe420283cb037a0c6c1d0888529aa276443c85bd13692216a6a897c8d1700a400f8025002e2654433896f131616f41e543a190d6266c4b985bd135105e605981790796115c1d0831b037a1244345836f0d051a2e1a4834b110a24d4345935f128a16f449d488586361aec24892df100a201c3ba875f1b8a256c905954b05ca26a2345c935135e16f44e2468386920d2ca3c43a187961aec248952f100e1d7c408920a82f30f2c18d86bb037a124443a89d105ca0cd43ae87570e2e1f4c0bc89412a62385441f823b139905e61a4834b26be4b7c4df40b382f21a0c34580b3110a0e841e5488d862a4af21d0c48f0d7206fc25b87bd0e220d141a4834b25aa0b944e2935f128a0e8421f4885868a0d2c96688848e2b06fc25b87c7093e0d1c1a59231064e048438a8928910b123c35c81bf096e1ef4388888c82f3))) (q (q (ReplayFast.packedGroup 6 0xd1c1a58e8709ca132c03b84e980ea2062265c367068a0d1c79484cb1e55139643189750242143a201d2a7068e0d2c743836709d2135c27284df023a06bca76850f0cd62064435886300ea100a287c1c30a1e14b603b8071105d143e1b38345068e3ca479581410e121bdc265897324ae20ba265c38b1e5a16d479944b388ba20fa20dc3672449100e1b28f2a87433cac1c58f32873f0e341c8916a86cf0f2c20d83a1057e009400f84d7068a137c00b834700fe0b54164885510b218341cf85f50966150420183670c9221bc06b920689670f2c1d0839f10ea1b1c0e584e509be135c274834706960b2442c8e870cd6106c259935710d608dc0bc8850896700941d083cb0592216430682d510aa17d415f86cf0b6a192221ac3f7082910762be8e0928a5106e1d08862881f20bc0e386c709764c543e089730dee548c3d588cc88070e8443a881910f253a40e486c30f824e243ed88512a4621ac98a857b16a10d9e1d0887510d621e436381cb0af649dc3dd87c103661f6c2d0820725d20d9a1f9c6c928910e8617083ca873f1174012439b8722446a1b4c45d12f10d261a383492a910d3e18d92b8866b183415d42d1a2be3eda151c6a10d0103f68e28fcf078e46e2059c5311dd1029635e839e8143070ca16402587960094052884510fa02cc9f089c5064603f415182d113a21b1c19a89a9015a4d1c05088b6866b009416889d10d8e21f405288450382548c47284bb004a029442282d113a21b1c059887d03824e242b489d885a302cc07e82a30cb6009443e80a5108a070436686810ad217e44ec93f7105651f207ec02510fa029442281c105a226a4a9188e501fa2744aa589d912fe4c74039875d0df21eaa07ec0a5004a0b4420e80fc85a300940528845015a0b4407e89d085a30094052884510fa02cc9f089c5003e005c1a3834908ae26dc4bf807b00e60d9420d8f5281fb0c8c012887d01664f844e2834706961b1c6f08b4527ee3a1c21a89b71b1222da052c02501fa02944e842a3804a02cc4a292a9061610d402540fd804a02cc9f089c5068a0d1c1a486cd26da52f42008457132a25fc4d489b707360d948d591cb07923f4a052c3cb0d8e50d43e3875f10224942050c14909061c52014c2e3299900961a783f3066a02cc9f08669068e0d241a583691d0e132c01480251cda1eec3c180a101fa100c204850f014a39b43df87ef0e8e1afc1a2834706960b4c3018ea3245a0a8c311852d071e0e442dd85df235e1f8c3c793d881fb39b43df87ef068e0d2c74386bf068a03f408f82d32772040430183a081fb24540398824814302cc19a834f07e60d1c1a583691d0e132c01480251cda1f0437b80fd0142209416895230b121eac1e542d18ace103a050d3e101fa247c73687bb0f060d2420184090141029648f80a19236246468c82351121009605993e1069e0fcc1a3834b06d23a1c2658029004a20642de885910c614d416880a4804b0d242018409004a14d4287402989ae137c2a185ce804b1afc014801f004a005c438885910d6219c23f84b30f7e1eec3f78783014234645e945cf869e0d1c1b4834b1d0e0fcc00f8345002e0d1c3f9850f90c639b43df87ef0d7e218c48a86030e9238a407e44cb87960d1c1a583691d0e0d3c1f98b45068e0d2c74386bf068a50d43df87ef0996174c21f81010a1e216443c909d10c5143e0e5834706963a1c35f93b7023a047c22a850f0bfe3832265c6230c4a180c287436988be0d3e059856909ca137c19a80b309ae13a422b866b12ea4f844d789b518ea14bc2658909069e007c1a28017069201ec9b684011316266c1cd91e31fba46e21a7c0b308ae25d463a84cb12124f844d7834506920da49b684011316266c1cd834f1ec60e348dc4369869220e41b480731ec5132e00f8345002e0d1c0e884bf2a7d0fce19a80b3068e0d2c26589b11d0e248c43a82d30ad254f44e6896b07e622bc2e7870b0fea14c431345cf90ea06e41a3834b1d0e248c08f80b3068a04f4080810311fe17e421f43f392464f844df84a115f6132c2748029086a23fc12d92a11282194c12086950e960a8a19ac441066a117a1b3c23510a10cd62208621066a21543c3884d0cda1e643c180b327c221c4014801f004a137c00b834710c60d9c433848707e6206404c8fd50b9e3f821f9c86306923d149e083f310f221ac2bd92588cdb02cc9f088710bf200a400f8025068a005c1a587bb0e1e19b443a843f02020d9c43384870d9a1a0432d83cb257e216a336c6bf0cd919ce3c787e328cd188633987070eb218841e586c11b7d19ce05986730bf204841a2834b0c420f2c966871e8ce70cd43c380170052046c444867311fe4fdc341467381660d141a4834b0d9a4f8447d843f0ba623c4339882327824db4a5e890318ea23d4200852f090e23dc1cd91e28ce71a2c47b95232a9622fc33989028f0f0cd4059843510aa4fdc09080b3086a110434188ff178e23c43c392fd10464f04200890328fe23da3c3c8f10e0a1c2438587990fb61fd46ef954b12061af4a7a468382420d141a586bf038a37549db85d3259910d61a2834b0bf2510219ac33504c2180405988630ad221e429793f71ba215f42bd88512a4621aa1b3c86327c2007c1a28017068e4db42b5807b18ea0d9c43783f910d50cd609082df0c020f2c36081c3066a) (ReplayFast.packedGroup 6 0x1adc4a681c725cd1716418852d130a25b4056889b037608dc4c8857b129a1b1497345bd85c253aa296c0c50b265372274c57b28a50d7e0a98d6a8293080c7e1407b80f6220c463835f11ce0c6c0a4801d03be005411d83d98b5a18821afc569029101ee273814907b2236c1af802300f602341dd88cf0ad2239c24288d902a65474218847687b301ec0a4856b119e122c2b488e6859b1d743e193ac80f719b44628149047601ec40f421b8b6a3c2203dc8cb018e078400e8015109e01ec0398f1d1e820bdc790414983c20b340a484e9118a0f64441852d043617142de88bc8b8b231c18581e10acf469c8448273226d14b60f085c484370b340a4857111be13ac01384d9002a14b446d86cd0436115c960810106c22f5a296c14907b2220c2b888cf11be231c0e5847f11b2054c9de9255103d086e463845d08ae238c42788cb11aa14bc10d43d98c6e052219dc6cd2581052616688df118e239c1ec888306360cec45e86830eba1d543ad87170e9a1f6c0a488d9060e231417e850f0a5a173c46d450f820209d42b34149918e05242448963109d0cee47388c707b2220c18d81bd059a237c0f0833b23a21d743ad87170fb60a6c080850f11b6173c462830711b212244ab45cf918e1b1495f84910912233c46c85510b3e234219dc8c703c2077c15f884f05ca0b2c19d88e287b30b340f083d90b8b0afc2e782d5118d0f6647388df07b222f4463866d118a0c3c765866d118a193c463830f0d8a1d743ab87c30fa619d433c85d511c6117446d848111b2054c9de93ad103d0f662e282cd918e188c47382cd06360c3c441866d11890b3646f862307b2239c2e988c70d8a0b34441866d118a193c33a88070ebe3b2c2c4c1e1057e045c149433b92962302166c62311ce174c46382cd11b2162433542cd918e237c31183d911ce174c3628307118a193c166833a8b13201c3af87ea859b0c1c462864f118e06f43628323091e124446d88cf0aa217d446888e3094a15ec2c488c10c060b343e4875523a11626463832303c2077c91188d50c021f243aa8885109d0f6627584d90bfa0f642c4466b891219da1ecc8c711ce22f426c84eb0bfa078401381df0cd6220c33688c50d061d643838747109e0b5c34588c12446252c30688d507b21b7c0808bb68d17231c42782d71782116446a4683918e4e04427466d83c224b2335c8c7270e239a311c623110618de46f88c703c24adc4628e850eb61f6ca6088ca8c57123495c4623847a188c0ef84e10ae2233c0c2843d1712036c93194648c47231c0f092b7118a0c2c2fc88bc8c4301e4a32460b83c2136427091390b5a14fa304cf1f05ee3c8a2e7c295117917160f085bd822e0a6a2c4c45d11b5159e0f08ea121190c1e0ae83068a5b0c6c24781bf111a51542a588c511b20514183450f891e06fc08088c723a21d7438b888d28aa231423388d889d3078495b43df86ca1e0c3cc83df0d1e37e2272c015003a01ea26fc7b9258a0a6a264d367099249f226bc62b0c6e1ac2265cc891626122463f44b38c12149220dc319164d103e10490528807005c32f8663221d0f2e413807512650da6423807513010d9e18a8baa86973efc8ce816f204d0c1e0f083068693123c33c40d382da034a012c4fd0ae5007e00f8f37071e463a00fc38d07163d0a00bc01f004a0da4012845d002e0f2c00f836710ea070caa2942d0eb21c1ca4143478b8a50b21a2c1c326021c7a11cc6c3277104fe1c7915c803f132c1e5401786920d14201813f004a0f2c2078017099612ca00bc34719c208e400b801f0996248a00fc34b03d2007a1a5c4cb11b9007e26588dd06ce00941a3834b13464ba439d87070e8e0a944d8860b08aa21d408e81c30281005e00f8017081601fc272440f86ce00941a38915105e338411c8973119a02d42c181e9045a1cec0d987470eaa0a943ee897508b625e21a4c97d068a210c09f892708060d9c0128879023e0f2c20d81c3139a050422d83490e0a26d44d387991bf50d160638403003e04fc00b807d068a245449385b109c90d1620183450796031c012840f06d10d1600b801f018e01f4201813f09be07ec012834709ae191c1a284e91eb63c141018ef0868b009432383451e9e3c0c1018eee89d3100c272801f027e137c0fd802507163c3c0f485b111c2548c6ec44d78806005c00f80c700fa139426f836709ae0d141a38f291e560e2c3a18f3289cb0d9c0128345068e21bc3238f2c89970d9c76744038806139411d84ca89cb100c42f80250c8e007c09f84df03f60d141a384e5047213a403b885103d22162274d0eb10da0e3c87144e580ee21e2201c52d09d2218a09fc0250806005c17483cb068e0d2c7438367003e01fc31f864709ca070c09f89b5120625f409080770282143ca55413f8796005c00f807f06ce009409f88f911e2048403b922508ba23fa09fc23b0796070c1b38345068e159c3ac87070a5a050409f812112ea1a141448eae8acf0f2c0e1836724a20cc42b380770a1d159e1b480248a1f0d141a38685050a3aba272c403004a005c00f807f0c8e18fc17483cb06ce0d141a3887910c62154342823b046e206442881c700ea1eac75786f7050a1d6c19844038806132e43c8367003e135c1a284df002e0d1c4be807f0a8201dc1d08f2888070f2c11d802508060cd49619523254e)) (q (ReplayFast.packedGroup 6 0x19d40f88225028a514c2a889c083e30f040ef904b21ae09cc1e8854d21a905163c586bb00f607840ef81e9044a088ca298925134a488c2528d2307c226cc22393ca8167058466281df27821394a3284d909c211742a140af8fd61d5c3e986bb262101e60028161198a008c2738969128e01e405992b913a602bc20283ff081613941dd83691e7502be4b492b913a601ec4ed80af263e26ac3ae878b271502ce03c919c815f051c4b484d909ce276c98f875d0eea15cc2a89459138d01e60a38969037a051449580792652274a03cc969037a02bc4d5807907fe0fe45a34079865a25a40f0801d09b2077c27080150166067c0e882bd056a01e4350863128c902be0de807b016a160c19481e103be4e2c057878d023a1d7c20982b4833b1014a6c40b383c2077c91189b900f6088427084c10d321b44369812d13be276c15f8601016505164b481bd00f6077c0f482c921ae0cc43ac87550e8e06cc15292e9137226ac0ce89c7075a265c2468144833b120c0a2c45713a5001603d81e1060e0c14181858b0c961a5c0a2819d02a2087c4b4892b138e22e416481bd03d2001414881f108d50a463d387ad0e8e1d7c1529251067226e44e986c108b6277a0f8c07b0442120c24389d3132e130499584050479001617a821f0b1624ac0f0830302a222e41cc807b03d2077c00290bd20963e7c0f88b8b0b01001610f858b125607841818151117201ec0f481df000a3e640b990c2800b087c4b481e10606054445c8317121a0bd42c5892b073201ec0f482c903be07c42a7808f0e6a1bbc002846d0b023e6c7ce8fa91a4e0a447bd458189b2139c01c873d0ae6265c11d8099108d11b60ef8f85209241640b682911fdd001617a81f10e5e1c8c3998745043e25a40f0830302a222e418b890d0b1624ac03d81e903be174c14d80051f0a05cc39d400583c2077c3f2800500723e6a10fc01703c20c0c0a886090b161c2c10f8893059201ec18388a903d206740a283050d2e192c17a84eb09b2139c270846d0732539c1e784c1115a12043ee87a5265911b64498319110e07840ef846d1f0a3e6c7cc8fa30e863e742a7808f0e661cbc69387450e463dec1488fa9000a1f92236c893063201ec45481e103be1d2c3c180390c6e42fc8638087251e13142c08d2f0e4a11b4407873f0f5918de0ef81f1218622a4275802703be18dc231842b21811e0e0ef904703e2413a3a5c8a909d6009c0ef87350e5e1bbc391874b20aa413c31b84630856414a3a5c4d909ce077c01c874f0e7a15cc44d85ad090a43da3a4c03b27ad087e10f86088e87077c7cc81f11f451cf603d822103be0f042b5823d018e500404f8089217d087e00b831b060e2564244831d00f6078418181510b161c2c0f482f509d6136427381df09c2430c82a8fa5200e021c01c873b0e461ca439786ef043e4a3c93790f10b021ea4a73873d0782203c04f473b83be41547d280391cc21f94874843d21f11c2e488831b1115182603d870b03d21822385c1e106060544182864b0b160c1c488891d0e16222a304c1df0b16182413082c305d64322385c1bd09124dfa304c30703c20c0c0a881df0c12224c45486bb05920ccc3ac8747054a228c86e86378902115c456460983be43740ef904b03c20c0c0ce83050d2e0c1c00a848f092212244de854d0982003486a458b83c2077c18283030d424ad2296c1df217a080482e40bb83c2182203dc0bb0e1601ec4ae4413857e0cc203dc413017601ec296870b134208d441e81c7046e53544e544138e16162c05d807b0a5a18dc49f895d061e274c11a857108251c2e03d82350e151c3e488922312a91c2e387870b0d8e50d43e3875f03c2077c92887dd057e0b844a588568e1701ec296882912a21c2c4b087158d8653a43e087db0b3d1c3e03d852d0e1e162c05d807b0a5a072c36384bb0f8e1d7c20a85970e2a4942387c82912a2259435f92650f821f6c97a870e8b4314c42d0471583c2077c15f82e105c60b2438a894b10f51c5611b8924882708dc209470f846e2582385c23700f5162e03d82370b151c2635d93c506de24fc18389bc8b1701ec11a801d03be00542c580791e111b7e36f81df219a077ca5d46df83be149c8668207041a41422c5c58b0c8e33ba345c0ad26311a0e834907904ce3fe22e2c8ad061a24fa0d0d44b260e3b2a05dc07b0b8a068405d94dd0d364caa311c1c30b9f0b84a444347838e1b141a3421d838e50b20d0c45d00f617140d084d909c2150400a801d00fa14b40ef8ee5057e0bcc130821d12e220b44bd89490c46218210ec07b0b8a068426c84e10b9e150400a801d00fa1a0c10e85350a66275a341c07500ee205a10ec3c11df615347a783cd086e08747bb45cf80f6173c2e2463783c20c0c18281a90d4653722e7c1a109b213842e7858b89ca077c17f41a183be162c36984050466068426045c580f6171411b82350a5a078426c84e703be15cc95b86370d061a2c36f881b1162224c0e3857b28fa0afc17182c9116a252c44546df8132210441488270af61a56186936e8d1720d404c889e8d07136427084e50b9e19de0ef866da8ea51dc759466b9f3a3e1c1008eb68c6f14b42088bc68c4702b436294ea8c43117417945fd89b213842e7c45d0a7d171603d823500f608dc2e288310a5a26144b680ad132210442bd8bc7132e) (ReplayFast.packedGroup 6 0x21da121c0af12c102c60588223000a07c62b8856903e102c60f081df05f64314121807900f6085c1118313015602c40ef904b000a07542b88569054a3e7c01c862b10261b72189d31724d208b217dc1e900f508960e581bf1125088e456800500f615a44e5857d26de25720c4c07b031225744568223107a08ec6b489ca844706244ae88ad043e26340f08005256e24fc03c807b03be02647cf82250ad21a544e54189800a088c2b881e1000a4adc0c48937028e226a0c4c1e1000a4adc17d86c7032606249aa80990ad20a9217dc92f028e224a0c4c18900f201ec0f081df05f6051c17c88931036419c862823b044a22c40ff820329110bee0f08005256e223c315892e844701ec18980ab044620a411d821f03e1088e03d83130156088c40d823b0549088e18993170eaa1b1c24f821f0c56077c03c807b0446078486282272446001495b83290442009c2708015126e262417d87c90bfe1804096899305d2046c43288f302064012152c1cb054a01ea189c00500f60884189856904790c4e24f81e103be488c002807b065208ec2b881f103964c5c3ac875d0fde066c08e82b5057a0afc34c86a10c1a4ae434085d3062612341524313931214dc4c941f180f6224c4b0894d037e05aa03cc07b00f2224c4ae81bf015e087c4b0816b129901e6002856900f207c418688b100f615f445686c703964dd20f8d05d03c243ec0ef90bd09b213840f881ff040643fc885853f24c23eac30c910d00720a4613993e4843f15c400241f18476007400a852d00fa3c4a0b5c57d256101e60f08005256e24fc0f08005256e223c03c80cf80f60884059c23d015f15a4002407983c2001495b892f00f608ec4a180790ae224da03cc57d037e123425c8ee700aa1eec10380ce800b087c0598079000a0a440b08cc503e208ec03d80af125e25842be86b702d612243eb92de82d7031c1e0839912b20c4c4ae848f037e2bdc38c8b971bc600dc0b5877e862701ec110819d26560f641ea40af80f608841e0839906260d240ce8341128602bc244932b07aa27041ecc697079710b423a43418fd61d5c3e987550e9a06f435d807b03aa15f4a23852b0a6614a449980af09120d0432782fd250a19d42dd854f2682378a1a4c7eb0eae1f4c3aa874d037a1aec1a0807b03aa24fc4e587090c9e0bf4942857d288e122433a85bb0a9e378c295852926810c4e3f5875b0fb61d5c3e986bb07820d24247864f128613a43be910883e300141488161198a087c03d8969037a07c2148c21f000a01ec1488969128e22e411d831313b6274c2be81cb287a24341859486852300141e58cc505220c6418783d88797087c26c84e11b1600740ef801500fe51921b4d3a112ba071442e421f816601ec1108ccc81672d1c05981df047616b427282fe829305247c440b38b622d1a046c0db28c901e6002807b044201e4059808d11260c4c1f0823c811b087c662831300f6088401184e7047a15ac1b4808d07750da627285770b6a10141e5830f06d110160ef8ef31e0e080c7b143e18b6215da189c1cf00f6088400e84d909ce08ec2b99203033a061494e80de843f087c0e8807b0442007426c84e7002a08ec18985732406067403f80de86270c1c11d807b03be22c42be88970a66422c86f81ff03410c1e11d85fc8167001405983070626274c187893e86270c1c662807b04420c4c1f0823d277a054c202830f061650f44864405928e120449e43e18d8e01ec11d856b07c2122c42380ab0b7a21fa1f0c997061e24da189c307062616b42d88055057e1b7a189c30700f6088411e8cc5028a0c4c4a3831907b350f44754313861e271c36381cb0ca64d2c3d187bb096d0c1e6628969052324bc189943d11d905160a993bc816701e4002814512d2224c497895d052201ec1108481091625644a681530ad602ca148c9690d72193c03d822103be4f144028775269625640a990dd21124ef4101823d0b5a46920a2c14513a6072c03d821f03e308ec4ed857d288e14cc4c0414580f21aec0f887570fa6051403d8291115a072c245889b0ad60a96458857d288e14cc44b42918d7607c43ab87d3028a078426c84e703be458c0c2821f04764ef42b98291056a0af4306811705e50a460a9807b03be0a440f490d7079e4362148c9210902247210fc07b044200740ef801507b208f20f8c337262e21ca0a2c6bb000a19e432792b9127d02ce9de823c80f300140b08cc500f202cc0a28147125e4aac49f4145800a05846628079016605143ae880503e105160028161198a01e405981450e9a1d543fd81f18fd624bc4ae864f0d720d220a2c7c3000a0584662807901660514929895c828b1c5c0f087eb0eae1f4c0a2893f091e152c080867b0ba60a6c4758eab0a1e419a0a2c7eb0eae1f4c17e92850c9e1aec33a80af091e12444c68161004e00542e9814511fa09cc287811b1fe905162e981bd00f6078414a856b03e2272c0f48225288e248429882e9139d02ce03c800502c233140598b47043e12240a2893d125e250c2a881bd29aa24e210fc07b044213640ef84e121ba422410191a5047a025c29f414580f607840ef8489028a25844ac86b70aa2254405a859f0fbe1f543c581b3043e33dc387421f80f602d49848948828b12240a3864f00f61aec0de87eb0eba1d543ab875b0e9a1f4c3ed82fd250a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12a425687ff0d02139c253939d087610bc2068d791c7e39f42c48e8e8297052c27381a5035a12a42f18c9b0302040423281c50242066c09e87070f7e03b42ff419b8952139c0a584650c1214dc16b85fe8297139c25381a5035a052c609819b030617ca0cdc1ad252d052e27384a70c122ef40cd814b1469066e25384a9193a194c2568c910956325c0d886ab047608d46508b71187615ec05a830b0d8a0b545ed8ecb17ea1d540d9874d045a4acc927414b89ce129c2568c91015a12a464e814b064a18245de84ab192e127461d830b038e0b54198875d033604845544609834a06b47b2938d0be5181ea0d8afe8bff30e42408c408bfb04849dc446588ca2a9a2f9c4e7094e12a42f18ca3193a122459045e38b8a2c9c2408b1e8b8b120c2478c9e8a6f139c25384a90a6e2f0a2cfcea5051236ca2c5c4cf1b0a356c1398d62899f133c70782711b8516260b88ddc89cf139c400858889cf139c25384ad078e10346a2458989ce129c256840d1cf9139e2c484ad0952139c1db85b11cf916261e385b11a89139e26d84e309ce0f2a2c2c48b00a907c63e581f08b032bbc57e437786ee29041878a428aff00fc1e183528a9f153c47780a28aef0a0409b8e56875313ec1d4455f88ce097a29bcbbb177a12145e5452d95c212245e545298afa11e228dc57d2911019e0a98dc680c7019c031450f8132497a0aec15d0cca4de2276c1e72546146408244eba11a09d483344e9818600aa272cf5124364462270c4e10a32145c035802a89b331145b08be51012313225cc6a90d36192223cc48b25e511b628c854088d7146ca704017802e178a223c0171841107600b94328827005c2f9440b802e54420abc01702ad101600b934c8227005c089410b802e042a1f0c0170c0d0f6600b93628797005c2af4369802e15fa1a4c01727650d0600b934e8627005c37a4307802e161217dc01710150be600b8642856b005c91942a5802e195a078c01701e104a600b81288257005c095402b802e00aa122c01709d9090e29793be8483021c39242278a6238c2112d01d04063fca111c3cb07a9087e0e194ac843311e46b5421780760d4a0f8c2ef1b72081c6c941eb9f3a080c7dc41d58356253a0d0c57d28950636137824482d7071493d410d815a4cda03cc0791dfd02be36080ae81db1b1ca1a40e989f634d2067c3d12a4102ee1ff908e81671b1ca6340b1806e5282057c2e501d1026e18e91ce80f7076c39b407984164342013c30b2875008e0a6810c800b00142b4800500f202bc0b5933d018e008c058816100f613ac0f0802703be033c85e904b1f3e435c10c82170072026c374876d0166488c21590db1a424372059c0af0162077c067821f017601ec4888925122e1b1486c8739031a02ca067c0af02d6087c05d80b109b200540768f89019e245c1b0947a819f02c407680af03be033c677946501b6421a076c07b03d601e4057800502d64cf405d80c7004602c40b084eb03c2009c0ea81df03fe080c0d09223019e10ac677860b2346442c7e1834301da085c01c940a834301ec48889250afa0682067c07903c2077c3069163057902ee011807b0176085c05780c7016201e40b0800503c2077c27081e9218a412c7cf82410e4a13d427c90df24c6438205dc0b100f6077c0f490bc8047078400292b70046209c058807b0ad2250c2be94db125d008e002857100f6078400292b70476250c497893700f2008c27380bb127e2f1c20083bb12724cf420e893c817701ec0f08005256e08ec4a1892f0afa02c40e594868163033c0f08005256e08ec058822503e202cc4a1896106162404a1e8078816701e406d800502d64cf42b8807b09b2077c00a857d017602cc11183071e1a19dc4a48361078e0f2429991b8817701ec2be947d05c20b5405d8852844b02c406780050ae208ec0f092b700f624dc4a68991061615f4a3e80bb11e507c603c8005178e033c0b5933d016208ec0f092b709b207c411294130312532c2ba8f450dbe0afc111894312c20c2c4804223a8fa25741118958844b01ec4d289a1133a15f4111c47f25e507c60f08005256e01ec2c180b503e2088c4ae841d1379088e03c807b03c2077c36192f325da11fc8b18959123a51f415f82b483e301ec4a189cb0f0a27020c4c0bd0f9d05ae00280790ae2139c90493bc816301e4067823b03c2001495b816b125e25840c48369178e0c1c06d80b11291062642e816b80f6070c0c4857d02d50626067823b10ed05ae0e1818d019e00142b88027003a008c00a94530fbe1e2c1b4886700f200140ef8bc7060e036c20086771e1a0f1c99c88688177162403c40b390ba0afc0f081df059e0b9c488894b12c902362d682fe80f301ec11080b300f20c1c0ef808d29625192046c0cf03c2001495b808d111e08ec45894b11096225c058c53300ee02ea046c0cf00f20c1c0e880050d9a077c260808d03a2077c26080db0cee05cc78640af80f6088411e407980f200140f8895c80f302bc03c81e1000a4adc2e282250d8e15c40b580b1116105ae03d830d128605ac49b40b180f615f49ba40798312088c03c888b122200143158571122d01e611181e1000a4adc03c888f125e078400292b70c56087c49b40798446089424f8079000a01ec19481e103be0bec86282f9016215f41138243262e1d740cd811f0ad2) (ReplayFast.packedGroup 6 0x3c2077c00901dd07ee00486b0836b00240da41dd9ec23d241e48ebe82d300242e38168836300240318384835b2cec2f141a5807200dc7f9419b85ca3b3a0b2c05d2685052e0b68724820b137426a854081cf16e41d4406f81c618aa02bca1d13fa28c2028c03b06ad002603784a700ae1aac004869d00a21924665405180ae039c02882070209041e5d18ba509022eaa073c4a70956117c02b80090d3a1aac32481051b2e14dc02bc14b034a06b42548057087205941e883d302fe041c073819b1cfa3514231863081cf015c0a583d301ce33fa083c0570872041c0a5419b80ae052c1e98009026e388a0b2c057085a052c1e98e8e81cf015c216816501ce36ca0b2c14b00ae0d743b280e70012015c2168e2503fe376a073c0e702ca052c02b83d3087235e402b814b07a60f4421b819b02de143474e419b9ab235042dc84f9051219cc22541658b02015a083c3d31af103d63b6878f0961039e0a58057035a10e40d2817f086e0d7400481b10d5652d43b282bb01ce0a7402b8439086e129c254810704b6162a073c14b00ae0d6c26e85ad0a81015e02b843b01ea39a46c180570336010c0ee800901ea10c472c8e19087639a46d1827f0b72129c255845f0c3213e42ee87e30e82039c0b281610fce1ed40a583c1095212b424c84631ca23a24a7241dd894e015c255845f0c3210ec07a8e69086239642dc82611b4613e42ee87e90e5638d4a828d3881cf38640d886ab0572381495280e71b6d066e07a8cf3001238641058da2820f14b4247848115bd03d60ee819b020e015c21d81fb02960f0425384ab08be18646e184e719be13dc1c680350ffa49cc3b382db0fa203d433485d883bb052c25484ad01023a240ee419b82960f040838057087607fc105819b048f09fc2a641dd81b635aa0cdcd1319a63792083c0570876002471781071b2e0a14709410780ae10ec0048e2f09ee10c471285b9094e12ac22f86190bba1f9c3b4950d1a59015e004836d087e4e542048057020e133c0cd8e2f1bfe1fe4696419b820e00fc0d880090d564e5415c92a502960f040cd8e0f1bca0a840ee835909f6370a0eec0e3095612a43b18741048e16dca5a842a83374e540a583c1095612a427b92370ece1f440cd80e1085613742db84d506d5066e0a583c1033648dc3b58703007e04240b88e00833748dc3b1874101c61062083c1b100121aac9ca82b9254a052c1e08d651b0a358c6b084f704d20a8408392351ab5041e2dd84ab09521d8c3b387410fa2142c2ee80e10c32330c2154057881200241b6843f272a07ec0a583c106ea041c6b28d851ac613dc2dd826906b21d9c3e880570bbd041e9ca8009020e33a47178dff071a13dc3254107a72a041c14082671c1d041e9ca814b0782129c25584a9020e0384071842b19ca383c2db838d026e13dc91b925d0ece05843e88d5d0249041e0a583c10336041c3a084191a26013c0ee410782960f0437e8763020e48dc09b8d128337052c1e08ce51c1e04dc0cd41dd8e820cfc0a583c1095212b40ee86d7010a539421284198b7610646d344259a263a2c1c68137088615fa20cc4f7246e066c3b382d31b9910260d880090d560db421f9395057207ec19f84a9095a38646b68e691c0a0a040ee80e308121064679804f026e041c37e86d7010a539472880891a7110660048e19254a374c0ff8da2881335b401e8da286eb0dd401f803519b10dd66b6803119e507ee0fd836d8c7634320fdc4251c9a002470d814b078239ec27b81fb087e35c49ca92370502381c3b1876701c616ec3a087d10336369c16985dc83f713dc212814b078210c473781fb06da0d643b387d128ce19c471b436d884a00ec69e41fb8012386c13d8e3681eb129c2548a991536120455040c985b60b5454240098012052c25384ab034a06b425484ad09da17cc02880c907ba01740408cd31d12117c03f94b506da10fc6b593710856106420484dd0b3e07ec174837502de2b8c2998ad8819300240f385f300a2032427680f5087216241c781a5035a05fc284458982960f4c67f45098d4a1a7428440f58012079c2f98051019213b431b864309e603d468985890202192c21f939519c9162600484ed0be601440f380c90c6e190c07a8d1302960f0427983510ece1f441b6843119be3404a878cec81eb052c1e085f300a213cc1a887670fa2002427684a70956193c1b6845f0c32083c6e180f50b121762327c051020210fc9ca864f041e3642284c6810a11193e028800903ce03240a583c109e60d443b18035009e0cfc25484ad03ba038c36b80850c96193ca728e8a8c9f023c6fe464b82960f041a887670fa21dac38182750b761f142ef81610cd21422321c5f319e6368c10780508c6f0e3c1c58cf289db079c35786a50d3a13b459881048013129c25580090c7e117a318c16f149118ae01f8109250e0d4a284c4a70952132c284848309022c62305c03927c5167e25484ab0b16340c2cf8d7a8c1316b40a145ff89f209cca3444e78b7216ec2738db2801300242f9c4a70956191c22f40098012332207ac5b70b7203d46d945898ce23672004c0090a6e16060a583d31b6114de1018050801301441018dc31b46347c00481010ff210fc273d3951b2112762c08b18866313cc01f8358833748dc01f8442830313dc96492348297052c352869d0ad2)) (q (ReplayFast.packedGroup 6 0x1f8e2188e868d3b054c34e47dd837a0ce23ebc2d505c6012a3e5c5f905e51f161708ece8d3b06ac0ea81510d39050609081408e0b02a49de414182820f7c38247ad9dda331c79b47a98f52082c102904a8f533bb40ff8f008f4f1e9c3d4908b04163d0a3d4c20d04223bb23d3d15920e2083c793479d9daa40141008ff486671b041994799887210dca3740cb8d76032a3c6c2ef0f1a08140ff8cda8f1b0bbc67382011b250a8617782a08ab731ac7a893b107010e160fd838508de156a399c20f040243ca265c733150a0b8c54f4483a196082479443cd89960f3458c84831905097e0e880de842f42247a0820f234902560d380950251027601d809d042d05660d381590b9a0af20adc30101f6097a0acc15b02b2199a3c4c32d025200ac0da80fb0579039e7de8fc51f82039c7c4478782ae13b23c2c29b259e097a3c1c2cf17d51486798917f041e41f210fcc3318962fac629880916cd02e62908a84816f07340d194430152037c05c80b6823f047c10f45c185f217020f4c1e925d11dde01f8f788e8f37dc3a382d505ba2a423a3c74700951dc602295028e974cac22f46138c2614923a3c2e705c6297a3a2cd9f1f1d1d0ea5c917683d707ac7c3473f8a0a4fba39ec32b03691cee15d932705791ce609482f08e6f4da4779414982923e7a2bbc0310aed1cd617382e116111cce17382e11861156e2ad86668e334abc546470f97664ae45cd470b8bea4ff2229c00908a606d2384c1f703ea13449fc470198da31cc586848f18da4ae461246f586ee2942035c06b08091bb62e682948dbf2fd464b8b711012324236ecad9091a2eca2e4cc251d9e31b21cbc5c9072e09fc82046d78c220af2358c36b24c11abe35e862686831afc35a8cbe816f02dc1a040218042123c2408b388d57044401546a5891e2c0a290ca6f1516294c4048a8883fb1484324860d03f903fe07f843e8d3b110c333437586ea4c6a34ac1ad298919ee0d68ad116e212445be467780ca07d233ac61103f519963328ebd07223f5a339c60d05d20fca332cfc71f9e0e3c75d46618aaa197c122460f8c1e184c12246158c2a40dc770838d2071185630a839107163b6230aced7071e40c2308c6150c22091232bc55b03f5194e96c8e6a81f303e421f464f8c6619140fd45919f8616447de464b9e4e45441c691528c7b18f47df400b801633ac1c88e468c8746248cf838b23250e6e78a864307363c5a321c38b071a3c7a31bcf3d0c6e467a31ed19d232e409c296919a8b670f84324401f803e16cc8c24637871e464a318d4851f7118ae29282a48be7024c9ee45e58c1a19222f1c1e705de0d5c15984430489177e22c81668bbb1a8434b86488b930e5c7fc45c7a0ae0bca2e0c133036916ce8ca83911e71167e8ad8289202516461c88eb88b1714141e993ee82ff05fc8d04589a3263cf41c691888b030f8413445158cfe0dd2229c4530705142684583911dd9135e140908c88eb3e3c830803728010a662058298877f0efc394443d881611d21dfc0370e021bbc970439784fa0a0485642c5a4520e9a138c0e502da069601b86ed000105fe1449026803b007403dc5ad0a890076040823b04e24e6404080d9003a0be4195832d0a02006c2a084dd04be01ec0a18439052d01ee04080d92732007417c832b065a006c280854109ba097c197827108b21864977869f297a32541758439085a05fc2b89131034a01ea138d39908b24bbc04080d9003a0be434f94bd06560cb4197801b087a18f42fa85e50bde05fc12d823b034a38ea00ec437003906962f68c1f11922b5436191fd04e1007621c801c82f32d84622949717c901f65b18c47189e05e4617407ba10e466c7df89532341019e2dc807a80b711cc14c401d8356140402d801d0d42145421284d680b716a49cf401d8356007434b85b3084a151200ec08127324bbc02e805b003600746eb8501008a0d3403694bd085a115422f86190c8e48ac03381ab03f616b42a0807d25060c04293829d034a2f7c1cb82c4834b06947da42998ab60efa03ec01b0032196c9f54067835607eca5e852700ce1974205924d0cb214e412f8299226208d4284834b00fa4f1a2bfc437053914f6a5983388a6f2b5460f88c9091e2eaa148c17315a9069683c917b225a069414844038656100c0fd452d81ca05bc01b80f50dfa0422286d2470b46340a1d8c15707620252138cba517422e6c5cf8b49037e05e2132c27104fa09948074271a03209c4896450b9f0e41f40b78ff28a132b5c5698ae315ba2b2467a8ae0879b123c2408b1087270554015407da0de23245c08b9f07262e8202cc5012a2632540228059079a0ff41fb80c300f90e4e1b2935b0ee20e4a276c093077913ae3c49252872b071403b839489cf551c2758ff480b3542c02c447d8766198423e83f689af14042a144cf89fa532a258c4fb246901960328061036912b606c81b4895709d46d3444b8086112a254c0ad0af64b9a253c2fb0049018e0da840508950026004806288d7002423544998012135a225c009243d110e004920e884b0024910441980121642204c0090eed0ea6004853c870b00242e34375801217021b6c00929c502e600480b886d7002465d435b801250221abc0090b910cfe004937681f3002407c431380120c4a17cc00925350a8600492a284d3002417c40f18012) (ReplayFast.packedGroup 6 0x20540598ecf289e01f205cd3df0102036474494b1296a00ac17c823b057e01b413082e90536056c32782230aea047c05c81290c7902e605c84d882533b3ca3e940d0c09047e1e6889917de30b454d94c3023d026e22e808101aa036414c82e90c8a116443586470c1a186411d94b51d1252c415f809b0086112c1898cd3025205840a88153057a1e8436d86a30b6e13543dc8573078205243218ab3171e0a140c0860a82930204063842923ea46a4a5185d90bae0d443b586f100020522214cbb917624f24387409b90d6183430c8e89013615c421483bd08de1ee2214c5710cd218641c2864315662e3c43884f927b622021c2c81d0b91026e04094b5030a08ec0638e8900da0e142b984d50136119c12e87fd09ce10a43218815172a14dc39e4429a78e1b74387409b8136366440e4385a7be020411d80c7296a01b41e0809b08ce10fc1ea9247070a39e42ba946b111e52ba04dc09b0c862acc5c7828509f2213c2a6888127c61ca42db85b90dde10ac7e594012229026e1e6809a8533191c22c845d0102036406a94b50b821914319844305d6098411a93d10c3208ec74494b1057e0a64214829b022e4f7c2af856d0dbe0fc4a8583bd0aea545c444888f0c851ff63fe85c88dbf020411d8e8900da4f7440e883f0dbe3b3405c455f847621342b944298476056c327885509aa4f4c2af8d9907e10a6604080d901aa52d42e082eb04c208d49e8861904763a24a5883c10ae215bca1e93df08520f5414c85750d460c144478643110d10a6a1e815b0c9e226c84d842904a6057a44dc3690abe35aa3f3c6430fcd226602a80b8912f421c5e4918890f717b42988af890e30a14a1c417f82fe421a40ec81d10f621c2305cfc9237e182c84948938e7206d2448c40503051f9e3f39086911f17b4a278c1e911b05cc392488b8afa15ec5674769890e31541868c1a8bb346a4a5180e90ed2176220dc41b173a2b6c18d8bc29113527c5e490ad20d2522c7c748878fce419c8418f89291642323f3ccc729451da63f3876906a2528a273d06f09cd106e20d8c41063a2bfa20dc3170835220e4418fcd02e23dfa442caf91611220e0b9816d206901be7c490671fea420c03790889103213c0f245e9849e17a243fcbc91f1e0f2485446758cfe19f433a487daa321b54221487b87923f62434c4d125a1203e12e909b081103de07b880e8caf19f415082b4876f196c1b542d1a2be0b4443483c31f6501be0b7806e84b3195c12c40cb81960eda43ccbb31d9e2e6a39ec53325e1096653182e1173903ee07d80f70e7a096243bc04b0a6a14c45da4875906239b2420d45d10810b0e16d82d5058629ba32bc2db05aa2a1a2acc5ef2a31032e2ac86568137032c02a8b9b18662a1404d8afc90e7477c1e28fe490e33f241e391b290db0734967426f84de0a148344859a37a21648ee401d8ee20072411c0c910462e6a0c4c6e327e6163c0c4486b865a1834221463989a23692209c639082521a68af8fb0909f0104427486789a60092431c5350a663182346c68d26fd16ce36485b290c30f8c9928daa90bf1b243404675865a19d242ed19d1fc205b481e485b85c20b2453d4859878a3f8a42bcfe302da40fa42acf45286d214e68a8d0689a7136c269854087b33a243b283d88ffb1ff43214851949a505454747778a9a00ec3bb484f807200f47bf484d9e8a1494134484b985e3b3c64244b38a662cf214cc64f0966542c14c4849a9863b3c57e484786362ff2422c5330a6a2d02421c36907e92106638853118dd20fe5918c3d19424b54653483d964614c4592483b891e2b1241ccca9187e0c6c59244e389c6397a41bcc170a62305241ac52305790c1e1538357060d18b63168835212a0f1c7c5483587860f147c9462d9f1a42441e490a0882718b422184128b9b092c18245c5850a331a010c4af0041100e367840282970a0c0a54555822e18821e5c1c30795129e2aa84a68b1b12342e242438d7a090a23ec6c525ed094e32f825286831af41a040598b1a11f200ec0590039056e2e6815a8543079c1504833806a29aa418c6bd27490f2e2be8e7281d7070c07540d3807a034a183c565000a0f2c1838524905f2dd4566831516b120b61738a2490570a0c142901e902f119c6814397872e4f0a405d24510151e2673c8788902b205440b831906362b82414c28504de41b2413c825151a0b6c5d2482585aa0b84533482385c22982410cc41091e2bfa40fc2b926e604a240ed1db1fc20f148dd43b9876e0ee426d801903f1206e17182e114ad206617182e1156d1c6638c82e105ce317240bcba5063a2c1240acb3f18be0c5c5ea43d9a6e60f62409d1c723ae0e347ba48118f0e06d2407c0fb03691fd617083770fe91ff63fe8c1e84a7094c182480b950e0b2453946498d9e19223fed4170ff91e0e3c18a928feb0b843fa8a828c37202c30d8ba50622300230dc61b062e2e4a405cb050c362bd2065cc89153630b458980cb176520261e381dc8dbf1b7c636460595d62cb440486051665202656880b51659201ea12804a81ff03fc14d436786ce2e32013c02717cd20161868c0e81f303e40154801838a2a1a3fecbff15fe0c5462047fb95b22e6c18d8bb88feb0c3437a421f8916123458540b9843e02e435c935325962f8a3f9c23f05f9183e30781fa8fe301940fc47ed88be))) (q (q (ReplayFast.packedGroup 6 0x15dc1428684914b09bc89a48a397923ef2450c0c7046a3d44a008fa08347510c0d180a9039a044c0da489f9ebe0804877489d95222b1c18d8a4e91370be47a74899834608f2449d13d236a34bc8c3488f961a0c346044889800a15b4152868084e7420c89982732321221e5d28b87169e299c1e58bd08c5700142b6862a844720e44178223110b0e444164883836a0c0407b462b8d021a8c3154177860a0c0c34b817691033ef47e8950f1f9521c607484f909ea4722414c01f0cca21c42f6827102e64752407cc3316da32345f883cb15411dc63b88c5f289e318a3b8cecf0ee1159e40782bc84d7159c316826b1f5a20a4404426b84d60a14792820f229d21ee3168a791cc2079427a80fc90e3007c33286850aee0e6c53c94d32a0921ae33286850aee0e6c04384f90e49216e93f823c90ab4024786484fa4e22136264823c907f1e241114511a33244e48c78511211520e67a0918d07224692417cf6f1e423d0478e85bf1ec120b68a09117238216fc8db4829841e0f2407e4805900a30ca02bc37700ee01c402b45c585f247dc8e285c521691cf639e823c90330f1c1e4918690231c3ca1647fd94ba29b41878a5e8ff72fe465b8ab907962de23f3c57d28f91e86298859c8f1347147f483c523c51e0e298925a8eef0a2c6684771a8fa32fa21ac3cf08691d2e510807115111d0e29888308d43458c15e8185252a1b6a2b3c6a10acd033604c80cc8e1f4c1c2ce405181d20142356c29b087e205c07f46a98112441a1a9c883198e1ddc1a9876b0de21c3c7fb8f7901463ff2137c26f228d1a8641490b704d64532276c6a10d521ab4307425b8aae13b207dc0fb04b51cf6264921124310f9e2ab83e710211ce68448ff502de3e22387c16d02e23e4a0bfc17f10e242b41438ff88e03093c38046f59d6608447ca46ed85c6293a331cc3b28e62c822e6c6630b99176640c8c4905ce176236fc20b042242d22bbceaf23b246c41c791c887431ffc40e41b1974a2eac56b8b9f09d62d22004c009036a06c405f802a873f03041c1417d8c3e13c42bb413f827e0e7c1d0406ba2c6060c901806a825f04bc0be4095835e523404a42b38dda0aca0bec0c302f90df61be943f13fd1b760c087fa827f459409f8f288d67291457e8b1303362c5a10dc21b1dc91aae0d780948c9f02440da460b886210bc14e81868c0b4594794820f20e517ee11b8f508bef179c2fb82448bc3252c16145db8bb60b8441645db93d20b8c4fb45d990322a222ebc27105ce0dda159c29515ce0a72149c11705660a4a1bbc3770dea2a4c1868a828b83416c85d82011e2109c657c82708b6f0264332459f90b61e0a28fd1190a3d165675b8fb9041e3e1a2afd07f198e459229bc36b04890aee30882ba8a3f1d4c1c08c6b0a3e0aea264c593018a08ca225c44b0b2a08441028fa6898f04b43ca44718416081482a446f953a14c454f444b9f723adc1048f9c8853178426385da875f0ebc08c86aa87db45e4796820f20f10ec6142915485870b0c1d88a5f0592296a1d8c2e1059e2e021c9d00304023b4a16ecdf7153e0b74530435f8afa513a1a8c59f20e103de07b825c863b1d0c8b042f98bda21ec29882708533055c1d8889284e32214602831518c90696a118393060506060c08c33063a2bf204dc08101b6026c19682f10c8e0bbc6d682031d29026e977809a8313112c1af831281373a24a58809b05e20bcc0c4828d0bd617ec0d2804527de1ce43b293b1088d093e6398c2506362c320d2c08101360bcc0c4824f287a17e42fd85eb051a301c2e9826105e208ec11a8e8929620afc1389223034a546431c93f1243a4fcc40e854510821f9c60a8c17105e1af42be93a90b350696911823b0a8a031c1e0932b088e1acc34c86970d3610bc9c28525034a0d8c14c94a30a9a421a14cc5ed0a66088c17c86f5110a13245798b35061e2c02138d43d0bf217ec2f5828d04c208ec2a2823501aa031c7a89345108618e41e08d6b085e05740d28643171e17b42a68533206e470c1388fce834b0a640378bc92042463489f8fbd02de069214cc545093a0a6411182f982e605c47c14299853217b2157cc310a6230ba127c09b05e6062414682f1049e488c22f429990f614c4618424f81360bcc0c485f9010208ec36a82f1046a0abc7a8887d0e361d2a0c4c09b05e60bc404080d901aa3a24a58818900860a2c669878924461a64a5e845e8313026c17981890535088e8e2854d2169062604d82f305e24b5c04080d901aa0aac12782a9054e06d40c48771010208ec2a294b51d1252c439f83d1088e50f4292815f0d46088a0c4c2bf01360bc417982a9054e020406a80d9031206d210acc1918820c345934189a5ae0984040823b0a8a08d406c94b51d1201b414c943d1212115ca5e843f0d6611c440e83d5031221043f385ed107220bc2be859b0fb21cb43f782150d5e1534300949d1f9e46e49879036853306140af9215087d060618c83171631052690b816b02422d7a04dc63f0135047e96286808137026c02f807f00861dc404080d901aa191422c8189070e0fb4235846f02d210fa05cd3c923ea2ee204dc09b008a3a24a5894b500561164040873f07a2504c282856307c2036417c845d0ae208d411d82bf08721914216818527be02e41758e79101e0c043278575023e04a60bf863c823f) (ReplayFast.packedGroup 6 0xec7d6827300a21dac378809f28021aa2078c3cf082a08f426485df2431019600480e101360afc31c84e3082e08d406e80650bea0ba45d48023101e1c049ef9465298616145ad8529185d019620b80dd081a138c31c82bf0c7e191431982eb0b9221e403280f128ca04460c181510171019619682a700ca0f9413540f18dba5192073c8c906ce2b52042c2f910ae1272004c2f100120bcc2b1856f010a038404d80050c221b54073828d0bd6111c23586b081cf002417982610a8a0f04042809b01ce21bc91f911314f221c40f2854d0e521bbc450823d01e20014a3781ed22320ebc27240e785e61514042809b01ce08d417f850908bd039e2a2808501360bfc1798009287a074c11e80e1065a0f0404d8005054e51bc11781ed02320a640d280e681e346f487382091e950256215886e8047045c011400985e20384196800910fa185c22f400985e60cb407086d50c724a34042809b08be185c2218009046a142417f4009847a117c1308005287a074c004886f01290026098832d089e10fc088828b0232488c00484e503da1e1a04ac701112e1acc43f94c3091a46ea042c0e1013600141798085078215bc2b183cf287a04bc11a83fd0daa0bc41968611012a117c0ac828d01e220d438d415988be151428482bd0e760a2c21f9215089e20a4458415785ee528a037c7ad00de1534107918e825f04bc20a8085079e1cf2097c41505e60214a1e83cf0ac615bc1e0826101c2026c002832d0c221b542a2823d0992164c90c82a703de07ec1b184470b86172c32f865d01ce088c092812f183e0e542f6412f9e7e0bdc288908301f3083c79b40e78a8a0f342e28216810b038420b86d501ae037411a80c70c724a3420682f30136001415f943d05e24f7c196845f0262185c390887d088614242b99223025e13bc1458049087e0f9c07c8157089e02140ac83f70aea0e7c31688b101ce19940a5861481cf007c00580e685233c34a32829107d6106a235c2f11132148c23584e9057916fe563848f149d13a6a21885a880b15f43e643eb902a119c59d43e98862143402486ab05790ee6445944e873f22cc767947d19410e163b88b7d0afa32fa148cf0d28ca0a44336402380461e121a0c217107e20bc10790a120c641b42df90ae85430d0435c86c3198107ce3338d471b3102fe05f84e880cb07e4153800f00360194273869d023501ae03581150309039e22183e903f50386073845d01c10776264839e81c3039c04d80e103e6077411a80e10ada039c2b8809b057e11b47a8886f0f721a8c32c950b07720e120eec09b01c2039c0ee81f38c8e0bfa0eec09b01c215b40738571057e11b422c816710de1ee432c823d269253441c240e1800a15842b680e707c21b242f785710cd2026c15f8417081a08d406e80d7054207740a1845928ca1ee435186a70cb6196415286550c5603841bf83e3087e0ab49ef85ff07d6098414581f2855b00149de8115080907760738571081a105c11a80dd01ae0a8400285610ada0f8436485ef01360afc0a185c90cda3c3431583c707920f8c0ee91b904124392150c0050d9217bc2b881e71ea20bbc44482a10b1e19641fb8d99002200641f382ad03e903fe5ce8aff06222ffa073c0ff0cfe19f400285610bee0a84073809b0c251ac638d845e8c27226435882fe8bff4f7c44740ff81ce03fc48486cd0d0222240e882f308ae196442d828b02bd10ae7a882fe883b05fc36d88a481ff0bc4073809b085602a494b82f31e8a001411a80ff083a050c22f85092446184c14593228a133d443f1946e88570bc411e809b01ce0bcc002948f01fe10740f7814305fd039e3e580e687d722cc18fcecf0cc5039e07382f281c310c40b4842b07d60384342801f0cca1854438841e85ef153428441f3910a21ec39387510fa218b42e881f302e60f1c1e4831f227a0bdc88841f391020f0c7ed950f1fbd039e0f984bd0d02196422b815f051610c4130888901ce050c04d85ff10b5221641c88190b21216e42d82f08bff15c4063823524e20bc4041855b003e199443581730ba320fc442882e83e70bcc2b880e7082e031c20681430cd2026c13081f307c615dc342801f0cca21aca82887102e605b439386150fa210c414594670bfe45220f9c571082e3d1406b840d07ee17442b8840d000a03fc20e837b08bd018e002818522c6480c08a93b103e6018a45acc25062e2c32073c0e705e522ce61e8b5d06be30ea3f3cecf17a21f9c5a7488f972a186c767944f0afa2d245ab83111595039e07385d18ae2119c95b92970cb6529414581a91b321a040af843f0d3612f4227939281cf039c07fc655054617442f480fe8ba310c414585d081cf22cc22b84bd0d0219640af8005083a039c178415f9dfa0a6a073c4bd0d021964353943d097e09840a185710cd2026c002811108620a2c93f823d018e035c9388083012a06d40af8085111e039c10b881918de30945868d6916d1223e45a888f184922ce002841d0ac215c42b688b3081a117c1bd916e8a4b1a6c29242a38d320a8a45ac87b0c5a1c9c4388bc90fa220b444688809167050c002843101fe51bc3088f450a4a113c22f4899865e2262458c3cd1e191946328947c8107020c3ff48af8a8a007c332839b0d0a1854043816d0296211426284fb1a4e450a455c37b0c2522a6150841c914f)) (q (ReplayFast.packedGroup 6 0x308a042c08504d606120e9c505034715c4078d24b03090216042826b0012088c15f80f1019e10b40bf8129004e0df440a8467039202cc76784bb174e041c9c481d281e3002421680090a0a15c41b0801327de5244334822304d605fc04282bf028621e40f680f10d921ee444493df0d4e196c447840924fe0baa078c2bf0096068c07841ed82fe07b48d0919b204e421c1a584f90889068e95b82ed05fd03c6a07861b172a14bc41893ad01e10216135800904460afc13980cf028610b4094808505d2026c11e873d0442074c0ee806f0ce247c413790ac810b09ac0048273019e088c216812902860afc17892d703460212033d1ed23de476c89290a900ce479a139c26b0536002411185050ae24fbc1b08013028609cc17492c50f7109ce82b82fe84df083c7b6422f845e4fd2135c439001108be23f848d15bd088e1e98416843f2f345d18b8514ca0f2c5a641f380ba3d72032d21124320192005d21b1ea2002a033c4f500cd02fe05f83690f9d07be07c82710bda14bc8f4903f23da3f8c29691dc80df01bc58c41ed83da00dc01e8f8e83db3fe401c8f8083bb052c1a541d3a3b642a489291ef071240f20e7d2e509ba4c2a0dbc4bd0da903a643880e9213213c484b41a589ea107a0d1c2710bda0ddc60f852f10e901be0378a06831b10fc22b850c830315842b686110cea18aa0bbd033207e0e4476e415f95fa121c61541599946121c65c414b82e205cc7c041498cfa19fc1d440f194261d0c4fd933b142103867a68bc91df1030e1af8ba68183087c410401b88fe1234588400b87e20fbc061946c8013026c07080090286006c22e845701e2052c00585630ade0f04a1e8261000a0bc430880c110de48fc0b3854d109e31ac39d837705f25262060c00908ba0bc4196809b01c2050c00d845701e2052c00583c1287a098425e840707f2067406086850a9a052402b889a82930bc400282530496052418240c182ce05640ee836c801750a400f800b097a101c1fc838106da0e0c060823c8297038431c800901e250f422b845d0136050c00d8159003e19941cd8685010e052c21d828d2a3218544578549243a031c693805705f23c8a0a5c68514f219941cd808710de0bc414f82610aee21c43f287230e5e1d040c6815f047a031c0a5886b0c2a05cc145914122960e2c8a2415f85e2088411a929108220bd4427805705f20a9c791415982ce213c1c041578a5e16746e586ae82ab15540c2412f85520aac088c88303aa06d2037cb4316160d1c597401b80de0024070801b287a073c088401b81c201bc00486dd01f2006c024c45d05e2092c0bb401b801201bc07084bf003650f4088401b801201bc070809b000a0afc07c81810dba039c097850308760a3402483050606351c90e866102aa00aca8c80c107820f3c1fc840706a6006c57e412f80de002407086dd01f2094c233845708ba026c002815f08620a2c182812f080e052642d8446825f03e490e83050dba094c23382f50302093c2b981f309de18b443d8a7917921c9c41688930fa20f1c44040f9893a201442382f5062a1272073cc2f191a0c6c58a407d88ba1512037c1430012039c21d85030136085c22e80e105e60984146807d01f20f0403740f990824fc440c88a3294d039e04d8009042e1174078826100fa039c237905d21063bb47c4808701d20f24038883281e3188400440e7979203e203ed08b1792463a028d2e306160c64541401b91161942004c0090c8e014404d801b00120bfc2ef886e80a300243238050804f039c56a88c9004d014600d809b05fe014404d80e10012006c44c8005057e01f411a80a901e20bac33b81a3036e530c4258ecf06be2d6a03ec00908b2059c31f80510136038400d82bf047a4d24425812f05d6098403e943d27be530ca9b8ecf0e9504be15f82e9054e09bc43c40f185d20a9c18180b880fb3bd45e48f4a80a3026c00d8023a33e3cf4107908680370024323809b01c2002402880f1046a006c15f802307820f3c1fe807d04c217d4174943d02ae4f7c22c86ad034a10c414584670ba2049409784d9070a0c6c3fd867109664792097cecf0292008203ec2eb000a0024011856f0ac60f8402880f107fa0f3c04d80e1046a006c06b80dd057e0cb4097863f08b219141f4843f01de01f494a91630acd01f69ef881501663b3c9fd814900f904be1968005003e18fc22c864507d2156ca01836d08a610fc1ab83010db5008e15f80e100a200240788235025e17d406e84e305d2008c04d801b04c2056422c81a508ce4f7c356920d08620c1490e81f30ba219ec34a81250afa01dc1cf88090cd906962f68377183e3b340a44159881a007c2c8815707c6206441c412f85d6014407084e30136002407882350036037430686a10521006e00d811b89fa11b200dcf51018e001400f866507361a1453c801b0c720f04a0086ef0e521f9431f857680373d4433281e705de07e42098ba9001e006c453886b02c205b408d861481e303c420b40659ea207d428e806107ed014600486470012038404d8065079e03c411a80dd00a250f422c82e9101e17d413082bf0d5a0404145843110960d0435b8159298604bc6164159891e29142fe8b0e80a300241e080e101360564a3280c7057e18fc1758879054e01420acc0b9252a1b72097cb6b1ad22c4a028cfad04e6) (ReplayFast.packedGroup 6 0x3ae0c28117039a00ac2b881850ad2074c03580090ac215b40029203277a037c904844907ae03ac21d85b281d71d1c168884122fe45cc7dc91591e66441418282c5014501ae27e8569030a480c8b18115021e01ac06c82ad0032138429f9263054901ae0358569005603ac3dc857105f611ac20b80811e1103ae2b4854480d714040d140638102086a02fc233243100ae0c2802b086233545e384bf03060f3c12d402b978e15c42b68561087215a425f81832406458c2a3811708ba0af400286cd00560aec16382d100c610ec1519491111201ac06d805f07d61042035c43b000a01ac1bf8411046a0d4c11040638306053c154402b822a15c45e384390ad212fc0c1814d029e06ac90191630a8e045c22e82bd000a040436688910056115c21d829100ba0a8c444865511060bec031812701d613641608a63177e0b2c5f9834489b32f8409f8c2485830c2c5ee8c09058204fa075c01f01d50af621c846a824f0af4168881f058d03ae5d68c6f024e2a540758c2489af1a7c3538680825f04bc07d44c18d9613fc33e855d0b4a145429b43f1876208721efc7c1032a4c4a1ddc36307290ce617083388627048497e42b38242520a10cc1c100e61b0417294f126310626056925707be1bca0b2c53300ee3daa06cc23b01b2545422c854481df0cb440640d98476134c06c80250476151431d8143020a52c406c80d501b613f442180ef065a363c26c40ef8476134c74483bb01b608d427e846d28c61514317863b02860074212865b103a07bc077804324560acc11040ef83de061414e81dd15b503662b8823b0a8a1904317863b02863a2407784d7003a036406d9463030a08d414e827107aa13046b5839927be49340d880c3004e5134412415b8bc21d1a077c4d701de06ac353801d01b63a24218821881df036406a80ef0312010c26b823b013608d40b294b10a8a3a241f8863b0c5e1094189922b02b60a52026c03b009a4c820c4c4d7003a036406a80db000a3a240c4832d19c613661618e1e831303bc0c444d781b60354a3183f4834351140d041cb839630ec0e18aa88397072c40042cb85960b5c5c144bd8d7619e2259c4fd0b024a3224ec5172019123621b804688d715a4004411f823e0a6a209c46b086e104a243c45d05e111ce1a5840a88d716c402344559ede014c76244138b62002210fc56b0825057e11d815f0442221c23f821e889f08ec06181c5838a299c0e18ba484bf101c12f42a9800a0aa2223ca4506362a12222c50106c110ae21590a5050e3fda215c285050640ea1d4c50500110e0e6178b1519021cc4646415f84760ea41c1401b8036302c0af41c5838a072c52f40eb8d8a03aa1d4c23b110e015452f8b49038a1c721b4c369280e0ea2093cbed152e049c53840fd8f12509c07e441b841a082c7a741d587ca07521f5c3f703ab024c1f581d4883322d45d644138012158c2b894c8881f211458b853116291036297862480d349ac917402b83be01a4015414b800a052a1f8d3d3273d0fbea268c8487db18ec2a2427384e614821f5c47307790a9600282a510bd0fa6589944d15f909ae135845487cf151443b917884cb099434143cd875e321a119c16704661324a0143cba2fe40740b78fb887072e9c02a8bd0845f08bc1c193f4876314bc71842af90c60aba1d7c5350a6232121d4c487196d0e0e1c1848717950e7e3528c58873717ec17f4389881e3bda1c2c49f094612946554017802e0f8420c4383845e2b820d6c6990a49019e03381ad16422cfc2428b36817f02fc0254381840e42aa1bec20d23790db61f6836d1ed6083477a436d8422082c855432b942a1d14106885884e71b7c7b9820d1df105560aa827304f609dc85b430186a60c04898832b06ad0da6a038b3c86cf179c33e867f11510d767b490a9041e47b21a9d33f04e1019e2c6806686a31b0c975434b8b1e22aa150c4af05410d1e2da814286830f3c99a405b8126016a182c033005e00d47c58f8f005a00320f0c1e10bc50c061388df322610bde35582ba85db0a640b981711ef90bae760820f1fc50af60a7818285530454087802a83bb077442e4299a026455c0b78fae85231b3434041118b260314088428b84b6193c6cc427f88fe2aea139d08904fe469a061c7e71692030c5d2427184e204a413984d71fe909ce13d8279200109c61a8826f905642041438ff284a30944290426b8d3213b20f7c1ef27ce09ec13f908684a742a48f78fe112a6479a128c60507921652111c81b16c907be9f383b120f105668388bc922a10556900915682971984184412984fa09dc13f902e817f2b5c1728a3c810b01140298f711dee080c785406f808a1cdc44f873300a5019e9dd8158808f02140aa808508ba0bcc0048505008e0f441e9826b085a0d7404d8545057e04a414d91fb0ae200140f782f504a602fc223850700ce052c037867123be47ac7f2854f225107be07c827106ee17b40f780730a5e3daa05fc25304a202fa0f7ca271432286c1868a06808f0214004850524964fbc0a1842d08ba011c067857305e6098482b884f08220bc42e681ef0c79060676080531ecd011e04280090a0a117422b814306c24fbc92580050d9a1a04a4886550cb60bcc366800f0012011c82b8181109e0e0a110ca6317062e745a583cb177d07b65628a4d06362a3a023c013008e)))) (q (q (q (ReplayFast.packedGroup 6 0x98e13b826304f23fc2177c2ef05c20bbc0e1823b17b21b1411a942d16a61d6c3ed92eb0db90bbe536831b147907c6244864d0eae1f4c25e40b18a6a029a001c16f05121c0c37880b100e2000a077c3290809018e0778063013607c2101c5790e3d018e04d80631b720bbc1048cda83e3018c177820304023422077c1f100c70c1c1908d93065a0b0c077832105de079c03181050c76363a031c23b00c503be183832101de364a183c30b0b5a0c1a185c78d0616026c1a38cfa861708041774307865e036411e43058a32131a112c22520050bee36287dc85ef0d0c0728d4c85db021c09142d1945201d403b89ec80d3039403442cb8b7649e2143c17102da3faa019d4f7140100c60198ff900623bd2116c57d045908be35e85a081c715142b88561050e13f4925814304e252fc26b844500260044236806b0d921174a4886810cb619642048d99045e056c8c0901b22ae440c89780e322e10a1e2ac85448493492c14e40e3850e038c2dd824880bf031402f42c583be0d9a01ec57100790b060308e44857b15941d442bb90920fa2155c2ab060d0ab642a94648553098420e42998a0619d213fd26507be4e0a0f1c4571a05073e631848f160d043e17682991f6e05b480d40eb84b252dc339880a807b03ac01e82a9184a15a408781cf18e2151417191050abe41fc7dc9165010e0c5c0f1804c839f03ac01e896d0ad215b42b086c9039e16cc0358541020a029420c8d8f076d073e075803d0be2005c20c410f8ad203ac4b6856d0ac2149c087884081d715a42b6800906c2492c39f82a904fe003c0098bad01d6149c42094650bde073c27340eb984a0afc2b48c6f0d8a00240e98b0d04fe2eb4387938e807b30941568b0d037a15a46379487007a30942b48c6f0d8a0ab458681bd066e1d6c3ed896d0ada15846b4859d16d2149c26480eb10810ab6612802b289a31b2154c1d3083209fe612856918de1b142b683612496074c2fc8013161a0a740de8047152a0ce43ad87db046a2da42be944b10820ba426f403d8af6319a019c033007a3b72135c26b215613cc849426b89ea13ec8de421ba08240049778ee30436082c107901f02864112085c3a72452042a10dc21b04d63b8c107900084d740040939045041a026c80f421ba08a16d4820421588e6183a028c0510ff906fe51b89ed143e19bc51941b9a47607843a9412b825609aa010c021298906ae232848b04fd048e01d81228293140c2608148834731cc6128319175904be1ab812e821700e4a0040ff89b6134433a886881db03b417082e7180903b654082e314f902960f280ed061a029454340ed814a29fa053c6c105c63b42052c0a503ca03b405382f081db03b405282bf063e0794076830d01fe02941748c1703720afc6048535055201dc9138457182103b605281bf035502960d1821501da305c2b48c15014a042c50f8c2500e614bca5b854501023cca052c1a3042a15a460a80ed182e07941868c090a5e0b9410d80a485531af40df8c14843703b460b81e5061a3024119866f03ce1d4c60840a581da305c35e81e50372361c05283390eb21fbc91640ed83ca029e053830d01da117460940ed814e1b1c0f281b901da1f1c3af833883cb0ab459282a91406291c11d8c1508ba198c15d8b1d02422c340f2823504350aee156845916490ab657f82a9140608ec60a86c5148e068c10a819b05ca2c84156845716390ab6523890b08022c3458d852f0c510aa60d182150ad22bfc15482e1148d0aa657f8c15055214cc58642a98e1e087212bc7db0b3908ce03b81c30d8a14cca59833884372b3410d8afe84431174590421b8386068c10a80ff0be200142b4856d0ac230542d9857d0a4e173a07fc0ff04362bc41858ada84370c3418b8b90837f068c2b48214814b361c0538c170216287c0528c248217068c10a8569021606ae0048a8715fe029c41b809b0a8a10e4a4d8c248217068c10a810b0356036c48541ab814e52dc08581a3042a15a441b8aff150e06e460b8c150d7a2ffc0a3823516ba49c42be8c350b36129405a87d90faa1f843f781b3064e4d9c9748d87186e079c3a9410b814e06ac60b40a795fe2ffc1888b9d034608542f8845d0cc6217c0d182150cb230e425086a315fe2ffc0a38325037e181c6128459186e2a1c09084b50f761e8c3739331014e0e640858c15072a0d8c1b283f71869079615f92168217068c10a86590c0e309422c8c3715fe06fc0028bff06222e7425a87bf0e0e2a1c11d810b143e19cc4058312835706ac33186bf0476287c57f81bf046e2d740558c2500ea4c120d5cc150cc6186454394b70e8639b20d1c1a328322bfa0d1c31b1aa1053e11d8142829b417c88e81a3029e42fc105820f2202053489041a381b63c620a7c14f04023c620a7c0db2239053611d851924c2448c06c8f19046a1e5414f82a721fa417c0a6814f0e461d042558db7201610c488f415f8ce210a20a7c4f9006607940a6c285220d00661a080190939049e06c808081ab03542564115a2c60cd2087c5ef0b65005e00b8e890ae202040a28d99268e036c11a94b50ad2074c00485610ada0014015818500861d9417b81170586095c8fe815e81d71b2432b85b2802f00ac2b4857101d6074c03580090ac215b40028185021e1b242d9867d002e08f2087c417287a10ec3a381ef07cd) (ReplayFast.packedGroup 6 0x5442ab80250a06350c2d893f10ab2002416281eb0293155c0a48e6682ab353c0a88d37078634941d5876d0ec612c468e4151886e00920a2c38b01261332096c089094a12841e3935d024504ae21383848247128424f83c729f9042e1e289312a0102de1c583911ce202dc68240df9a863a441e48e5281970ed40954093a4820dc2012c02501be024c06f8151019614141b0924b005a048c6928d1d1a62042c69f4123824636346cd8db51b520eac91480a28247037c0a280df0942127c09183c71c721f9433881730e521ed424b412381be048c71c8d730fca10ac0b983be824712942508089074a1dfc378872b0146075c18540cb8196368469b80390259032e09185b10012032c0ab819d02e6347469f828529f1032e6a78db51d060f140654151800a037c0a881230b62104400483e3035a353c6da8e4302aa397473895050e461b640838d0517920e2c1b58ea6835b16c4004800502ae06740b98d371a3a34ec1428bc907160e346a9836b199d06767198d311b3638441e4824682af055c7198d311bd213dc1e482ec82af128424f8671092e1edc3d9872b0ece055c68e950d1b41055e14295051cc234da091cd431be236bc71e8e911ca6021c27c812282a3037c250849f0a0a0d84925802d02a238f40ee8e910ce2125c6d787e50e561eda0a8c50506c200446cc85b1082e0cec06740938782024c6a18df11b5e38f401c95050e521bbc2498e9081270f041e783d3043e024c0658d371a62244c69540cb807204b406581459d0637d40858e42825b37b47278e33021704b43f240cbaa1a1d8c2a6876d050a540471c40939a3a36846c68d9b1b6a13dc0438092804b009406f80cb07a60902065c23b0012009411a8151019605146d740cb818e037c252849f033a0ff40658c4505c22ad2012c0250476031c0ab800902a2042c0d68245039a518c2678b2a848b129424f8c91089220720d6c4a5094649c42ec845b15620b84621410b894a385c70e8de71b2a34ac1e2810a82af037c282924b004a08d4063849f030a055c14e80cb104e11743a3415781be090411d8693094a128c15f81570802115c5948cad24ea310a0abc2bf0a0a0d84007924b01be0904002823b0892055c26d855316560e1c0d68427087906b634984a1093e32dc59b927518a9055e06f8241061a141411d84a10946127ca64949116563d440ab885f08b219646584157857e001411d86910946127c17982f10bd209141a58cb318f6055c65a402581be001411d80c7093e155c0128505019e090473a83612496038c0088d990676196442f86810e32032c17985c705e206b42f482448483031c6a18df11b5e38f404384f9050a1c940b98e90804b08ec00480df018e032c0a880248197379c6ca8d2b1c22389c04384f9050a2232012c55704761a4c250849f039a149c012854528c60a8c364885f019619649388cb71572188c62a41cd839a090466e4151824e036c0a88dae848308446dd41cd841a082c68541519c42083474b41459c42082c67e41238792024e0b9812281230f3c1a083e30122024c1b28448825b48e41d540df81be3702083c4a50946013c1c6837281bf041c75680df1d36082c1a38e2c820f083c06fce9b1a22036c0408d10816f3994430404580e60c9c9b5813a80870afc02180b701b603641bf4043816e010c265823b10a614cc3a3826101b6036406381610eca01141358fe3224e09048554043816e0afc06f860d07b2010c0c240df816e036c06c823506e902de05b943d058502de14787470c1a08d400b8405057e02dc06f80d7020e073411d8367025a054427180f6820f005c05b823b0c71037e0e6823b01be18e416040b7800a02dc0a2828f080a005c0e682bf080e0a4c3d3929504e6014416d82e1020d0a4e11d811a851f0afc202840905720a4c14742b9839a4e32147c1a702a20ae414781848813045ca37414d810e02240a64405a87a0afc08a874687e72a841708c3286eb0afc1ba93d106d90fae11d949504760b841648a7687d317c415183f286d716ac06c84fd079e155c9f88411082e0f943668e6506d6366432c83288163071c05843e78af64dba1efc7db08f9032e0fd865901950f5e35b93a6876f45e404d8f6a829300140a44365897e0d921d4cf9702de42da1d3d0af02de3fea1caca0d175e2e6c6998bb4870316c44268410842b026c1bf41eb842a07aa1bfd0cd06eb0dd40ff820d21e90dd61c09050842b08540ff820d1f4d08567ca82071f09018e03182148293018c0a440d580c603521b5c063096504be031812e86cf018c3f8411180c60442145c063051503de03180f68197018c06542ab80c60aaa1b2c06308a50d6e031837486af018c33b416980c605a21a9c06309310d1603184428673018c212432f80c61022196c0630e410ca6031836a84d3018c13441fb80c607ea0dac06303690c9e0e09358864b070c57640f19ea251b4a854095830a03c42d882370b5a15a408b823b0102025417f8023017224b43bb836c81e315942b580f0864301c4543431f857a15ca18bd41f0ec232820dec1bd150d0c4e5a98b4886231404a65430b861640b47fa8311041e3b52188d0270b163fd4185902d0b6200241069012861713f42d6830b0012404c7fa846d03fe4012186c0630b5a0f4c071835a8617007428285ad08da1e72183c5f528a1)) (q (ReplayFast.packedGroup 6 0x4792091c73f016e1e9ca32921102ce1e6422c82f28063061409180311f121ce405883c7210e39d4842412384360ea47cb80b1078e42b473a90a4806347ec0918fff1ef213c40b980b1078e00c473a8ff682470f6c0b884f101623e541e390ab1cea428a044c185068614141b0801123f611540978f9321123ff485b90b51a9605b407285b909e21bf4058878f245e108c23084411b32059c850905501120e74091412f842e04bc10d91f71fd603940d2412f89f204bc072841f041e3fa2097c20f2085042e28283610e7e02dc2168437021642bc8f9820f08a9042e085842d0e7e02dc7c88ec3041e3f9a085c4390e7e47ec05b842d086e04c41e38145021639d40978f5e828b47a473a91e0826310e409880b102de05cc185413188720612097c20f042242cc7fd83a7071241ec908926d053e41ac13a82ca800716e407280030f2d00c60188ff907b6421a096cfe31f1e083c760412b9d92083c7f6412383b22b92085d0a7041e3d9a05bc5010a2e11142a1800f08b24fa2053c0e5016d00ee01d8f35003a036c0f980a6807700e48c08271053a456c0b883d3021645d473a916d030a2b641c7803b2305042e8c0803922b605c47dd8185078e02c201dc5ab024500e601d9017007204ac26740399fe640740858038825700ec80b90190b6a17ec112403ba03216c47be803b203640541e4812b02163b4a095d0151fe60e34663820f04024074801846d09fe09c201dcff3203200ec2da812a8077406480e803b007104ae280846d003a0e4a091c50501c64fc208fc2312951042e97790188077089406d81f2806b00ec01a80411d65041e28c84fd03c103ae09081c100e60622058c0eb020e042c58e86010476280c57f80b1161903ae59180eb020e042c58e86010c3220f435787f70ebe2bfc07580a1148d03ae07581068217041c57f8b0d148e042c11d82191405042e0838b0d164614bc57f8a4705ca042c5748617026218642a280770466079c3a9873b013607947a1410b948e041c3018b0d05a6042c591852f0d5e1fdc3af80a115fd042e083810b0d822bfa085c1070476280c29a8d74820f291c08387c515fd041e1108b2481d70b9c52340a7a1a6460a019c5310c32165c0638545010200cc0538f4301d60afc265874705c60b9c9f6880d29821f643f781071eee19c47b941078ba6090c5459333287a0dda075c0c70102165c2a28f3308260eda053c6190a6201c403a84cb150a071ca44868f014d00ce00b8619018e14c4075807100ea00cc2ce87e10ebe132c17d8a8481d7005c2b880c70102165c30c85450a623b1c0838f3305c60b9c07580991485041e3e5804681eb2df40d08c5e81df144c11d945a81bf50ac31340b781ea1ba46e7409f949e290c16c8a3c812705dc91f82832851001e00380ee8123001c3e440638d9217c4174811e807f177442f4039841e3b4a012c0b9125a1b7200cc12f09cd001e04f80df007e00e401284a1093e00641e4800700c605bc24a87b30ece0cc41e780911cee18ec0a4406380c6037c04f81511ade0f8c89d80b71abe335c1048d8108ae546a003c03f00720f2404f815101be009404980071b0218ec1e78148800f00fc01c83c9094a1284251849f02de12543d787b70f661b6437887671a52130c1bc80072641006604f815101be00e46be8019016e39c40a28ea7000a0daa05bc0df00c6027c1f184570dc500660a88d7d013e037c01c80251a0a10bc74f84210f221b843b78767020e0cf473880191d4d024e01c84f3007e00ec1c5809306a9027e0e68151007e009404f842f02a9027e0e680df007e0094a80877b0f66027c31d90ec813f00e401f810b09e6054475381231b01018e250849f00c631fc2528caf01be1a4c0c781990d12027c1fe83fb03d5027e250849f00c631fc01c803f193a0f2404f80df0942127c2528063195e0f8c01c8e7107160e3475381271a09027e250849f00c6073464e406383ae037c01c803f093e018c11d809f025a04ac59080b7162504b606f803f047600e424f8a35145602de1e481cd016e16ac753412b807e027c24f809918da127c01f8099031e065c0cc8aa9048a05bc022409f8ad6018e0eb80df004a128c24f809f025604b45908b33115a07341d983e5035a140c0ce9519058a018a096c12d01be027c0a8803f093e087c1208aa918da09140b780db00ee335a122c21f1c85090601c803f0792390a095c44901bd027e09680df07fa0f040638151007e00e401d83cf029a027c374812b0eda54040aa412d8482037c20a83ad03ae1a4c0c781990d12127c096821f162628149738b3c825b054401f8e39061604b47214241882e037a10fc151007e05b40b98d7c83d732dc9738a3883af05440c241cd807200fc1e283c91d050676281867f0b5e15ca06fc0df02a235da06fc02501be10bc74640df807210843c987b1069a00fc250849f01be53f474841558942127c7418d730c3a39fa01cc025086e00fc72e819d1cc6073472783c702aa1dfc3788da1007237b42498e32839b394c2da8025000a06b627f83cf0aae05249f88635056a19f4194419d9b42083c678820d0136385a0abc2830e9d05561e3950082a310ec012403f804a00fc21d8d16807f350c01284a50942054469b803f02aa0f041e78d3f085e352421087930dc21de43b383a3098a0d620aac1551a7e) (ReplayFast.packedGroup 6 0x2c011823b00420c0c153801905e100869ef8c1f077217b200cc63f0c3208ec0a1809b01524ef415f8439085a11dc0ee817f0576094c01081650249004e0378085047618cc3228145002e4f7c0048437057a0d84009924b057e0a943dc8063046a137432d80c300320aa2042c23b001201bc178845f006238aa037c09b0476002415e806f012e097c9b6932b0ac60f442a282f305e206a40d78697000a044c184847b01c619b436b9465051a09340f180f906ee0d2403b808481c70bc4179823b0f320022037c09b047649c400482bd00060d84925801127ba050c21b845d085a171c786866d078e01ba01fc0170d9200fc267945b28c6134c28c83290cb6016c11e857101c60e046ab881d014a162401e418f8a66146a09ac0f9073600ea030c1f500c204d20c3c187248e1d4c40b418b8dda290a01dc05b10dd00de01882350476141402d803724960d840088437085a0924138818b24e211749ee854510ee1d1c01d91788317141411d844f02ee00643a3417786da11b4784403787a6016c38283d10ae20f0421b842d087209c414e803703ba05da0c4cf511dc905de1778ad682b71bd4106820b1d8d055e248850e82a717e4148414d837602641eb4117822e54720a5c1012a3904ce21b8008824717e419d411f8fd61e94997410b82161d1a087c01f0d0a09dc09f410d8c3e42b2084c6bd0f05034e069826e81ff1b1408440d5857e056a067cff9041a40fa05ec61f10b1016e04092ef0476026c093805b017a033c6698214819f09c414e88770e8e45e205ec081046a4bbc11d809b024e016c10a805d03fa334c0fa946f0d921b4413881c5089e04cc413804300ff0c4c1af817680b7049c04d92ef06fe017403f8011023e334c977858703be10dc0c28081013608eca8382352a164d140fa84db053218e41ea8d6b0732119c05e8353012e016c06a81dd056217d413281b115c2009ca2640bd89b60a6431c83c1030a03fc13080bd019e45a42af40cf8996175c32140bd830a103c17c810f0c86132a05bc68d290d029ea40846e812353eca7f404f8d724eb2003c0071552013c0489397150e2abc1a780b08123001c5438aa9289a013c5578a87063250f4531408d86325132003ca95000e003e22e94b6800f117400389ed001e2aac54383f11559001e543800f1556001c2008aa30af6024422e8aad23161f843af94b70665001e0078aab08ba2ab42978a870122001c05881bd034208d452a4007801e2aac22e8aad150e02440e88457297a2a9434b869b0f362a8c05e83f506c6059c04680068123013c5578319061e0c6c5318a7f0162045c436408d82a631e41968431176d001e55686010646003c555804f155e1adc55384c90c9a2954003857d0f3e024422687550316055a027ca87001e2aac02794b7002e02c417d875b0fb61e84556404f809e0964543800f155611747668aa8809f003c5558a950a662a1c00b856d009e0fa4058946308da0ce40de865b014a0f9ca238aa30afa132452a404f800611aa007c00f15522a1c0278aad296e5332027c00f011a2a1c02782bf04b2202c30685f50c91013e7678aa8801f023411d89ed150e071c22e8aad296e022c3ae86f9152a043455183ff001e013a046c0a708ba0232053ca87155216a405b862f014d02de5438aa90d8e08ec4f68aad059a380a053c5390a761b3c432826903f6100c557840b14fe06aca0e408d950e52dc11d89ed038e2ab4045875d0df2149c168808d0f562952046c75d0df21d64396823b13da2a54168810d04262a8c044c1e70991013e11b8a95047602044378f51047602040464003801e16c400780030872162c16881228007003c2828361002210b421b8439006200542c58003080211749ee8841296e00ec0c28089016100ee8fd901d22d63ccc1e591051f7245f483f80b7009e076c0a682f68007003c2168437087200c400a858b00322104a5b845f08823a1c178907f007600e42ca82731e66000c8be401981ae03742828361002610dc21c8235014e0afc3198645028a018ca488019089d029e21b8031002a12e401f80cf1731003e282924b001e0254053400f8a0a003c9f7814b10ce12341b6414b8a0a492c0e980a6801f141411a93ef249602a46e3800f252e038c01e80a5006218da007c50506c2003c9f788670c72052c0fc80a528c905de1778ba682e3071c0e08a8e82af0cdc98e810882ab4fc440e4151949e0b5c58441498da2179201ac51f02ce0dec0dc402f806a29e4777802f1f1503be24780ee828b0d1418f41359ea214741fa40a783ba02c201bc30b233a3efc8cb81dd233600dc0534133a33e421c106915482630c2c895827d04ce419a097c43507e904ae3d482bf0f4e04a628c85ad28b501060209010824706145f480b0819b167494080cc82170cd416140ef832204d42a540d384f609e410d403f8bde00fa00ac5b50a8a117428083470a8a0c442368361002a134c1f080110892105c0778b2b077a004c007863b085a190422c93b501a604cc4a58249065d042636086bb1981034e06e80d708ba06d422481d5173102de1448129007502262e382ac8033098400c82708063042c2828361002210e439f91fb016e10b421b80890062048c06984f92a1e0f6c3f4872b2a0a3ac41078f8281a7086c14380e50506042437f87270256034c0ab84611b32))) (q (q (ReplayFast.packedGroup 6 0x30ca031c16b1d9a2d9a01bd43d091e3b3c018ca43159605ac57e401f8016006c361943d00064f7c25b87c70ebe1f043ed942d003e294c1a88036803f002c00d86c3287a000c9ef84b70f8e1d7ca1687c10fb61eec0d987bf0e0e007c5ad8c330afa496c23c870107fa11646138c2925d208246de401f82d60acc22c8b5e8037002ca1e8003047600c49ef80b300c6020425b87bf0e0e007c00d805505661164627401f801608ec01880b3287a000c9ef8081096e1ef438882bf07d6023c6318a8f160e007c04a80ef0ca604042fa806b052d0256306823b0bda4eac12586970e15023e11d92b905c207b2040c23b039e3b3c170883b149901ae11f824b0bda02cc25d944d0f76318c5838c030e9a0bf2031c23b0083323458a8a9d185e0b8496a4031847601ac1fe800b287a036c429801b0062018c157801f008101ae005823b054250f4042800301b64f7c429801b0062018c5b18b07188e123c2c180b5191e0d8c0048545027e30ba031d2d503362d02018cc630336330200dc23b10a1002ea1e800301b608ec0058031160a317c546801b07fa30ec61684910a6601dc4338f72808300244338f328037002c001803118be1adc546943d160a006c622857b001230b429980770b321f643ea877303661d3497f8c4d008208d40bc4041a74648ec3f98c00806308d4001803100162b04a1e93df05c22df40c78c888063002ca1e800327be01041708a4b00620c6c0314041800651f4408857d0a6608d45b540318006292c00387eb07fa1d6c54d83df1569006e005943d00064f7c38c801b151a2afc29888108037002c018800318ba14c438c80db047615146168077003500c6a1e800b00061c649ef823b0062522429983cc8063000c9ef8719285a15f4018823516f500c60018719044d002e001823b18b650f49ef823b287a000c59e8cbf157a0b8490587550e9a1d743ba87590e0e002c65b8c85006201dc1598cb3064a2fec0ae82e924761fcc60e4031800608ec55e8c8500ee0b8406d8cbd0a8a0ebc00dc0091e65005600483e901ba035c22c86c91e8a17c430c8261010a000c06d823b0672196432d81690ae201ac22484cf094e0fdc21f828b0202047400d8081002a1ea404780310081020600180db014a1ea4040404190263be47a680411edd00c600193df04760da4a6087d90fbe1c1c3e1813b24ee1da4525401b810a000c06d803d00621ea4047801b01c1023e238820b209a08141e48f84810b0f4c04f404d8a66003c37580f4806f2a845228a8525aa2a6a00fc23b1d6a30ba007c57b0afa2dda001c407009a003c11d807d0012101c01b804d000600240e88401080e036c11d845d10a61d1c406851f0a6603f42f993dd0ffe060ca11801f0246175a026c04d0012101c01b8030802b0054029404d8006002411a8401080e036c11d8007009a30f461a80770a663ccc2a280851e56116ca10404d838601345b98c9300ee02d40a08c99011e06cc3aa808b08b63292047d2e903d2079c3a98bf6809b070c050875b0fb6063c23e8b6e8007002411a8401080e036c11d8097000e2da46338c2518de02d40e1809528c21e04293852b10821d643ae875508b6000c383878b036631a499c92e9045604840f38209011e348c241844b0272058c026409f886e003204bc09708ba00242658030812f101c0048036812b08ec0038b69184a31bc2be8622810b116ca8d40818476001c0e5813d0e0e1d6418b8c3b047230f2037c43900cd01a60678038803b0db4010806880330074033800906da14042d6801880d342b47b6820b22f50076033801d07ba0852033c0670012458484981ff041a439c08d91bc80cf424c00491610b5a0df2031c491016d016602c80ca80a700c418e83c10b62014c27e846d0701014e02d8250806308ec02d8251002213f4236866b079241f47988201219d00b602d80119e5241340948604801b004439f8009005a0054006842d0092014c7b88ef7041a3cba016c0110e7e14141b0842d0301004601680630e7e10e40018009085a019c006801100d241f4018907e80d347ec0378069042242e2037c2111ffd01a60348211216101a6140813702fa01a485a846108c636648514067a15642b4853907902fa3fe2016c0630872000c004842d088a0054008802d215a429c83c8f8f1ff242a41cb8137078e01a484f84611b31018e39f85050012018c00a85ad02ed018e21c8009041600e4107873f0092460c27c842d22fa039420f87a680630f040188f8720ea0f1c1c7907720f216c4282843927e2142c0c29071086e52fc0698ad88093056c2ca404789fa05da013c0bf013e0b7c0a840239f6a05b48aa40218b5a0fb2005c1c30636002a00cc00902ed002e08f846908c60dba004c00b0266002c0048046801716b42b5800b0032016c04a85b1046e3d440108023007615a402d8135049e119c05d83a08043002c21c843708ba171a00cc09500b6002c2b485b10b4e0064013802128c9009e2b5800b0da610e421b803105360aac2434021809204d200cc6210015004e76081731ed1002e004800b008e04cc005c5b1001218240408237012a15ac2b4800b0026019c23382ff0046009c3cc8708802702041ae400b804604d4233806706b90026009809b047600241e980a9277a15c41e8806f029e002c21c81dc8017026c11a80a905fe) (ReplayFast.packedGroup 6 0x147c01d92bb2822146415b403180ce00248bd912d22ee00e43fc803081bb117406e40d781ba117400a80130e8e002483c843700ce0246029854c802b016c00f80c10026002400a80910e8e035a00ac01f01821512009c013001210ec00a40dd803e002402d80bb01ba00762e9801c81bb037400f80bb00b6002478440dd803e02ec0049119240a006c06d811b0075036e00f802501622ecc38a8bae81b3007c05f40d790ee3cca008c011099102f62b8802380b6007c00180bd001200fc01140bd803e002400180bd018b016c1b640bd803e219a032c0d50a9a21cc05e8a148023484400f801100ca0f3c0014001803e4d242c980c50002000a06ad0ab021a41e202cc57b2315000600080588033000400c40918002024201fc001007d034e0008394819f00040df40578002015a065c00105a103260008a2e818f00042ed40c3800250ba060c0011bb102fe000823c8177000420a40b9800227d205bc001141102d60008a168167000450540b180022832057c001142102b600089e4815300044f3409d800227ba04dc00113f1025e0008a1c812b00044f5408f8002288a045c0011425021e00089fa810300044f9407f800227da036c00113c501ae00089e880d30004512406380021042030c001143d017600089f08083010402e864702563c9a02ed0ed1e79010600487a6804b01840208c8d00c60094642805d1902120495c8c2e80c701a46174061804a00040308c8500ba3204637847f082e28b400b8b1501323f82030c025190a01746408571191a1204617804100d24ae2020c02500823212001c003082d0096030845d191630bc54e84cb004a070c045923d0eb10176031845d185e018c02e8c8d00562c5432c8a9d08ae31f464580af02a62ed202ec06308ae31f402e845d185e2a7464586b502420b940a5820280bb2a740358c6f00c22c5404c805d185d01ae2b88c8d00c230bc35d80630aa231dc05685bd1539018e61783ef00c632340738069863250f45da4063990a19643dc8c8b03362a72030c0011459017658a81c30d7619a407383370eba0004516815718de4d5402e80ad18ed01760e186bb0cd2039c19b875d0e2e2c541c18551190a123c0bd86871819016600f94df025d0136265814917bd010e5e48066806f1cd40c54031803e00c47c780370c8e3ed410581271d8100de01b8f8e80633e3c2a28fe30062151409640379fc60bac018c20d01363ed2012c45718f9008e2a2836c803f002402d85b10b5a0db200dc085001d006650b8a110902283a00ac13104c600e4141826d20c9004e004913080234d2403040018022000c000806d04760024023401180060004036800906d900060018019002200041a68e89013608d41e080d900060cac1bf805d03f203c49924001802203641a68003018e026c1bf826b19a6541c034803b25a61dac37880010192331c23a4001a5a61dac3788003018e3ed40118000802300442e9800300120072008c0031d823bd427d80c7001207bc78d8f3d010e004c392400f869a0062005c5172a12546a002c43b0071000e00584fd00120014042800301b608ec082846d0022003c413810b01aa04740d3819f035e03dc0109297030e02cc9de843f27be040425d87c10f521f6ca6081ed00ee194a008c23b0016133c00880db010a00240109167046a0014001844f1c820a143254011801608ec27e846d000a021406d80c70012524c2e0866b0022021c029803d013a058436e400f800a208a005c2350016001400480850006036c11d8ee50f4e541c00787471046010c413860d021e4f7c981807e801f001400480db1dca541c3d3823501ba035c042813f001e014c01e400f804a1b7405c8255067d002e00280dd01ae002404280db058608d43d38ee50016541c0fb813f09ba03ec012400b8012036c00287a70586021402980170ae200f4058863102e609ca002c00b0bf2002414e800f001608ec2a2856d046a0374002800301b6117c21881190ae2112400a83e300b21fb412d83571dc900560058f450006036c11d81891731003e00a800b846a002ca1e801b003e00dc76786c300064f7c00784b70f7e1f043f787db000600c45b28351186100c629880df0d1e08ba007c00327be08ec06083fd00620abc247800f0dd500de00f801b001650f400193df101a00dc03180c1073e0ff40ae80310996175c247804c80c750f4005801b003e00dc00193df0d8612dc3e087db00d61cd4173822318ca4b7403180ec80d7294c0848a90806f0b8c170889d0b7e4ae200fc00b287a007c01b82e100d629649c38a3a80d7007c01b82e1003650f400193df001615f40358007272e11e476d853307e501ae2be82e1287a000c9ef800b07fa01ac76d92b90a66111c1f9406b85c20b24092944d0fea168c0ae8399147e167c2758a74806f007ca1e800327be006c00580370afa01ac0408479011e0ff4018848f0afa1b0c25b8edb0f76081c29981b325d2309a047cbff25ba02c2035c037003e006c005943d00d60206549816b07e501ae00193df00c6123c01840638afa11e417a86c3096e3b6c3dd82070a6606cc3d1822d25d208a40c9877d08ce4cb46154037803e0afca1e800b01b62b2c5b38a53091e0b3c5aa860d25ba2d5c1258895060a09ca00fd43d00064f7c00d800b003e00dc03580631526063c52c406b9d9e)) (q (ReplayFast.packedGroup 6 0x3402d8023008200142cf831b060e28fa00ac24b0022098406c805b00f6003400e80150032082c011805702b1006602087f50009005603d8641022a08c408340118012002c001c0110006098402d801500f21e9c1398e611792484439380070aee1f4430c815e8007098402d80151792153400383c106da05240014011802a09842fa8010802b016c00c4011800e2f22007c5310191002e000800f0015001e011805b004e0034000800705c20092003c00f001a022c02d807b0106005403281c709522adc7b583f9000e033452780111021009e02d8001001e009c020800d00224fb418d8036804f016c012402380ea01dc00a401988361812008c00d05aa50f4009400d80020034008809700e22a12008c0750069003622e800f00f602140118c650022315c00c800d090a016c7b94019804630c400c8069001e319435b808500f6016c5488f6b03820fe42548c488047016c01182e7004b00240024023803200cc00a401988ba011c031808f003e01d4007803b009e01bc04286b5244e115c0224017852a44c40094015804601ac00b801900ba01b400a87ea80330064011c09b001e000200cc01908ce02a200cc095002e01b400c849100ce0c5470a88030fb65304033401980320204003809508ba00640408551013a005c036806700fe01643f0875f0fd601aa00cc01700da4e1c035401780d6005c04d8019010250f404680128033003c04d943d0026019c035831908ba01fc06185d51d961d643f7840d0129004e0118013004a007c22e80190096086402f40258032071c012807d0fae2042012c45d00250066009845d018602b4011804b00c202841d880b08027008c01380250032021c00e80b500464e1c0094019804a005c01180ad003200a405b4019804a004c233801905c20152014c2e1004a004c011801726fa02d2012c029003a00ac012802300263b3c17093d48057119c011802b005e0b84028402f80465134009402b9d9e004a014c04b0046004c3eb94cc804b0094009928b0f8e1d7c011821d0f821f6c41194c1004b00940114027809600a4009402580be1f14009c8271766012429980af0026008c06c86c5038e1a2c29e80891789004e5d98075015d003e2b8800f0bf217bc0128437001f00ac2b886cd0d02196c04f8457001e004c00e800900a6016c017804d018e16dc01b4013803a001c01e80a5019e01cc013400f801e15c401f8457002500963a382f300b6014c01c401382ce004a008c069009e119c6028025187e0244584814d18ca19640a980911612119c403802300d2009461f80990376004422b8c511522048408181750e261c1c6188073027502460158117001500462338c05028e2c245488191032601a4618951d02020042012ca910aa23124012806901d630c2012c45718a1003e007802f0001007e00f8024811f007c0b8408b803e03fa042c01f055d020e00f80a680fb007c43b406f803e214a033c01f0171019600f8ac280c7007c0474061803e022a02fc01f14d1013e00f8c608093007c5e84047803e2a3a022c01f189d00fe00f80628007007c001403b803e318a01cc0cb000900d603b806a8063016c002c0051e5202147964005800a09841a680911dd5001600580051e6a3cc400084af069a19a475b80532a1a1d9c3d9849b02e60102002cf3100423ccc2798eb71a521dac3788005069a014c75b816f0e923c42013c05b008100360038027187e1174006402780c2009c61b8e49003e30f2013c457001b001c0308c3b039200340138c3f296e09fa013c00d000e018461d81c9003a310435c804f0dca1f0461a86f701a202ac5ae8237184a30ec61e800307764d22011c0231736007c5d38533003e2e9c12b80b3003e2e9c00e8bab0d6e1f049d6845d1749008e3a3804b003e2e9c0598b9b14be14bc35e80230fc21fdca7940238df61c34193819525f90076004801f007d005618d81f080230704022400d86420182000c05b0046007c004856f001a000405d8176800302f4000400d88b2007c05f800d00b6007c00480470012016c1b6800d8046007c1e7805f0175002e005801500b6000400f8545001202fc009836d0f4e164c1fc81b7097e0d6c006863909c600441638301242204fc0298bac802300443a3813f00a6068a008c1671d521144088923a8003007c00480230daa02fc009856f0b26000401a8010802b002c22e8013002a0362009c01f002500562ef80008027132405f400f80120312005c013003e009c00580bb00c60f3c1e98571031a007c06084328017016c013800b001e05fc0c281dd15b1003e004801c8017009c004800b03de008421b80928017009c0ee818500120074005800f087d002e0098009085a182c033851f001600549094027802610e40798009004e01bc21d843103de002c22e804b0062135427e856f04ba01949da87fe8063009c004843b03de10e4037800b08ba012c218801f00620354032854d0782020c0aa40318872009c0378009087607bc005802f803e01f2005c02300b6036c1e0856f0a9a396c005923e804f016c21c801f087603040178009003e018c1e783c10a8a1d1c074802d06b21dac37882730f4e012424980a32201005622e80268027006c00a801301ba012c06b801f007200c401d80250a62034a01dc01f0a8a002401d890528bd00e600482c705ba) (ReplayFast.packedGroup 2 0x48001000e132c00f807b0062003c001400188ba0002001d07f00120014005800d0026002400d8002801b008400b400b84c2002a002c00b0012001421c857f000b002c008800504c20d1c32380070085001600a801104c201ec0028bdf005a014c6634005803a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29204 : (runProg 6 (evenMask 217) (s29204,get4 s29204 0) p29204).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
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
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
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
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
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
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h20 h40 h76 h82 h84 h86 h88 h94 h96 h100 h106 h108 h110 h118
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u118 (R u88 (R u86 Z1106 86) 88) 118)
  have u70 := (R u118 (R u88 (R u86 Z1118 86) 88) 118)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29204 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3876,(R Z7052 u82 82),(R u1 Z4 1)⟩,⟨(R u20 Z973 20),(R Z4758 u100 100),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2065,(R Z5659 u96 96),Z2065,Z2065⟩,⟨(R u63 Z3024 63),(R Z6408 u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z4120 u76 76),(R Z7237 u82 82),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1304,(R Z5000 u76 76),Z1304,Z1304⟩,⟨Z2351,(R Z5780 u100 100),Z2351,Z2351⟩,⟨(R (R Z3226 u94 94) u110 110),Z6608,(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩⟩,⟨⟨Z459,Z4410,(R Z7426 u85 85),Z459⟩,⟨Z1492,(R Z5142 u96 96),Z1492,Z1492⟩,⟨(R u113 Z2570 113),Z6008,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3418,(R Z6768 u94 94),Z3418,Z3418⟩⟩,⟨⟨(R (R Z720 u94 94) u110 110),(R Z4586 u100 100),(R Z7684 u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨(R Z1812 u100 100),(R Z5510 u96 96),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u63 Z2821 63),Z6159,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3672,(R (R Z6894 u40 40) u70 70),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3992,(R Z7118 u94 94),(R u65 Z28 65)⟩,⟨Z1129,(R Z4851 u96 96),Z1129,Z1129⟩,⟨(R Z2105 u42 42),Z5706,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z3092 u44 44),(R Z6467 u40 40),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z271 u22 22),Z4160,(R (R Z7268 u82 82) u110 110),(R Z271 u22 22)⟩,⟨Z1343,(R (R Z5020 u76 76) u100 100),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5811,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3253 127),(R Z6660 u110 110),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4454,(R Z7465 u85 85),(R u15 Z519 15)⟩,⟨Z1553,Z5161,Z1553,Z1553⟩,⟨(R u113 Z2635 113),(R Z6038 u70 70),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3467,(R Z6814 u110 110),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z744 79),Z4634,(R (R Z7717 u40 40) u94 94),(R u79 Z744 79)⟩,⟨Z1885,(R Z5536 u96 96),Z1885,Z1885⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6195 u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3724,(R Z6922 u70 70),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4038,(R Z7157 u40 40),(R u1 Z45 1)⟩,⟨Z1236,(R Z4909 u76 76),Z1236,Z1236⟩,⟨Z2189,(R Z5724 u96 96),Z2189,Z2189⟩,⟨(R u108 Z3114 108),(R Z6512 u94 94),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z343 79),Z4318,(R Z7301 u85 85),(R u79 Z343 79)⟩,⟨Z1395,(R Z5053 u76 76),Z1395,Z1395⟩,⟨(R Z2504 u110 110),Z5872,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨(R u63 Z3271 63),(R (R Z6724 u40 40) u70 70),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z590 u44 44),Z4500,(R Z7593 u110 110),(R Z590 u44 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5190,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z6072 u70 70),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3553,(R (R Z6835 u94 94) u110 110),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z763 15),Z4698,(R Z7755 u110 110),(R u15 Z763 15)⟩,⟨Z1924,Z5557,Z1924,Z1924⟩,⟨(R u113 Z2940 113),(R Z6231 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3761,(R (R Z6986 u70 70) u94 94),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4082 u76 76) u100 100),(R (R (R Z7195 u40 40) u82 82) u85 85),(R u65 Z126 65)⟩,⟨Z1288,(R (R Z4969 u76 76) u100 100),Z1288,Z1288⟩,⟨Z2295,(R Z5750 u96 96),Z2295,Z2295⟩,⟨(R u127 Z3164 127),Z6558,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z406,Z4360,(R Z7352 u94 94),Z406⟩,⟨(R u20 Z1411 20),Z5111,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u113 Z2533 113),Z5968,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3324,Z6745,Z3324,Z3324⟩⟩,⟨⟨Z671,(R Z4542 u96 96),(R Z7645 u40 40),Z671⟩,⟨(R Z1761 u100 100),(R Z5460 u96 96),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u118 (R u86 Z2788 86) 118),Z6108,(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩,⟨Z3620,(R Z6859 u110 110),Z3620,Z3620⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4732,Z7805,(R u113 (R u65 Z857 65) 113)⟩,⟨Z2003,(R Z5599 u96 96),Z2003,Z2003⟩,⟨(R Z2991 u42 42),Z6284,(R Z2991 u42 42),(R Z2991 u42 42)⟩,⟨Z3832,(R (R (R Z7018 u40 40) u70 70) u110 110),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3880,Z7065,(R u1 Z9 1)⟩,⟨(R u20 Z980 20),Z4814,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2072,(R Z5663 u100 100),Z2072,Z2072⟩,⟨(R u127 Z3049 127),(R Z6436 u110 110),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z201 1),Z4136,(R (R (R Z7244 u82 82) u94 94) u110 110),(R u1 Z201 1)⟩,⟨Z1308,(R (R Z5004 u76 76) u96 96),Z1308,Z1308⟩,⟨Z2358,(R Z5785 u100 100),Z2358,Z2358⟩,⟨(R u63 Z3235 63),Z6620,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z484 u42 42),Z4415,(R (R (R Z7440 u85 85) u94 94) u110 110),(R Z484 u42 42)⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z5146 u96 96),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u49 Z2595 49),Z6018,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3436,(R Z6772 u40 40),Z3436,Z3436⟩⟩,⟨⟨(R u15 Z726 15),Z4598,(R (R Z7690 u40 40) u94 94),(R u15 Z726 15)⟩,⟨Z1817,Z5518,Z1817,Z1817⟩,⟨(R u127 Z2840 127),(R Z6172 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3684,(R (R (R Z6906 u70 70) u82 82) u94 94),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4006 u96 96),(R Z7122 u94 94),(R u65 Z32 65)⟩,⟨(R Z1151 u24 24),(R Z4859 u100 100),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u106 Z2115 106),(R (R Z5711 u96 96) u100 100),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z3097 u44 44),(R Z6480 u110 110),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z305 15),Z4170,(R (R (R Z7274 u40 40) u82 82) u110 110),(R u15 Z305 15)⟩,⟨Z1370,(R Z5025 u76 76),Z1370,Z1370⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5816,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3257 127),(R Z6692 u110 110),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4464,(R (R Z7473 u40 40) u85 85),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5166,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u20 Z2654 20),(R Z6054 u70 70),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3495,Z6819,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z748 79),Z4644,(R Z7731 u94 94),(R u79 Z748 79)⟩,⟨Z1896,(R Z5540 u96 96),Z1896,Z1896⟩,⟨(R u88 Z2892 88),(R Z6203 u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3738,(R Z6931 u70 70),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z4048,(R Z7176 u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1260,(R Z4916 u76 76),Z1260,Z1260⟩,⟨(R Z2210 u44 44),(R Z5730 u96 96),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3119,(R Z6524 u94 94),Z3119,Z3119⟩⟩,⟨⟨Z354,(R Z4328 u96 96),(R Z7332 u94 94),Z354⟩,⟨(R u20 Z1399 20),Z5088,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u49 Z2514 49),Z5922,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3291 127),(R Z6730 u70 70),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4514 u96 96) u100 100),(R Z7619 u110 110),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5420 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2700,(R Z6079 u70 70),Z2700,Z2700⟩,⟨Z3578,Z6840,Z3578,Z3578⟩⟩,⟨⟨(R u15 Z767 15),Z4708,Z7767,(R u15 Z767 15)⟩,⟨Z1942,Z5575,Z1942,Z1942⟩,⟨(R u113 Z2953 113),Z6242,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3765,(R (R Z6994 u40 40) u70 70),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4090 u76 76),(R (R Z7220 u40 40) u82 82),(R u65 Z130 65)⟩,⟨Z1292,(R Z4976 u76 76),Z1292,Z1292⟩,⟨Z2318,(R Z5755 u100 100),Z2318,Z2318⟩,⟨Z3177,Z6568,Z3177,Z3177⟩⟩,⟨⟨(R u1 Z423 1),Z4368,(R Z7358 u110 110),(R u1 Z423 1)⟩,⟨Z1424,Z5118,Z1424,Z1424⟩,⟨(R u113 Z2537 113),Z5984,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3372,(R Z6751 u82 82),Z3372,Z3372⟩⟩,⟨⟨Z685,(R Z4550 u96 96),(R Z7653 u40 40),Z685⟩,⟨Z1774,(R Z5464 u100 100),Z1774,Z1774⟩,⟨(R u118 (R u86 Z2794 86) 118),(R Z6128 u94 94),(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩,⟨Z3639,(R (R Z6865 u40 40) u110 110),Z3639,Z3639⟩⟩,⟨⟨(R u20 Z922 20),(R (R Z4740 u76 76) u96 96),(R Z7820 u40 40),(R u20 Z922 20)⟩,⟨Z2009,(R Z5606 u96 96),Z2009,Z2009⟩,⟨Z2998,(R (R Z6307 u85 85) u94 94),Z2998,Z2998⟩,⟨Z3849,(R (R Z7031 u70 70) u110 110),Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3886,Z7106,(R u65 Z20 65)⟩,⟨(R u20 Z990 20),Z4822,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z2079 u100 100),Z5674,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u127 Z3057 127),(R Z6451 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4144,(R Z7249 u82 82),(R u65 Z233 65)⟩,⟨Z1330,(R (R Z5010 u76 76) u96 96),Z1330,Z1330⟩,⟨Z2368,Z5792,Z2368,Z2368⟩,⟨(R u63 Z3242 63),(R (R Z6639 u40 40) u110 110),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4426 u96 96),(R Z7445 u85 85),(R u106 Z495 106)⟩,⟨Z1506,(R Z5152 u100 100),Z1506,Z1506⟩,⟨(R u49 Z2610 49),Z6027,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3452,(R Z6781 u85 85),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z731 15),Z4610,(R Z7696 u94 94),(R u15 Z731 15)⟩,⟨Z1834,Z5523,Z1834,Z1834⟩,⟨(R u127 Z2850 127),(R Z6184 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3699,(R (R Z6911 u70 70) u82 82),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4014,Z7128,(R u1 Z37 1)⟩,⟨(R u88 Z1162 88),(R Z4867 u100 100),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R Z5715 u96 96) u100 100),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3106,(R Z6494 u94 94),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z317 15),Z4178,(R Z7280 u82 82),(R u15 Z317 15)⟩,⟨Z1381,(R Z5030 u76 76),Z1381,Z1381⟩,⟨Z2470,Z5853,Z2470,Z2470⟩,⟨(R u127 Z3263 127),(R Z6713 u70 70),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4472 u96 96),Z7577,(R u79 Z557 79)⟩,⟨(R Z1627 u24 24),Z5178,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u20 Z2665 20),(R (R Z6059 u70 70) u94 94),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3521,(R Z6825 u110 110),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z753 79),Z4680,Z7740,(R u79 Z753 79)⟩,⟨Z1906,(R Z5546 u100 100),Z1906,Z1906⟩,⟨(R u118 (R u88 Z2901 88) 118),(R (R Z6208 u40 40) u82 82),(R u118 (R u88 Z2901 88) 118),(R u118 (R u88 Z2901 88) 118)⟩,⟨Z3745,(R Z6972 u70 70),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4064 u76 76),(R (R Z7181 u40 40) u82 82),(R u1 Z100 1)⟩,⟨Z1267,(R Z4920 u76 76),Z1267,Z1267⟩,⟨(R u108 Z2223 108),(R Z5741 u96 96),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3138 63),Z6540,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4338,Z7340,(R (R Z378 u24 24) u40 40)⟩,⟨(R u20 Z1403 20),Z5098,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u113 Z2525 113),(R Z5956 u70 70),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3296 127),Z6735,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4522 u96 96),(R Z7633 u94 94),(R u79 Z647 79)⟩,⟨(R Z1733 u42 42),Z5429,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R Z2724 u54 54),(R (R Z6088 u70 70) u110 110),(R Z2724 u54 54),(R Z2724 u54 54)⟩,⟨Z3602,Z6847,Z3602,Z3602⟩⟩,⟨⟨(R u79 Z793 79),Z4716,(R Z7781 u40 40),(R u79 Z793 79)⟩,⟨(R u118 Z1956 118),Z5581,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2961,Z6254,Z2961,Z2961⟩,⟨Z3808,(R Z7000 u70 70),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4104 u76 76),(R (R Z7227 u82 82) u94 94),(R u20 Z158 20)⟩,⟨Z1296,(R (R Z4981 u76 76) u100 100),Z1296,Z1296⟩,⟨Z2339,(R Z5759 u100 100),Z2339,Z2339⟩,⟨Z3196,(R Z6587 u110 110),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z437 65),(R Z4384 u100 100),(R Z7373 u110 110),(R u65 Z437 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5129,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u49 Z2543 49),Z5991,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3380,(R Z6755 u82 82),Z3380,Z3380⟩⟩,⟨⟨Z690,(R Z4558 u100 100),(R Z7663 u110 110),Z690⟩,⟨Z1786,Z5477,Z1786,Z1786⟩,⟨(R u118 (R u86 Z2799 86) 118),Z6136,(R u118 (R u86 Z2799 86) 118),(R u118 (R u86 Z2799 86) 118)⟩,⟨Z3652,Z6871,Z3652,Z3652⟩⟩,⟨⟨Z962,(R Z4746 u76 76),(R Z7831 u40 40),Z962⟩,⟨Z2025,(R Z5616 u100 100),Z2025,Z2025⟩,⟨Z3004,(R (R Z6323 u40 40) u85 85),Z3004,Z3004⟩,⟨Z3861,(R Z7040 u82 82),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3976 u76 76),(R Z7111 u40 40),(R u65 Z24 65)⟩,⟨Z1038,(R Z4838 u96 96),Z1038,Z1038⟩,⟨Z2083,Z5679,Z2083,Z2083⟩,⟨Z3071,Z6456,Z3071,Z3071⟩⟩,⟨⟨Z262,(R Z4152 u100 100),(R Z7256 u82 82),Z262⟩,⟨(R Z1338 u82 82),(R (R Z5016 u76 76) u100 100),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R Z2373 u42 42),Z5804,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u127 Z3249 127),(R Z6644 u40 40),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u106 Z505 106),Z4436,(R Z7450 u85 85),(R u106 Z505 106)⟩,⟨Z1513,(R Z5156 u100 100),Z1513,Z1513⟩,⟨(R u113 Z2624 113),(R Z6032 u70 70),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3458,(R Z6785 u85 85),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z739 15),Z4620,(R Z7709 u94 94),(R u15 Z739 15)⟩,⟨Z1871,Z5531,Z1871,Z1871⟩,⟨(R (R Z2880 u40 40) u54 54),(R (R Z6190 u82 82) u94 94),(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩,⟨Z3716,(R (R Z6917 u70 70) u85 85),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4028,Z7142,(R u1 Z41 1)⟩,⟨(R u88 Z1218 88),Z4894,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5720 u96 96),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3110,(R Z6503 u94 94),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z331 79),Z4186,(R Z7291 u82 82),(R u79 Z331 79)⟩,⟨Z1390,(R Z5047 u76 76),Z1390,Z1390⟩,⟨(R Z2478 u40 40),Z5865,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3267 63),(R (R Z6720 u70 70) u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z586,Z4482,(R Z7585 u94 94),Z586⟩,⟨(R Z1631 u24 24),Z5184,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2678,(R Z6064 u70 70),Z2678,Z2678⟩,⟨Z3536,(R Z6830 u94 94),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z759 15),Z4690,Z7745,(R u15 Z759 15)⟩,⟨Z1919,(R Z5550 u100 100),Z1919,Z1919⟩,⟨(R u49 Z2920 49),(R Z6222 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3756,(R Z6979 u70 70),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4072 u76 76),(R Z7187 u82 82),(R u65 Z115 65)⟩,⟨Z1283,(R Z4965 u76 76),Z1283,Z1283⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z5746 u96 96),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u127 Z3153 127),Z6548,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u88 Z396 88),Z4350,(R (R Z7346 u40 40) u94 94),(R u88 Z396 88)⟩,⟨Z1407,(R Z5105 u100 100),Z1407,Z1407⟩,⟨(R u113 Z2529 113),Z5960,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3318,Z6739,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z658 79),(R Z4534 u96 96),(R Z7640 u94 94),(R u79 Z658 79)⟩,⟨(R Z1737 u42 42),Z5445,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2738 113),(R Z6100 u70 70),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3616,(R Z6852 u110 110),Z3616,Z3616⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4724,Z7795,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1989,Z5585,Z1989,Z1989⟩,⟨(R Z2986 u42 42),Z6270,(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3828,(R (R Z7009 u40 40) u70 70),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4112 u76 76),(R (R Z7231 u40 40) u82 82),(R (R Z188 u76 76) u84 84)⟩,⟨Z1300,(R Z4989 u76 76),Z1300,Z1300⟩,⟨(R Z2344 u110 110),(R Z5774 u100 100),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z3201 u54 54),Z6592,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u65 Z447 65),Z4400,(R Z7394 u110 110),(R u65 Z447 65)⟩,⟨Z1464,Z5136,Z1464,Z1464⟩,⟨(R u49 Z2550 49),Z6000,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3397,(R (R Z6760 u82 82) u110 110),Z3397,Z3397⟩⟩,⟨⟨Z694,(R Z4576 u100 100),(R Z7670 u40 40),Z694⟩,⟨Z1791,Z5499,Z1791,Z1791⟩,⟨(R u63 Z2811 63),(R Z6144 u40 40),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3665,(R (R Z6884 u70 70) u82 82),Z3665,Z3665⟩⟩,⟨⟨(R Z966 u84 84),(R Z4750 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2058,Z5643,Z2058,Z2058⟩,⟨(R u106 Z3010 106),(R Z6338 u85 85),(R u106 Z3010 106),(R u106 Z3010 106)⟩,⟨Z3866,(R (R Z7046 u40 40) u82 82),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3877,Z7056,(R u1 Z5 1)⟩,⟨(R u20 Z974 20),Z4759,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2066,(R Z5660 u96 96),Z2066,Z2066⟩,⟨(R u63 Z3025 63),Z6410,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z4130,(R (R Z7238 u82 82) u94 94),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1305,(R Z5001 u76 76),Z1305,Z1305⟩,⟨Z2352,(R Z5782 u100 100),Z2352,Z2352⟩,⟨(R u63 Z3232 63),(R Z6615 u110 110),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z471,Z4412,(R (R Z7430 u85 85) u110 110),Z471⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z5143 u96 96),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6013 u110 110),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3420,Z6769,Z3420,Z3420⟩⟩,⟨⟨(R (R (R Z721 u70 70) u94 94) u110 110),(R Z4588 u100 100),Z7686,(R (R (R Z721 u70 70) u94 94) u110 110)⟩,⟨(R Z1813 u100 100),Z5512,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 Z2826 63),Z6160,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3680,(R Z6898 u70 70),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3996,(R Z7119 u94 94),(R u65 Z29 65)⟩,⟨Z1141,(R Z4856 u96 96),Z1141,Z1141⟩,⟨(R Z2107 u42 42),Z5707,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z3094 u44 44),(R Z6468 u40 40),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z272 u22 22),Z4166,(R Z7269 u82 82),(R Z272 u22 22)⟩,⟨Z1364,(R Z5021 u76 76),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5813,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3254 127),Z6664,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4456,(R Z7467 u85 85),(R u15 Z525 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5162,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2636 113),(R Z6040 u70 70),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3488,Z6815,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z745 79),Z4636,(R Z7720 u94 94),(R u79 Z745 79)⟩,⟨Z1892,(R Z5537 u96 96),Z1892,Z1892⟩,⟨(R (R (R Z2885 u24 24) u40 40) u54 54),(R Z6196 u82 82),(R (R (R Z2885 u24 24) u40 40) u54 54),(R (R (R Z2885 u24 24) u40 40) u54 54)⟩,⟨Z3733,(R Z6924 u70 70),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4040,(R Z7167 u110 110),(R u65 Z63 65)⟩,⟨Z1247,(R (R Z4910 u76 76) u96 96),Z1247,Z1247⟩,⟨Z2203,(R Z5726 u96 96),Z2203,Z2203⟩,⟨Z3115,(R (R Z6519 u94 94) u110 110),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z344 79),Z4320,(R (R Z7303 u85 85) u110 110),(R u79 Z344 79)⟩,⟨(R u20 Z1396 20),(R Z5054 u76 76),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u49 Z2509 49),(R Z5879 u70 70),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3272 63),(R Z6725 u70 70),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z591 u44 44),Z4502,Z7594,(R Z591 u44 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5191,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2697 u84 84) u100 100),(R (R Z6075 u40 40) u70 70),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3557,(R Z6836 u94 94),Z3557,Z3557⟩⟩,⟨⟨(R u15 Z764 15),Z4700,Z7756,(R u15 Z764 15)⟩,⟨Z1929,Z5558,Z1929,Z1929⟩,⟨(R u113 Z2943 113),(R Z6232 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3762,(R (R Z6989 u70 70) u94 94),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4084 u76 76) u100 100),(R (R (R Z7198 u82 82) u85 85) u110 110),(R u65 Z127 65)⟩,⟨Z1289,(R Z4970 u76 76),Z1289,Z1289⟩,⟨Z2300,(R Z5751 u96 96),Z2300,Z2300⟩,⟨(R u127 Z3165 127),Z6559,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4362,Z7353,(R u1 Z414 1)⟩,⟨(R u20 Z1412 20),Z5112,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u113 Z2534 113),Z5978,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3325,Z6747,Z3325,Z3325⟩⟩,⟨⟨Z676,(R Z4544 u96 96),(R Z7648 u110 110),Z676⟩,⟨Z1765,(R Z5461 u96 96),Z1765,Z1765⟩,⟨(R u118 (R u86 Z2789 86) 118),Z6120,(R u118 (R u86 Z2789 86) 118),(R u118 (R u86 Z2789 86) 118)⟩,⟨Z3632,Z6860,Z3632,Z3632⟩⟩,⟨⟨(R u20 Z879 20),(R Z4733 u76 76),(R Z7812 u110 110),(R u20 Z879 20)⟩,⟨Z2004,(R Z5602 u96 96),Z2004,Z2004⟩,⟨Z2992,Z6290,Z2992,Z2992⟩,⟨Z3842,(R (R Z7019 u40 40) u70 70),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3881,(R Z7074 u85 85),(R u1 Z12 1)⟩,⟨(R u20 Z984 20),(R Z4815 u96 96),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2076,(R Z5668 u100 100),Z2076,Z2076⟩,⟨(R u127 Z3050 127),Z6438,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z206 1),Z4138,(R (R Z7245 u82 82) u94 94),(R u1 Z206 1)⟩,⟨Z1317,(R (R Z5006 u76 76) u96 96),Z1317,Z1317⟩,⟨Z2362,(R Z5786 u100 100),Z2362,Z2362⟩,⟨(R u63 Z3237 63),Z6628,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z485 u42 42),Z4416,(R (R Z7441 u85 85) u94 94),(R Z485 u42 42)⟩,⟨Z1501,(R Z5147 u96 96),Z1501,Z1501⟩,⟨(R u49 Z2596 49),Z6019,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3437,Z6773,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z727 15),Z4600,(R Z7691 u94 94),(R u15 Z727 15)⟩,⟨Z1821,Z5519,Z1821,Z1821⟩,⟨(R u127 Z2841 127),(R (R Z6174 u82 82) u85 85),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3686,(R (R Z6907 u70 70) u82 82),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4008 u96 96),(R (R Z7124 u94 94) u110 110),(R u65 Z34 65)⟩,⟨(R Z1153 u24 24),(R Z4864 u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2135,(R (R Z5712 u96 96) u100 100),Z2135,Z2135⟩,⟨(R u108 Z3100 108),Z6482,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u15 Z308 15),Z4172,(R (R Z7275 u40 40) u82 82),(R u15 Z308 15)⟩,⟨Z1371,(R Z5026 u76 76),Z1371,Z1371⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5824,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3258 127),(R Z6700 u110 110),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4466,(R Z7567 u94 94),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5167,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u20 Z2660 20),(R Z6055 u70 70),(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3496,Z6820,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z749 79),Z4646,Z7733,(R u79 Z749 79)⟩,⟨Z1897,(R Z5541 u96 96),Z1897,Z1897⟩,⟨(R u118 Z2897 118),(R Z6204 u82 82),(R u118 Z2897 118),(R u118 Z2897 118)⟩,⟨Z3739,(R (R (R Z6935 u70 70) u85 85) u94 94),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z88,(R Z4050 u76 76),(R (R Z7177 u82 82) u94 94),Z88⟩,⟨Z1262,(R Z4917 u76 76),Z1262,Z1262⟩,⟨(R Z2212 u44 44),(R Z5731 u96 96),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3124,Z6534,Z3124,Z3124⟩⟩,⟨⟨Z364,(R Z4330 u100 100),Z7333,Z364⟩,⟨Z1400,(R Z5091 u96 96),Z1400,Z1400⟩,⟨(R u49 Z2518 49),Z5942,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3292 127),(R Z6731 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4516 u96 96) u100 100),(R Z7627 u110 110),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5422,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2712 49),(R Z6080 u70 70),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3579,(R Z6841 u40 40),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z768 15),Z4710,(R Z7772 u110 110),(R u15 Z768 15)⟩,⟨(R (R Z1945 u40 40) u54 54),Z5577,(R (R Z1945 u40 40) u54 54),(R (R Z1945 u40 40) u54 54)⟩,⟨(R u113 Z2955 113),Z6244,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3773,(R Z6995 u70 70),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z139,(R Z4092 u76 76),(R Z7221 u82 82),Z139⟩,⟨Z1293,(R Z4977 u76 76),Z1293,Z1293⟩,⟨Z2319,(R Z5756 u100 100),Z2319,Z2319⟩,⟨Z3183,Z6572,Z3183,Z3183⟩⟩,⟨⟨(R u1 Z424 1),Z4374,Z7359,(R u1 Z424 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z5123,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2538 113),(R Z5986 u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3375,(R Z6752 u82 82),Z3375,Z3375⟩⟩,⟨⟨Z686,(R Z4552 u96 96),Z7657,Z686⟩,⟨Z1782,(R Z5469 u100 100),Z1782,Z1782⟩,⟨(R u118 (R u86 Z2795 86) 118),Z6130,(R u118 (R u86 Z2795 86) 118),(R u118 (R u86 Z2795 86) 118)⟩,⟨Z3641,(R Z6866 u40 40),Z3641,Z3641⟩⟩,⟨⟨(R u20 Z923 20),(R (R Z4741 u76 76) u100 100),(R Z7822 u40 40),(R u20 Z923 20)⟩,⟨Z2010,(R Z5607 u96 96),Z2010,Z2010⟩,⟨(R u106 Z3001 106),(R Z6310 u85 85),(R u106 Z3001 106),(R u106 Z3001 106)⟩,⟨Z3854,(R (R Z7033 u70 70) u110 110),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3939,(R Z7107 u94 94),(R u65 Z21 65)⟩,⟨(R (R u20 Z995 20) u24 24),Z4823,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z2080,Z5676,Z2080,Z2080⟩,⟨(R u127 Z3061 127),(R Z6452 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4146 u96 96),(R (R Z7250 u40 40) u82 82),(R u65 Z238 65)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z5011 u76 76) u96 96),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R Z2369 u42 42),Z5793,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u63 Z3244 63),(R (R Z6640 u40 40) u110 110),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z502,(R Z4428 u96 96),(R (R Z7446 u40 40) u85 85),Z502⟩,⟨Z1507,(R Z5153 u100 100),Z1507,Z1507⟩,⟨(R u113 Z2621 113),Z6028,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3454,(R (R Z6782 u85 85) u94 94),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z732 15),Z4614,(R (R Z7698 u40 40) u94 94),(R u15 Z732 15)⟩,⟨(R Z1842 u44 44),Z5528,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u127 Z2852 127),(R Z6186 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3701,(R (R (R Z6913 u70 70) u82 82) u110 110),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4016,(R Z7130 u40 40),(R u1 Z38 1)⟩,⟨(R Z1181 u85 85),Z4870,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R u106 Z2170 106),(R (R Z5716 u96 96) u100 100),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u108 Z3107 108),(R Z6495 u94 94),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z318 15),Z4180,(R Z7282 u82 82),(R u15 Z318 15)⟩,⟨Z1382,(R Z5031 u76 76),Z1382,Z1382⟩,⟨(R (R Z2475 u40 40) u44 44),Z5857,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3264,(R (R Z6714 u70 70) u82 82),Z3264,Z3264⟩⟩,⟨⟨(R Z562 u76 76),(R Z4474 u100 100),(R Z7578 u94 94),(R Z562 u76 76)⟩,⟨(R Z1628 u24 24),Z5179,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u20 Z2666 20),(R (R Z6060 u70 70) u94 94),(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3522,Z6826,Z3522,Z3522⟩⟩,⟨⟨(R u79 Z754 79),Z4682,(R Z7741 u40 40),(R u79 Z754 79)⟩,⟨Z1911,(R Z5547 u100 100),Z1911,Z1911⟩,⟨(R u88 Z2903 88),(R Z6212 u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3746,(R Z6974 u70 70),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4066 u76 76),(R Z7182 u82 82),(R u1 Z101 1)⟩,⟨Z1268,(R (R Z4955 u76 76) u96 96),Z1268,Z1268⟩,⟨(R u108 Z2224 108),(R Z5742 u96 96),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3140 63),(R Z6543 u40 40),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4340,Z7342,(R (R Z379 u24 24) u40 40)⟩,⟨Z1404,Z5102,Z1404,Z1404⟩,⟨(R u113 Z2526 113),Z5957,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3298 127),Z6736,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4524 u96 96),(R Z7634 u94 94),(R u79 Z648 79)⟩,⟨(R Z1734 u42 42),Z5430,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6091 u70 70),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3613,Z6848,Z3613,Z3613⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z4718,Z7784,(R (R Z810 u76 76) u96 96)⟩,⟨(R u118 Z1962 118),Z5582,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2965,Z6256,Z2965,Z2965⟩,⟨Z3823,(R Z7001 u70 70),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z159,(R Z4106 u76 76),(R Z7228 u82 82),Z159⟩,⟨Z1297,(R Z4982 u76 76),Z1297,Z1297⟩,⟨Z2341,(R Z5760 u100 100),Z2341,Z2341⟩,⟨(R Z3198 u54 54),(R Z6588 u110 110),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u65 Z440 65),Z4386,Z7374,(R u65 Z440 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z5132,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u49 Z2544 49),Z5992,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3392,(R Z6756 u82 82),Z3392,Z3392⟩⟩,⟨⟨Z691,(R Z4560 u100 100),Z7664,Z691⟩,⟨Z1787,Z5478,Z1787,Z1787⟩,⟨(R u118 Z2800 118),Z6139,(R u118 Z2800 118),(R u118 Z2800 118)⟩,⟨Z3654,(R Z6878 u110 110),Z3654,Z3654⟩⟩,⟨⟨Z963,(R Z4747 u76 76),(R Z7837 u110 110),Z963⟩,⟨Z2027,Z5619,Z2027,Z2027⟩,⟨(R u106 Z3005 106),(R Z6328 u85 85),(R u106 Z3005 106),(R u106 Z3005 106)⟩,⟨Z3862,(R Z7041 u82 82),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3978,(R Z7114 u110 110),(R u65 Z25 65)⟩,⟨(R Z1044 u22 22),Z4848,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2095,Z5698,Z2095,Z2095⟩,⟨Z3073,Z6460,Z3073,Z3073⟩⟩,⟨⟨(R Z268 u22 22),Z4154,(R (R Z7258 u40 40) u82 82),(R Z268 u22 22)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z5017 u76 76) u100 100),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R Z2374 u42 42),Z5806,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R u127 Z3250 127),(R Z6651 u40 40),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z506 u76 76),Z4440,(R Z7458 u85 85),(R Z506 u76 76)⟩,⟨Z1516,Z5157,Z1516,Z1516⟩,⟨(R u113 Z2632 113),(R (R Z6034 u70 70) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3460,(R (R Z6786 u40 40) u85 85),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z741 15),Z4628,(R (R Z7712 u40 40) u94 94),(R u15 Z741 15)⟩,⟨Z1873,(R (R Z5532 u96 96) u100 100),Z1873,Z1873⟩,⟨(R (R Z2881 u24 24) u54 54),(R (R Z6191 u82 82) u94 94),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩,⟨Z3719,(R Z6919 u70 70),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4032,Z7151,(R u1 Z42 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z4906 u76 76),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z5721 u96 96),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u108 Z3111 108),(R (R Z6506 u40 40) u94 94),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z334 79),Z4188,(R Z7295 u85 85),(R u79 Z334 79)⟩,⟨Z1392,(R Z5050 u76 76),Z1392,Z1392⟩,⟨(R (R Z2479 u40 40) u44 44),Z5867,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3268 63),(R Z6721 u70 70),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4492,(R Z7587 u94 94),(R Z587 u44 44)⟩,⟨Z1659,Z5186,Z1659,Z1659⟩,⟨Z2684,(R Z6067 u70 70),Z2684,Z2684⟩,⟨Z3539,(R Z6831 u94 94),Z3539,Z3539⟩⟩,⟨⟨(R u15 Z760 15),Z4692,(R (R Z7750 u40 40) u110 110),(R u15 Z760 15)⟩,⟨Z1920,Z5554,Z1920,Z1920⟩,⟨(R u49 Z2921 49),(R Z6223 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3758,(R Z6981 u70 70),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4076 u76 76),(R (R Z7190 u82 82) u85 85),(R u65 Z116 65)⟩,⟨Z1285,(R Z4966 u76 76),Z1285,Z1285⟩,⟨(R u108 Z2274 108),(R Z5747 u96 96),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3154 127),(R Z6554 u110 110),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u88 Z398 88),Z4354,(R Z7347 u94 94),(R u88 Z398 88)⟩,⟨(R u20 Z1408 20),Z5106,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u113 Z2530 113),(R Z5962 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3320,Z6740,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z659 79),(R Z4536 u96 96),(R Z7642 u94 94),(R u79 Z659 79)⟩,⟨(R u106 Z1755 106),(R (R Z5454 u96 96) u100 100),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2743 113),(R Z6104 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3617,Z6853,Z3617,Z3617⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4726,(R (R Z7799 u40 40) u110 110),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1990,Z5586,Z1990,Z1990⟩,⟨(R Z2988 u42 42),Z6272,(R Z2988 u42 42),(R Z2988 u42 42)⟩,⟨Z3829,(R Z7010 u70 70),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4114 u76 76),(R Z7232 u82 82),(R (R Z189 u76 76) u100 100)⟩,⟨Z1301,(R Z4990 u76 76),Z1301,Z1301⟩,⟨(R Z2345 u110 110),(R Z5775 u100 100),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3203 u54 54),Z6600,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u65 Z449 65),Z4404,(R (R Z7412 u85 85) u94 94),(R u65 Z449 65)⟩,⟨Z1465,Z5137,Z1465,Z1465⟩,⟨(R u49 Z2551 49),(R Z6002 u40 40),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3399,(R Z6761 u82 82),Z3399,Z3399⟩⟩,⟨⟨Z695,(R Z4578 u100 100),(R Z7672 u40 40),Z695⟩,⟨Z1808,Z5504,Z1808,Z1808⟩,⟨(R u63 Z2814 63),Z6148,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3666,(R Z6885 u70 70),Z3666,Z3666⟩⟩,⟨⟨(R Z967 u84 84),Z4754,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2059,Z5647,Z2059,Z2059⟩,⟨(R u106 Z3011 106),(R Z6340 u85 85),(R u106 Z3011 106),(R u106 Z3011 106)⟩,⟨Z3873,(R Z7047 u82 82),Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3878,(R Z7057 u94 94),(R u1 Z6 1)⟩,⟨(R u20 Z978 20),Z4764,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2070,(R Z5661 u96 96),Z2070,Z2070⟩,⟨(R u63 Z3037 63),Z6412,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z194,Z4132,(R (R Z7240 u82 82) u94 94),Z194⟩,⟨Z1306,(R (R (R Z5002 u76 76) u96 96) u100 100),Z1306,Z1306⟩,⟨Z2356,(R Z5783 u100 100),Z2356,Z2356⟩,⟨(R u63 Z3233 63),(R Z6616 u110 110),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z482 u42 42),Z4413,(R Z7431 u85 85),(R Z482 u42 42)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5144 u96 96),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z6015 u110 110),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3432,Z6770,Z3432,Z3432⟩⟩,⟨⟨(R (R (R Z722 u70 70) u94 94) u110 110),Z4590,(R Z7688 u94 94),(R (R (R Z722 u70 70) u94 94) u110 110)⟩,⟨(R Z1814 u100 100),Z5516,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2834 127),Z6168,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3682,(R (R Z6901 u70 70) u82 82),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4000,(R Z7120 u94 94),(R u65 Z30 65)⟩,⟨Z1142,(R Z4857 u96 96),Z1142,Z1142⟩,⟨(R Z2108 u42 42),(R (R Z5708 u96 96) u100 100),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z3095 u44 44),Z6472,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z273 u22 22),Z4168,(R Z7271 u82 82),(R Z273 u22 22)⟩,⟨Z1366,(R Z5023 u76 76),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5814,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3255 127),Z6672,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4458,(R (R (R Z7470 u40 40) u85 85) u110 110),(R u15 Z530 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5163,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2645,(R (R Z6043 u70 70) u85 85),Z2645,Z2645⟩,⟨Z3491,Z6817,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z746 79),Z4638,(R (R Z7727 u94 94) u110 110),(R u79 Z746 79)⟩,⟨Z1893,(R Z5538 u96 96),Z1893,Z1893⟩,⟨(R u118 Z2886 118),(R Z6198 u82 82),(R u118 Z2886 118),(R u118 Z2886 118)⟩,⟨Z3735,(R (R Z6928 u70 70) u110 110),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4044,Z7171,(R u65 Z65 65)⟩,⟨Z1257,(R (R Z4911 u76 76) u100 100),Z1257,Z1257⟩,⟨Z2204,(R Z5728 u96 96),Z2204,Z2204⟩,⟨(R u108 Z3116 108),(R (R Z6520 u94 94) u110 110),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z346 79),Z4322,(R Z7321 u94 94),(R u79 Z346 79)⟩,⟨Z1397,(R Z5055 u76 76),Z1397,Z1397⟩,⟨(R u49 Z2510 49),Z5882,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3273 63),(R (R Z6727 u70 70) u110 110),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z618,Z4508,(R Z7601 u110 110),Z618⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5192,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2698 u84 84) u100 100),(R (R Z6076 u40 40) u70 70),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3559,(R Z6838 u94 94),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z765 15),Z4704,(R Z7763 u110 110),(R u15 Z765 15)⟩,⟨Z1931,Z5562,Z1931,Z1931⟩,⟨(R u113 Z2947 113),(R Z6234 u85 85),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3763,(R (R Z6991 u70 70) u94 94),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4086 u76 76),(R Z7215 u82 82),(R u65 Z128 65)⟩,⟨Z1290,(R Z4974 u76 76),Z1290,Z1290⟩,⟨Z2303,(R Z5752 u96 96),Z2303,Z2303⟩,⟨(R u127 Z3166 127),Z6560,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4364,Z7354,(R u1 Z415 1)⟩,⟨Z1413,Z5113,Z1413,Z1413⟩,⟨(R u113 Z2535 113),Z5980,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3326,(R Z6748 u82 82),Z3326,Z3326⟩⟩,⟨⟨Z678,(R Z4546 u96 96),Z7649,Z678⟩,⟨Z1770,(R Z5462 u96 96),Z1770,Z1770⟩,⟨(R u118 (R u86 Z2792 86) 118),Z6124,(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩,⟨Z3633,Z6862,Z3633,Z3633⟩⟩,⟨⟨(R Z889 u22 22),(R Z4737 u76 76),Z7816,(R Z889 u22 22)⟩,⟨Z2006,(R Z5604 u96 96),Z2006,Z2006⟩,⟨(R u106 Z2994 106),Z6292,(R u106 Z2994 106),(R u106 Z2994 106)⟩,⟨Z3847,(R (R Z7021 u40 40) u70 70),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3883,(R Z7096 u94 94),(R u1 Z18 1)⟩,⟨(R u20 Z985 20),(R Z4816 u100 100),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R Z2077 u100 100),(R Z5669 u100 100),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u127 Z3051 127),Z6440,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z207 1),Z4140,(R (R Z7247 u82 82) u94 94),(R u1 Z207 1)⟩,⟨Z1318,(R (R Z5008 u76 76) u96 96),Z1318,Z1318⟩,⟨Z2363,(R Z5787 u100 100),Z2363,Z2363⟩,⟨(R u63 Z3238 63),(R Z6631 u40 40),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z491,Z4418,(R (R Z7443 u85 85) u94 94),Z491⟩,⟨Z1503,(R Z5148 u100 100),Z1503,Z1503⟩,⟨(R u49 Z2597 49),Z6020,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3439,(R Z6775 u110 110),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z728 15),Z4606,(R (R Z7693 u94 94) u110 110),(R u15 Z728 15)⟩,⟨Z1822,(R Z5521 u96 96),Z1822,Z1822⟩,⟨(R u127 Z2846 127),(R (R Z6175 u82 82) u85 85),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3688,(R (R Z6909 u70 70) u82 82),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z35,(R Z4010 u100 100),(R Z7125 u94 94),Z35⟩,⟨(R Z1154 u24 24),(R Z4865 u100 100),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R (R Z5713 u96 96) u100 100),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3101,Z6491,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z309 15),Z4174,(R (R Z7277 u40 40) u82 82),(R u15 Z309 15)⟩,⟨Z1375,(R Z5027 u76 76),Z1375,Z1375⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5825,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3259 127),Z6707,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4468,(R Z7571 u40 40),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5168,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2661,(R Z6056 u70 70),Z2661,Z2661⟩,⟨Z3510,(R Z6822 u40 40),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z750 79),Z4648,(R Z7734 u40 40),(R u79 Z750 79)⟩,⟨Z1899,(R Z5542 u100 100),Z1899,Z1899⟩,⟨(R u118 (R u88 Z2898 88) 118),(R (R Z6206 u40 40) u82 82),(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩,⟨Z3741,(R (R Z6960 u70 70) u94 94),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4052 u76 76),(R Z7178 u82 82),(R u1 Z91 1)⟩,⟨Z1264,(R Z4918 u76 76),Z1264,Z1264⟩,⟨(R Z2214 u44 44),(R Z5739 u96 96),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3127 63),Z6536,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4332 u100 100),(R Z7336 u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1401,Z5093,Z1401,Z1401⟩,⟨(R u49 Z2520 49),(R Z5954 u70 70),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3293 127),Z6732,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4518 u96 96),(R Z7629 u110 110),(R u79 Z645 79)⟩,⟨Z1712,Z5426,Z1712,Z1712⟩,⟨(R u49 Z2717 49),(R (R Z6086 u70 70) u110 110),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3589,(R Z6844 u110 110),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z786 79),Z4712,Z7773,(R u79 Z786 79)⟩,⟨Z1951,Z5578,Z1951,Z1951⟩,⟨(R u113 Z2956 113),Z6246,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3774,(R (R Z6997 u70 70) u110 110),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z141,(R Z4098 u76 76),(R (R Z7223 u82 82) u110 110),Z141⟩,⟨Z1294,(R Z4978 u76 76),Z1294,Z1294⟩,⟨Z2321,(R Z5757 u100 100),Z2321,Z2321⟩,⟨Z3189,(R Z6576 u40 40),Z3189,Z3189⟩⟩,⟨⟨(R u1 Z426 1),(R Z4378 u96 96),Z7367,(R u1 Z426 1)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5127 u96 96),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u113 Z2540 113),(R Z5988 u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3376,(R (R Z6753 u82 82) u94 94),Z3376,Z3376⟩⟩,⟨⟨Z688,(R Z4554 u100 100),Z7659,Z688⟩,⟨Z1783,(R Z5472 u100 100),Z1783,Z1783⟩,⟨(R u118 (R u86 Z2797 86) 118),Z6132,(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩,⟨Z3642,(R Z6868 u40 40),Z3642,Z3642⟩⟩,⟨⟨Z960,(R Z4742 u76 76),(R (R Z7827 u40 40) u110 110),Z960⟩,⟨Z2015,(R Z5611 u100 100),Z2015,Z2015⟩,⟨Z3002,(R Z6311 u85 85),Z3002,Z3002⟩,⟨Z3858,(R Z7035 u70 70),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3942,Z7108,(R u65 Z22 65)⟩,⟨(R (R u20 Z996 20) u24 24),Z4824,(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨(R Z2081 u100 100),Z5677,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u127 Z3062 127),Z6454,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),(R Z4148 u96 96),(R (R Z7253 u82 82) u110 110),(R (R Z244 u70 70) u85 85)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z5012 u76 76) u100 100),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R Z2370 u42 42),Z5802,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u63 Z3247 63),(R Z6642 u40 40),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4432 u100 100),(R Z7447 u85 85),(R u106 Z503 106)⟩,⟨Z1510,(R Z5154 u100 100),Z1510,Z1510⟩,⟨(R u113 Z2622 113),(R Z6030 u70 70),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3455,(R Z6783 u85 85),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z735 15),Z4616,(R Z7702 u94 94),(R u15 Z735 15)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5529,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2855,(R Z6187 u82 82),Z2855,Z2855⟩,⟨Z3703,(R (R Z6914 u70 70) u82 82),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4018,(R Z7133 u110 110),(R u1 Z39 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4872,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u106 Z2171 106),(R Z5717 u96 96),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3108,(R Z6496 u94 94),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z320 15),Z4182,(R (R Z7287 u82 82) u110 110),(R u15 Z320 15)⟩,⟨Z1388,(R Z5032 u76 76),Z1388,Z1388⟩,⟨(R (R Z2476 u40 40) u44 44),Z5858,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3265 63),(R Z6715 u70 70),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z568,(R Z4476 u100 100),(R (R Z7581 u40 40) u94 94),Z568⟩,⟨Z1629,Z5182,Z1629,Z1629⟩,⟨(R u20 Z2667 20),(R Z6062 u70 70),(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3524,Z6828,Z3524,Z3524⟩⟩,⟨⟨(R u79 Z757 79),Z4684,Z7742,(R u79 Z757 79)⟩,⟨Z1912,(R Z5548 u100 100),Z1912,Z1912⟩,⟨(R u88 Z2904 88),(R (R Z6219 u82 82) u110 110),(R u88 Z2904 88),(R u88 Z2904 88)⟩,⟨Z3747,(R (R Z6975 u40 40) u70 70),Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4068 u76 76),(R (R Z7184 u82 82) u110 110),(R u1 Z103 1)⟩,⟨Z1274,(R Z4957 u76 76),Z1274,Z1274⟩,⟨Z2241,(R Z5743 u96 96),Z2241,Z2241⟩,⟨(R u127 Z3151 127),(R Z6544 u40 40),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u88 Z385 88),Z4346,(R Z7343 u94 94),(R u88 Z385 88)⟩,⟨(R u20 Z1405 20),Z5103,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u113 Z2527 113),Z5958,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R Z3316 u96 96),(R Z6737 u94 94),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4530 u96 96),(R (R Z7636 u40 40) u94 94),(R u79 Z656 79)⟩,⟨Z1735,(R Z5432 u96 96),Z1735,Z1735⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6092 u70 70),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3614,(R Z6849 u40 40),Z3614,Z3614⟩⟩,⟨⟨Z811,Z4720,(R Z7791 u110 110),Z811⟩,⟨(R (R Z1972 u70 70) u110 110),Z5583,(R (R Z1972 u70 70) u110 110),(R (R Z1972 u70 70) u110 110)⟩,⟨Z2978,Z6264,Z2978,Z2978⟩,⟨Z3826,(R (R Z7005 u70 70) u110 110),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4108 u76 76),(R Z7229 u82 82),(R u20 Z160 20)⟩,⟨Z1298,(R Z4983 u76 76),Z1298,Z1298⟩,⟨(R Z2342 u110 110),(R Z5763 u100 100),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3199 u54 54),Z6590,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u65 Z441 65),Z4388,(R Z7380 u40 40),(R u65 Z441 65)⟩,⟨Z1447,Z5134,Z1447,Z1447⟩,⟨(R u49 Z2545 49),Z5994,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3394,(R (R Z6757 u40 40) u82 82),Z3394,Z3394⟩⟩,⟨⟨Z692,(R Z4568 u100 100),Z7666,Z692⟩,⟨Z1788,Z5480,Z1788,Z1788⟩,⟨Z2806,Z6140,Z2806,Z2806⟩,⟨Z3658,(R Z6880 u110 110),Z3658,Z3658⟩⟩,⟨⟨(R Z964 u84 84),(R Z4748 u76 76),Z7841,(R Z964 u84 84)⟩,⟨Z2028,Z5621,Z2028,Z2028⟩,⟨(R u106 Z3007 106),(R (R Z6335 u85 85) u110 110),(R u106 Z3007 106),(R u106 Z3007 106)⟩,⟨Z3863,(R (R Z7042 u82 82) u94 94),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3980,Z7115,(R u65 Z26 65)⟩,⟨(R Z1046 u22 22),(R (R Z4849 u96 96) u100 100),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2096,Z5702,Z2096,Z2096⟩,⟨Z3082,Z6463,Z3082,Z3082⟩⟩,⟨⟨Z269,Z4156,(R Z7262 u82 82),Z269⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R Z5018 u76 76) u100 100),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2401,Z5807,Z2401,Z2401⟩,⟨(R u127 Z3251 127),(R Z6652 u40 40),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z512,Z4450,(R (R Z7461 u40 40) u85 85),Z512⟩,⟨Z1519,Z5159,Z1519,Z1519⟩,⟨(R u113 Z2633 113),(R (R Z6035 u70 70) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3463,(R (R Z6789 u85 85) u110 110),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z742 79),Z4630,(R (R (R Z7714 u40 40) u94 94) u110 110),(R u79 Z742 79)⟩,⟨Z1879,(R Z5533 u96 96),Z1879,Z1879⟩,⟨(R (R (R Z2882 u24 24) u40 40) u54 54),(R (R Z6192 u82 82) u94 94),(R (R (R Z2882 u24 24) u40 40) u54 54),(R (R (R Z2882 u24 24) u40 40) u54 54)⟩,⟨Z3721,(R Z6920 u70 70),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4034,(R (R Z7154 u40 40) u110 110),(R u1 Z43 1)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z4907 u76 76),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R u106 Z2182 106),(R Z5722 u96 96),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3112,(R (R Z6507 u40 40) u94 94),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z335 79),Z4314,(R (R Z7296 u85 85) u94 94),(R u79 Z335 79)⟩,⟨Z1393,(R Z5051 u76 76),Z1393,Z1393⟩,⟨(R u108 Z2497 108),Z5869,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u63 Z3269 63),(R Z6722 u70 70),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4494,Z7589,(R Z588 u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5187,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2694 u100 100),(R Z6068 u70 70),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3540,(R (R Z6832 u40 40) u94 94),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z761 15),Z4694,(R Z7751 u40 40),(R u15 Z761 15)⟩,⟨Z1922,Z5555,Z1922,Z1922⟩,⟨(R u49 Z2930 49),(R Z6224 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3759,(R (R Z6982 u70 70) u94 94),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4078 u76 76) u96 96),(R (R (R Z7191 u82 82) u85 85) u94 94),(R u65 Z117 65)⟩,⟨Z1286,(R Z4967 u76 76),Z1286,Z1286⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z5748 u96 96),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u127 Z3162 127),(R Z6555 u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u88 Z399 88),Z4356,(R (R Z7349 u94 94) u110 110),(R u88 Z399 88)⟩,⟨(R u20 Z1409 20),Z5107,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u113 Z2531 113),(R Z5963 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3321,(R Z6741 u40 40),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z660 79),(R Z4538 u96 96),Z7643,(R u79 Z660 79)⟩,⟨(R u106 Z1756 106),(R Z5455 u96 96),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u118 Z2781 118),Z6106,(R u118 Z2781 118),(R u118 Z2781 118)⟩,⟨Z3618,Z6855,Z3618,Z3618⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4728,(R Z7800 u40 40),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2001 u40 40),Z5589,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2989 u42 42),(R Z6278 u110 110),(R Z2989 u42 42),(R Z2989 u42 42)⟩,⟨Z3830,(R Z7013 u70 70),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4116 u76 76),(R (R Z7234 u82 82) u110 110),(R (R Z190 u84 84) u100 100)⟩,⟨Z1302,(R (R Z4991 u76 76) u96 96),Z1302,Z1302⟩,⟨Z2347,(R Z5776 u100 100),Z2347,Z2347⟩,⟨(R u118 Z3208 118),(R Z6604 u40 40),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u65 Z450 65),Z4406,(R Z7415 u85 85),(R u65 Z450 65)⟩,⟨Z1470,(R (R Z5138 u96 96) u100 100),Z1470,Z1470⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z6003 u40 40),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3412,(R Z6763 u82 82),Z3412,Z3412⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z4580 u100 100),Z7675,(R (R Z718 u70 70) u94 94)⟩,⟨Z1809,Z5505,Z1809,Z1809⟩,⟨(R u63 Z2815 63),(R Z6155 u110 110),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3668,(R Z6889 u70 70),Z3668,Z3668⟩⟩,⟨⟨Z969,Z4756,Z969,Z969⟩,⟨Z2060,(R (R Z5653 u96 96) u100 100),Z2060,Z2060⟩,⟨Z3013,(R Z6348 u85 85),Z3013,Z3013⟩,⟨Z3874,(R (R Z7049 u82 82) u110 110),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3879,(R Z7064 u110 110),(R u1 Z8 1)⟩,⟨(R u20 Z979 20),Z4767,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2071,(R Z5662 u96 96),Z2071,Z2071⟩,⟨(R u127 Z3045 127),Z6416,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z200 1),Z4134,(R (R (R Z7241 u40 40) u82 82) u94 94),(R u1 Z200 1)⟩,⟨Z1307,(R (R Z5003 u76 76) u96 96),Z1307,Z1307⟩,⟨Z2357,(R Z5784 u100 100),Z2357,Z2357⟩,⟨(R u63 Z3234 63),Z6618,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z483 u42 42),Z4414,(R (R Z7436 u85 85) u94 94),(R Z483 u42 42)⟩,⟨(R Z1496 u94 94),(R Z5145 u96 96),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2594,(R Z6016 u110 110),Z2594,Z2594⟩,⟨Z3434,Z6771,Z3434,Z3434⟩⟩,⟨⟨(R (R (R Z723 u70 70) u94 94) u110 110),Z4592,(R Z7689 u94 94),(R (R (R Z723 u70 70) u94 94) u110 110)⟩,⟨(R Z1815 u100 100),Z5517,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2837 127),(R Z6170 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3683,(R (R Z6905 u70 70) u82 82),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4002,(R (R Z7121 u40 40) u94 94),(R u65 Z31 65)⟩,⟨Z1145,(R Z4858 u96 96),Z1145,Z1145⟩,⟨(R u106 Z2110 106),(R (R Z5709 u96 96) u100 100),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z3096 u44 44),(R Z6479 u110 110),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z300,Z4169,(R (R Z7272 u40 40) u82 82),Z300⟩,⟨Z1369,(R Z5024 u76 76),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5815,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3256 127),(R Z6691 u110 110),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4460,(R (R Z7471 u40 40) u85 85),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5164,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2647,(R Z6050 u70 70),Z2647,Z2647⟩,⟨Z3493,(R Z6818 u94 94),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z747 79),Z4640,(R (R Z7729 u94 94) u110 110),(R u79 Z747 79)⟩,⟨Z1894,(R Z5539 u96 96),Z1894,Z1894⟩,⟨(R u118 (R u88 Z2889 88) 118),(R Z6200 u82 82),(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩,⟨Z3737,(R Z6929 u70 70),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4046,(R (R Z7173 u82 82) u85 85),(R u65 Z70 65)⟩,⟨Z1259,(R Z4912 u76 76),Z1259,Z1259⟩,⟨Z2209,(R Z5729 u96 96),Z2209,Z2209⟩,⟨(R u108 Z3117 108),(R Z6522 u94 94),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z353,(R Z4326 u96 96),Z7324,Z353⟩,⟨Z1398,(R Z5056 u76 76),Z1398,Z1398⟩,⟨(R u49 Z2511 49),Z5914,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3274 63),(R Z6728 u70 70),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4510,(R Z7617 u40 40),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5419,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z6078 u70 70),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3575,Z6839,Z3575,Z3575⟩⟩,⟨⟨(R u15 Z766 15),Z4706,(R Z7765 u110 110),(R u15 Z766 15)⟩,⟨Z1933,Z5564,Z1933,Z1933⟩,⟨(R u113 Z2952 113),(R Z6236 u85 85),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3764,(R Z6992 u70 70),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4088 u76 76),(R (R Z7216 u82 82) u94 94),(R u65 Z129 65)⟩,⟨Z1291,(R Z4975 u76 76),Z1291,Z1291⟩,⟨Z2313,(R Z5753 u100 100),Z2313,Z2313⟩,⟨Z3175,Z6566,Z3175,Z3175⟩⟩,⟨⟨(R u1 Z421 1),Z4366,(R Z7355 u40 40),(R u1 Z421 1)⟩,⟨(R u20 Z1414 20),Z5114,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u113 Z2536 113),Z5982,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3327,(R (R Z6749 u82 82) u85 85),Z3327,Z3327⟩⟩,⟨⟨Z682,(R Z4548 u96 96),Z7651,Z682⟩,⟨Z1773,(R Z5463 u96 96),Z1773,Z1773⟩,⟨(R u118 Z2793 118),(R Z6125 u94 94),(R u118 Z2793 118),(R u118 Z2793 118)⟩,⟨Z3637,(R Z6863 u40 40),Z3637,Z3637⟩⟩,⟨⟨Z917,(R Z4739 u76 76),(R (R Z7819 u40 40) u110 110),Z917⟩,⟨Z2007,(R Z5605 u96 96),Z2007,Z2007⟩,⟨(R u106 Z2997 106),(R Z6303 u85 85),(R u106 Z2997 106),(R u106 Z2997 106)⟩,⟨Z3848,(R Z7024 u70 70),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3885,(R Z7100 u40 40),(R u65 Z19 65)⟩,⟨(R u20 Z986 20),Z4821,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z2078 u100 100),(R Z5671 u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u127 Z3056 127),Z6448,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4142,(R Z7248 u82 82),(R u1 Z213 1)⟩,⟨Z1324,(R (R Z5009 u76 76) u96 96),Z1324,Z1324⟩,⟨Z2364,Z5791,Z2364,Z2364⟩,⟨(R u63 Z3241 63),(R Z6632 u40 40),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u106 Z492 106),Z4420,(R Z7444 u85 85),(R u106 Z492 106)⟩,⟨Z1504,(R Z5151 u100 100),Z1504,Z1504⟩,⟨(R u49 Z2598 49),Z6026,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3451,Z6776,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z730 15),Z4608,(R Z7694 u94 94),(R u15 Z730 15)⟩,⟨Z1828,(R Z5522 u100 100),Z1828,Z1828⟩,⟨(R u127 Z2849 127),(R Z6182 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3697,(R (R (R Z6910 u40 40) u70 70) u82 82),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4012 u100 100),(R Z7127 u94 94),(R u1 Z36 1)⟩,⟨(R u88 Z1161 88),(R Z4866 u100 100),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R (R Z5714 u96 96) u100 100),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u108 Z3105 108),Z6492,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z315 15),Z4176,(R (R Z7279 u82 82) u110 110),(R u15 Z315 15)⟩,⟨Z1376,(R Z5028 u76 76),Z1376,Z1376⟩,⟨Z2454,Z5828,Z2454,Z2454⟩,⟨(R u127 Z3262 127),Z6708,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4470 u96 96),(R Z7574 u110 110),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5171,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2664,(R (R Z6058 u70 70) u94 94),Z2664,Z2664⟩,⟨Z3517,Z6823,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z751 79),Z4676,Z7735,(R u79 Z751 79)⟩,⟨Z1901,(R Z5543 u100 100),Z1901,Z1901⟩,⟨(R u118 Z2899 118),(R (R Z6207 u40 40) u82 82),(R u118 Z2899 118),(R u118 Z2899 118)⟩,⟨Z3742,(R (R Z6971 u70 70) u94 94),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4062 u76 76),(R Z7180 u82 82),(R u1 Z92 1)⟩,⟨Z1265,(R Z4919 u76 76),Z1265,Z1265⟩,⟨(R u108 Z2217 108),(R Z5740 u96 96),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3128 63),Z6539,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4334,(R Z7339 u110 110),(R (R Z377 u24 24) u40 40)⟩,⟨(R u20 Z1402 20),Z5094,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u49 Z2524 49),(R Z5955 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3295 127),(R Z6733 u85 85),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4520 u96 96),Z7631,(R u79 Z646 79)⟩,⟨Z1724,Z5427,Z1724,Z1724⟩,⟨(R u49 Z2719 49),(R (R Z6087 u70 70) u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3596,Z6845,Z3596,Z3596⟩⟩,⟨⟨(R u79 Z788 79),Z4714,(R Z7779 u40 40),(R u79 Z788 79)⟩,⟨(R u118 Z1953 118),Z5579,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u113 Z2958 113),(R Z6250 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3794,(R Z6998 u70 70),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z150,(R Z4100 u76 76),(R Z7226 u82 82),Z150⟩,⟨Z1295,(R (R Z4980 u76 76) u96 96),Z1295,Z1295⟩,⟨Z2338,(R Z5758 u100 100),Z2338,Z2338⟩,⟨Z3190,Z6580,Z3190,Z3190⟩⟩,⟨⟨(R u65 Z434 65),(R Z4380 u96 96),Z7371,(R u65 Z434 65)⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z5128 u100 100),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2541,Z5990,Z2541,Z2541⟩,⟨Z3378,(R Z6754 u82 82),Z3378,Z3378⟩⟩,⟨⟨Z689,(R Z4556 u100 100),(R Z7660 u40 40),Z689⟩,⟨Z1785,Z5473,Z1785,Z1785⟩,⟨(R u118 (R u86 Z2798 86) 118),Z6135,(R u118 (R u86 Z2798 86) 118),(R u118 (R u86 Z2798 86) 118)⟩,⟨Z3644,(R Z6870 u110 110),Z3644,Z3644⟩⟩,⟨⟨Z961,(R Z4743 u76 76),(R (R Z7829 u40 40) u110 110),Z961⟩,⟨Z2024,(R Z5613 u100 100),Z2024,Z2024⟩,⟨(R u106 Z3003 106),(R Z6312 u85 85),(R u106 Z3003 106),(R u106 Z3003 106)⟩,⟨Z3860,(R Z7037 u82 82),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3974 u76 76),Z7109,(R u65 Z23 65)⟩,⟨Z1037,Z4825,Z1037,Z1037⟩,⟨(R Z2082 u100 100),Z5678,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u127 Z3063 127),Z6455,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z256,(R Z4150 u100 100),(R Z7254 u82 82),Z256⟩,⟨(R Z1337 u94 94),(R (R Z5015 u76 76) u100 100),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2371 u42 42),Z5803,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u127 Z3248 127),(R Z6643 u40 40),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u106 Z504 106),Z4434,(R (R Z7449 u85 85) u110 110),(R u106 Z504 106)⟩,⟨Z1512,(R Z5155 u100 100),Z1512,Z1512⟩,⟨(R u113 Z2623 113),(R Z6031 u70 70),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3456,(R Z6784 u85 85),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z737 15),Z4618,(R (R Z7705 u40 40) u94 94),(R u15 Z737 15)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5530,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2859,(R Z6188 u82 82),Z2859,Z2859⟩,⟨Z3706,(R (R Z6916 u70 70) u82 82),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4020,Z7134,(R u1 Z40 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4874,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z5719 u96 96),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u108 Z3109 108),(R Z6500 u94 94),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z328 79),Z4184,(R (R Z7289 u82 82) u110 110),(R u79 Z328 79)⟩,⟨Z1389,(R Z5034 u76 76),Z1389,Z1389⟩,⟨(R Z2477 u44 44),Z5863,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3266 63),(R Z6719 u70 70),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z579,Z4478,(R (R Z7584 u94 94) u110 110),Z579⟩,⟨(R Z1630 u24 24),Z5183,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2668,(R Z6063 u70 70),Z2668,Z2668⟩,⟨Z3525,(R Z6829 u94 94),Z3525,Z3525⟩⟩,⟨⟨Z758,Z4688,(R Z7744 u110 110),Z758⟩,⟨Z1918,(R Z5549 u100 100),Z1918,Z1918⟩,⟨Z2912,(R (R Z6220 u82 82) u110 110),Z2912,Z2912⟩,⟨Z3749,(R (R Z6978 u70 70) u110 110),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4070 u76 76),(R Z7185 u82 82),(R u1 Z104 1)⟩,⟨Z1282,(R Z4964 u76 76),Z1282,Z1282⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z5745 u96 96),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u127 Z3152 127),Z6546,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u88 Z389 88),Z4348,(R Z7345 u94 94),(R u88 Z389 88)⟩,⟨Z1406,(R Z5104 u96 96),Z1406,Z1406⟩,⟨(R u113 Z2528 113),Z5959,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3317,Z6738,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z657 79),(R Z4532 u96 96),(R (R Z7639 u94 94) u110 110),(R u79 Z657 79)⟩,⟨(R Z1736 u42 42),(R Z5443 u96 96),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6098 u70 70),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3615,Z6850,Z3615,Z3615⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4722,(R Z7793 u110 110),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1977,Z5584,Z1977,Z1977⟩,⟨Z2983,(R Z6268 u40 40),Z2983,Z2983⟩,⟨Z3827,(R Z7006 u70 70),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4110 u76 76),(R Z7230 u82 82),(R u20 Z161 20)⟩,⟨Z1299,(R Z4988 u76 76),Z1299,Z1299⟩,⟨(R Z2343 u110 110),(R Z5765 u100 100),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3200,Z6591,Z3200,Z3200⟩⟩,⟨⟨(R u65 Z446 65),Z4392,(R Z7392 u110 110),(R u65 Z446 65)⟩,⟨Z1452,Z5135,Z1452,Z1452⟩,⟨(R u49 Z2549 49),Z5996,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3395,(R Z6758 u82 82),Z3395,Z3395⟩⟩,⟨⟨Z693,(R Z4572 u100 100),(R (R Z7669 u40 40) u110 110),Z693⟩,⟨Z1789,Z5487,Z1789,Z1789⟩,⟨(R u63 Z2808 63),(R Z6143 u40 40),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3661,Z6882,Z3661,Z3661⟩⟩,⟨⟨(R Z965 u84 84),(R Z4749 u76 76),(R Z7850 u110 110),(R Z965 u84 84)⟩,⟨Z2029,Z5622,Z2029,Z2029⟩,⟨(R u106 Z3008 106),(R (R Z6336 u85 85) u110 110),(R u106 Z3008 106),(R u106 Z3008 106)⟩,⟨Z3864,(R Z7045 u82 82),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3990,Z7117,(R u65 Z27 65)⟩,⟨(R Z1048 u22 22),(R Z4850 u96 96),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2104 u42 42),Z5704,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3086,(R Z6466 u40 40),Z3086,Z3086⟩⟩,⟨⟨(R Z270 u22 22),Z4158,(R (R Z7265 u40 40) u82 82),(R Z270 u22 22)⟩,⟨Z1341,(R (R Z5019 u76 76) u100 100),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5810,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3252 127),(R Z6659 u110 110),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4452,(R Z7462 u85 85),(R u15 Z518 15)⟩,⟨(R Z1525 u22 22),Z5160,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2634 113),(R (R Z6036 u70 70) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3465,(R Z6790 u85 85),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z743 79),Z4632,(R (R Z7715 u40 40) u94 94),(R u79 Z743 79)⟩,⟨Z1880,(R Z5534 u96 96),Z1880,Z1880⟩,⟨(R (R (R Z2883 u24 24) u40 40) u54 54),(R Z6194 u82 82),(R (R (R Z2883 u24 24) u40 40) u54 54),(R (R (R Z2883 u24 24) u40 40) u54 54)⟩,⟨Z3722,(R (R Z6921 u70 70) u94 94),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4036,(R Z7155 u40 40),(R u1 Z44 1)⟩,⟨Z1235,(R Z4908 u76 76),Z1235,Z1235⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z5723 u96 96),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u108 Z3113 108),(R (R Z6508 u40 40) u94 94),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z341 79),Z4316,(R Z7299 u85 85),(R u79 Z341 79)⟩,⟨Z1394,(R Z5052 u76 76),Z1394,Z1394⟩,⟨(R u108 Z2498 108),Z5870,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u63 Z3270 63),(R Z6723 u70 70),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z589 u44 44),Z4498,Z7591,(R Z589 u44 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5189,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2695 u84 84),(R Z6071 u70 70),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3543,(R Z6833 u94 94),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z762 15),Z4696,(R Z7753 u40 40),(R u15 Z762 15)⟩,⟨Z1923,Z5556,Z1923,Z1923⟩,⟨(R u49 Z2932 49),(R Z6230 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3760,(R (R (R Z6985 u40 40) u70 70) u94 94),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4080 u76 76) u96 96),(R (R Z7194 u82 82) u85 85),(R u65 Z118 65)⟩,⟨Z1287,(R (R Z4968 u76 76) u96 96),Z1287,Z1287⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z5749 u96 96),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R u127 Z3163 127),(R Z6556 u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z401 u70 70),Z4358,(R Z7350 u94 94),(R Z401 u70 70)⟩,⟨Z1410,Z5110,Z1410,Z1410⟩,⟨(R u113 Z2532 113),(R Z5964 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3323,(R Z6744 u110 110),Z3323,Z3323⟩⟩,⟨⟨Z669,(R Z4540 u96 96),Z7644,Z669⟩,⟨(R u106 Z1758 106),(R Z5458 u96 96),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u118 (R u86 Z2783 86) 118),Z6107,(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩,⟨Z3619,Z6857,Z3619,Z3619⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4730,(R Z7802 u40 40),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2002 u40 40),(R (R Z5598 u96 96) u100 100),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2990 u42 42),(R Z6280 u110 110),(R Z2990 u42 42),(R Z2990 u42 42)⟩,⟨Z3831,(R Z7015 u70 70),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z4118 u76 76),(R Z7235 u82 82),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1303,(R Z4993 u76 76),Z1303,Z1303⟩,⟨Z2350,(R Z5779 u100 100),Z2350,Z2350⟩,⟨(R u118 Z3214 118),Z6607,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u65 Z452 65),Z4408,(R (R Z7423 u85 85) u94 94),(R u65 Z452 65)⟩,⟨Z1471,(R Z5139 u96 96),Z1471,Z1471⟩,⟨(R u113 Z2569 113),(R Z6004 u40 40),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3417,Z6767,Z3417,Z3417⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R Z4584 u100 100),(R Z7682 u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨Z1810,Z5509,Z1810,Z1810⟩,⟨(R u63 Z2820 63),(R Z6156 u110 110),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3670,(R Z6891 u70 70),Z3670,Z3670⟩⟩,⟨⟨(R u20 Z972 20),(R Z4757 u96 96),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z2064,(R Z5654 u96 96),Z2064,Z2064⟩,⟨Z3018,Z6404,Z3018,Z3018⟩,⟨Z3875,(R Z7050 u82 82),Z3875,Z3875⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29204 ok29204)
