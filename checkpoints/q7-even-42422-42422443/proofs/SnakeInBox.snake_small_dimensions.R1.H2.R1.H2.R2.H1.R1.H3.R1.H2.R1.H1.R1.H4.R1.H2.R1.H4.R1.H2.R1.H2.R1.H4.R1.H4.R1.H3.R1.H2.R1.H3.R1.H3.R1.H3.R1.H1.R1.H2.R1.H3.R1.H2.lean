import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s30315 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211625) (lf 7453376426261984362564) (lf 57349)) (node (lf 1564823) (lf 117658683834454) (lf 1564823) (lf 1564823)) (node (lf 1071978770998018190) (lf 112162266251328) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16443662517) (lf 1062972120894373958) (lf 16443662517) (lf 16443662517))) (node (node (lf 10268778631) (lf 112163272884240) (lf 10268778631) (lf 10268778631)) (node (lf 61026049810447) (lf 117653516058640) (lf 61026049810447) (lf 61026049810447)) (node (lf 138003542139083) (lf 1116994970223018042) (lf 138003542139083) (lf 138003542139083)) (node (lf 16443613405) (lf 666609714423037964) (lf 16443613405) (lf 16443613405))) (node (node (lf 3422773267) (lf 1116999920441557020) (lf 3422773267) (lf 3422773267)) (node (lf 67624059232299) (lf 7896125281440327368728) (lf 67624059232299) (lf 67624059232299)) (node (lf 1925351) (lf 9127583752) (lf 1925351) (lf 1925351)) (node (lf 3490065) (lf 129752305074196) (lf 3490065) (lf 3490065))) (node (node (lf 88520954912905) (lf 107214598209590) (lf 88520954912905) (lf 88520954912905)) (node (lf 1908933) (lf 112162266251310) (lf 1908933) (lf 1908933)) (node (lf 16846250187) (lf 127556167467044) (lf 16846250187) (lf 16846250187)) (node (lf 3473729) (lf 107763548586026) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597573) (lf 3277173) (lf 9003074065242245660740) (lf 1597573)) (node (lf 15100813469) (lf 83567178874896) (lf 15100813469) (lf 15100813469)) (node (lf 981902380672499858) (lf 1008919578309034062) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130791) (lf 14764728412) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403029131) (lf 878301993096364056) (lf 10403029131) (lf 10403029131)) (node (lf 133602945179827) (lf 702645107840745496) (lf 133602945179827) (lf 133602945179827)) (node (lf 53332555702301) (lf 117655261069376) (lf 53332555702301) (lf 53332555702301)) (node (lf 2105591) (lf 882782497342423052) (lf 2105591) (lf 2105591))) (node (node (lf 46730922074117) (lf 113254932701230) (lf 46730922074117) (lf 46730922074117)) (node (lf 1423172670715281436) (lf 918820090991198236) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 7852564549) (lf 882810539720867852) (lf 7852564549) (lf 7852564549)) (node (lf 3359007) (lf 120952453529636) (lf 3359007) (lf 3359007))) (node (node (lf 14698111123) (lf 107214866645050) (lf 14698111123) (lf 14698111123)) (node (lf 129206375243915) (lf 918836583665713198) (lf 129206375243915) (lf 129206375243915)) (node (lf 15906676941) (lf 1004410480452206634) (lf 15906676941) (lf 15906676941)) (node (lf 3195211) (lf 120958225186866) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1409392645) (lf 3473791) (lf 127557442535506) (lf 1409392645)) (node (lf 1368103) (lf 12079972368) (lf 1368103) (lf 1368103)) (node (lf 12544308438262509879316) (lf 837769590544482358) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 113643749955258445950943288) (lf 1098999268176199772) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 9887797112474236461066) (lf 89620399128600) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 16376045716) (lf 1116976278525034520) (lf 16376045716) (lf 16376045716)) (node (lf 1826911) (lf 1008919572671791182) (lf 1826911) (lf 1826911)) (node (lf 8658034785) (lf 8117477196528920117260) (lf 8658034785) (lf 8658034785))) (node (node (lf 1237015) (lf 136352529055790) (lf 1237015) (lf 1237015)) (node (lf 581699) (lf 98966516400156) (lf 581699) (lf 581699)) (node (lf 16577798375) (lf 1098983321835044876) (lf 16577798375) (lf 16577798375)) (node (lf 3326247) (lf 990902974870536228) (lf 3326247) (lf 3326247))) (node (node (lf 85837127663780156267462668) (lf 117660831105088) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 59928551661581) (lf 1008919572671741998) (lf 59928551661581) (lf 59928551661581)) (node (lf 1657386792662171752) (lf 1062954527366152242) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3342675) (lf 13288128568) (lf 3342675) (lf 3342675)))) (node (node (node (lf 4764803079) (lf 119859854393379) (lf 4764803079) (lf 4764803079)) (node (lf 32438747488267) (lf 123157382692880) (lf 32438747488267) (lf 32438747488267)) (node (lf 2040023) (lf 1116992771199762486) (lf 2040023) (lf 2040023)) (node (lf 8255135803) (lf 9127297032) (lf 8255135803) (lf 8255135803))) (node (node (lf 5301723147) (lf 918820090991108124) (lf 5301723147) (lf 5301723147)) (node (lf 135801968418983) (lf 8043600154838469885976) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101304993) (lf 1826879) (lf 15101304993) (lf 15101304993)) (node (lf 3350935) (lf 93468420816916) (lf 3350935) (lf 3350935))) (node (node (lf 14429642887) (lf 119859855130714) (lf 14429642887) (lf 14429642887)) (node (lf 1630279) (lf 918820091528314908) (lf 1630279) (lf 1630279)) (node (lf 16712016101) (lf 1062972117538930708) (lf 16712016101) (lf 16712016101)) (node (lf 3359031) (lf 801731997163995174) (lf 3359031) (lf 3359031))) (node (node (lf 270359) (lf 112163273179212) (lf 270359) (lf 270359)) (node (lf 1062962225558880396) (lf 918834391621926966) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16443662515) (lf 14966882372) (lf 16443662515) (lf 16443662515)) (node (lf 3277149) (lf 990899676335603772) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 548869) (lf 3244397) (lf 8117477227315245695044) (lf 548869)) (node (lf 1318945) (lf 119859854573658) (lf 1318945) (lf 1318945)) (node (lf 63227757764691) (lf 119858847760448) (lf 63227757764691) (lf 63227757764691)) (node (lf 16443547829) (lf 13556768842) (lf 16443547829) (lf 16443547829))) (node (node (lf 10268778629) (lf 117660831105040) (lf 10268778629) (lf 10268778629)) (node (lf 11142328850567594819598) (lf 136347495432208) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9224371956933029675162) (lf 963882476215304256) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 140754267504860) (lf 76969572335628) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 10403094675) (lf 13087703086) (lf 10403094675) (lf 10403094675)) (node (lf 67623924949019) (lf 9150503878454858579992) (lf 67623924949019) (lf 67623924949019)) (node (lf 1925315) (lf 1044940126038065160) (lf 1925315) (lf 1925315)) (node (lf 3277077) (lf 91263491948580) (lf 3277077) (lf 3277077))) (node (node (lf 720660063086346376) (lf 1008913531129298998) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 127556637982856) (lf 119858847760430) (lf 127556637982856) (lf 127556637982856)) (node (lf 1941613) (lf 1004400584578973734) (lf 1941613) (lf 1941613)) (node (lf 3178821) (lf 129753781469226) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597575) (lf 3375481) (lf 127556637229126) (lf 1597575)) (node (lf 303139) (lf 981868287690473488) (lf 303139) (lf 303139)) (node (lf 51132995625029) (lf 123157382692948) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577781975) (lf 15571083368) (lf 16577781975) (lf 16577781975))) (node (node (lf 13624270987) (lf 107212584779800) (lf 13624270987) (lf 13624270987)) (node (lf 133603213631667) (lf 7526974227183351070744) (lf 133603213631667) (lf 133603213631667)) (node (lf 12839366271999406604316) (lf 123152819290176) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 2056439) (lf 1062926485121597452) (lf 2056439) (lf 2056439))) (node (node (lf 86321931657363) (lf 117658683621422) (lf 86321931657363) (lf 86321931657363)) (node (lf 532543) (lf 981870486713909276) (lf 532543) (lf 532543)) (node (lf 15638241477) (lf 909832137485139980) (lf 15638241477) (lf 15638241477)) (node (lf 3522847) (lf 491556) (lf 3522847) (lf 3522847))) (node (node (lf 8043618171440365453450) (lf 1008908582051905594) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8634004080183119200394) (lf 102262098051118) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584211047) (lf 14966669354) (lf 7584211047) (lf 7584211047)) (node (lf 3391821) (lf 108856349261880) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4630683653) (lf 89620398759960) (lf 129757136912476) (lf 4630683653)) (node (lf 10847144907794593103878) (lf 5637521424) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12618104422856248672326) (lf 100061195796534) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 13872528070710125199416) (lf 630578717038575624) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 112710479093899) (lf 89620667023388) (lf 112710479093899) (lf 112710479093899)) (node (lf 65424767508531) (lf 918833290231250968) (lf 65424767508531) (lf 65424767508531)) (node (lf 778319) (lf 1008926169741606996) (lf 778319) (lf 778319)) (node (lf 8657838145) (lf 127552744914956) (lf 8657838145) (lf 8657838145))) (node (node (lf 5838675991) (lf 12080930880) (lf 5838675991) (lf 5838675991)) (node (lf 1630403) (lf 819740899725983772) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 860280997248581652) (lf 16577781927) (lf 16577781927)) (node (lf 3260715) (lf 15570108452) (lf 3260715) (lf 3260715))) (node (node (lf 121506572230797) (lf 123158389325888) (lf 121506572230797) (lf 121506572230797)) (node (lf 121509793849541) (lf 123151745450030) (lf 121509793849541) (lf 121509793849541)) (node (lf 1990771) (lf 1564728) (lf 1990771) (lf 1990771)) (node (lf 3359063) (lf 1062960569982206008) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10134560903) (lf 107212852920336) (lf 10134560903) (lf 10134560903)) (node (lf 10994736881380117200906) (lf 100061195714576) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1843353) (lf 918836583665762362) (lf 1843353) (lf 1843353)) (node (lf 2056379) (lf 8117450172732132589576) (lf 2056379) (lf 2056379))) (node (node (lf 13892706439) (lf 927831143905607708) (lf 13892706439) (lf 13892706439)) (node (lf 1107989974220161174) (lf 7527109335172172431384) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 942181) (lf 105012487553032) (lf 942181) (lf 942181)) (node (lf 3211529) (lf 945837291111645204) (lf 3211529) (lf 3211529))) (node (node (lf 13745439023113) (lf 13087703152) (lf 13745439023113) (lf 13745439023113)) (node (lf 12027736550504384708614) (lf 918820093407363100) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8255283307) (lf 122607492284452) (lf 8255283307) (lf 8255283307)) (node (lf 3522871) (lf 909818389160493094) (lf 3522871) (lf 3522871))) (node (node (lf 188431) (lf 981897981551394894) (lf 188431) (lf 188431)) (node (lf 1695823) (lf 1008906384169500726) (lf 1695823) (lf 1695823)) (node (lf 16846315699) (lf 1004423676336767044) (lf 16846315699) (lf 16846315699)) (node (lf 3408225) (lf 13556596796) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 155659) (lf 3441009) (lf 127556503011396) (lf 155659)) (node (lf 6509830173) (lf 1117015863829921888) (lf 6509830173) (lf 6509830173)) (node (lf 102158438020456222141603906) (lf 927853685504589900) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147495) (lf 1062960575552520266) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812045835) (lf 123158389325840) (lf 1812045835) (lf 1812045835)) (node (lf 63225878470707) (lf 7516880912) (lf 63225878470707) (lf 63225878470707)) (node (lf 53332555817045) (lf 1117004865827602496) (lf 53332555817045) (lf 53332555817045)) (node (lf 1056887) (lf 9395535884) (lf 1056887) (lf 1056887))) (node (node (lf 14161207443) (lf 107214866432046) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550600218) (lf 9150566928849641881624) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876069) (lf 860268902083624972) (lf 1876069) (lf 1876069)) (node (lf 3424537) (lf 11408850980) (lf 3424537) (lf 3424537))) (node (node (lf 6107144219) (lf 1116999922186387510) (lf 6107144219) (lf 6107144219)) (node (lf 99740291233317385855918146) (lf 837769590141796398) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1639371844329750604) (lf 12819152934) (lf 1639371844329750604) (lf 1639371844329750604)) (node (lf 3293509) (lf 11945869362) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1335443) (lf 3539321) (lf 120959835799626) (lf 1335443)) (node (lf 1368227) (lf 98966515712016) (lf 1368227) (lf 1368227)) (node (lf 46734814781461) (lf 1008923976355545174) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039929) (lf 15839518828) (lf 2039929) (lf 2039929))) (node (node (lf 7453250302387237781643) (lf 918841536568459288) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8929061901273753084066) (lf 98966247424024) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 14832853197) (lf 981896874993287244) (lf 14832853197) (lf 14832853197)) (node (lf 2023663) (lf 990868890009960460) (lf 2023663) (lf 2023663))) (node (node (lf 99516339658901) (lf 123156241842222) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564859) (lf 819754098697355292) (lf 1564859) (lf 1564859)) (node (lf 1099008067021611204) (lf 14966423564) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3260709) (lf 13153894436) (lf 3260709) (lf 3260709))) (node (node (lf 33537050976269) (lf 1116994973108994106) (lf 33537050976269) (lf 33537050976269)) (node (lf 51132458688581) (lf 117653516058670) (lf 51132458688581) (lf 51132458688581)) (node (lf 7449731119) (lf 1004410480989077554) (lf 7449731119) (lf 7449731119)) (node (lf 3457359) (lf 120952453562424) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13221568645) (lf 10939293742) (lf 134156257230956) (lf 13221568645)) (node (lf 15503515783) (lf 100067638165520) (lf 15503515783) (lf 15503515783)) (node (lf 14430134471) (lf 100063074844726) (lf 14430134471) (lf 14430134471)) (node (lf 16712114409) (lf 81372987424776) (lf 16712114409) (lf 16712114409))) (node (node (lf 13758603405) (lf 98966516031516) (lf 13758603405) (lf 13758603405)) (node (lf 30239992635415) (lf 1008905282778824728) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827023) (lf 1117015860944044116) (lf 1827023) (lf 1827023)) (node (lf 3162371) (lf 8707854071681992327180) (lf 3162371) (lf 3162371))) (node (node (lf 5838921751) (lf 112162266251331) (lf 5838921751) (lf 5838921751)) (node (lf 55531042086981) (lf 7527109337371195686940) (lf 55531042086981) (lf 55531042086981)) (node (lf 66528037642343) (lf 909832138022010900) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440943) (lf 1062964968028782628) (lf 3440943) (lf 3440943))) (node (node (lf 121506572181645) (lf 136352529055808) (lf 121506572181645) (lf 121506572181645)) (node (lf 121509793849485) (lf 1117010363385823278) (lf 121509793849485) (lf 121509793849485)) (node (lf 7986896947) (lf 1564732) (lf 7986896947) (lf 7986896947)) (node (lf 3490135) (lf 15838576696) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11208417415) (lf 13087703056) (lf 11208417415) (lf 11208417415)) (node (lf 1053944578863022218) (lf 102258876825616) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1794139) (lf 918836584202731578) (lf 1794139) (lf 1794139)) (node (lf 16846250171) (lf 120955406614536) (lf 16846250171) (lf 16846250171))) (node (node (lf 1224988445433233416) (lf 963877533110681628) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 66524816023607) (lf 83568521379864) (lf 66524816023607) (lf 66524816023607)) (node (lf 876611) (lf 860285394489851912) (lf 876611) (lf 876611)) (node (lf 3326217) (lf 1062930883168141332) (lf 3326217) (lf 3326217))) (node (node (lf 10330320810210796666888) (lf 136352529547384) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 14430036103) (lf 85769423847452) (lf 14430036103) (lf 14430036103)) (node (lf 8255266859) (lf 122608834625572) (lf 8255266859) (lf 8255266859)) (node (lf 3391803) (lf 108862791794726) (lf 3391803) (lf 3391803))) (node (node (lf 1319055) (lf 119859854393428) (lf 1319055) (lf 1319055)) (node (lf 12322920488879339913230) (lf 918836590645182522) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 66528306045013) (lf 1098986074036666436) (lf 66528306045013) (lf 66528306045013)) (node (lf 3514795) (lf 14764703804) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1106053) (lf 3539313) (lf 8707809066472044118084) (lf 1106053)) (node (lf 4362346513) (lf 702645106632753168) (lf 4362346513) (lf 4362346513)) (node (lf 120410953375891) (lf 1008918478797406284) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986798679) (lf 14093639762) (lf 7986798679) (lf 7986798679))) (node (node (lf 2885902347) (lf 136352529055760) (lf 2885902347) (lf 2885902347)) (node (lf 11289920815357025861650) (lf 119854284357648) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 51133398294557) (lf 123151745450048) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007727) (lf 93467883945996) (lf 1007727) (lf 1007727))) (node (node (lf 7748434236364146507923) (lf 13086752814) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1126004372998078634) (lf 98966515859484) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7047258149) (lf 1004393985764278284) (lf 7047258149) (lf 7047258149)) (node (lf 3391773) (lf 107756703383588) (lf 3391773) (lf 3391773))) (node (node (lf 10537361547) (lf 918841538850160698) (lf 10537361547) (lf 10537361547)) (node (lf 120410416455883) (lf 1008906378532012078) (lf 120410416455883) (lf 120410416455883)) (node (lf 1941739) (lf 1099000915765919782) (lf 1941739) (lf 1941739)) (node (lf 3227975) (lf 8707746006181656166450) (lf 3227975) (lf 3227975)))) (node (node (node (lf 872488965) (lf 3359103) (lf 8117513259410799607882) (lf 872488965)) (node (lf 160535408844834) (lf 981870486713761808) (lf 160535408844834) (lf 160535408844834)) (node (lf 64327672045589) (lf 1117012566435889242) (lf 64327672045589) (lf 64327672045589)) (node (lf 70926621122617) (lf 990907379560972370) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 15944059559941) (lf 963877532842246168) (lf 15944059559941) (lf 15944059559941)) (node (lf 134702322573461) (lf 918817891967942680) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709890863261) (lf 8265123241897275113548) (lf 123709890863261) (lf 123709890863261)) (node (lf 1958079) (lf 8117450174931155845132) (lf 1958079) (lf 1958079))) (node (node (lf 810733705035423890) (lf 13087146030) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 11806492703664705601568) (lf 98966516170780) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047274535) (lf 1044940126306500620) (lf 7047274535) (lf 7047274535)) (node (lf 3211559) (lf 1062957271447273508) (lf 3211559) (lf 3211559))) (node (node (lf 85835946946058649289785356) (lf 112163272884288) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 51132458688525) (lf 136347495432238) (lf 51132458688525) (lf 51132458688525)) (node (lf 62129856946281) (lf 11946156082) (lf 62129856946281) (lf 62129856946281)) (node (lf 3195219) (lf 945863679390810168) (lf 3195219) (lf 3195219)))) (node (node (node (lf 882786900221427845) (lf 112163272884259) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1908903) (lf 113261777895440) (lf 1908903) (lf 1908903)) (node (lf 9076798001593970114710) (lf 7896134305132256542774) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255332443) (lf 9127100424) (lf 8255332443) (lf 8255332443))) (node (node (lf 1140973575) (lf 837759151358033948) (lf 1140973575) (lf 1140973575)) (node (lf 93696104730989123407855654) (lf 7527091320773662916632) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12987084341976450695200) (lf 1117015860944175200) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3227907) (lf 882786895388770324) (lf 3227907) (lf 3227907))) (node (node (lf 14429659287) (lf 12080283715) (lf 14429659287) (lf 14429659287)) (node (lf 11953940565910645915652) (lf 963856087936139292) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1621361843598311524) (lf 14966489108) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3162419) (lf 1062977062656868388) (lf 3162419) (lf 3162419))) (node (node (lf 990879889489084556) (lf 981896882039767116) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 130305886822541) (lf 1117015860944044078) (lf 130305886822541) (lf 130305886822541)) (node (lf 111830139851395719213236274) (lf 1004413780731969604) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3440987) (lf 1062970465587003448) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13745036271623) (lf 107214866432016) (lf 13745036271623) (lf 13745036271623)) (node (lf 1941645) (lf 1008908577555300368) (lf 1941645) (lf 1941645)) (node (lf 104576584825608357357961242) (lf 918836586081779770) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846266589) (lf 8117513223126915891208) (lf 16846266589) (lf 16846266589))) (node (node (lf 1204243) (lf 1008913529384468508) (lf 1204243) (lf 1204243)) (node (lf 1405189058262908952) (lf 83570400428056) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1925349) (lf 1004411577682149384) (lf 1925349) (lf 1925349)) (node (lf 3326221) (lf 111060607123476) (lf 3326221) (lf 3326221))) (node (node (lf 10330428900450345582600) (lf 107214598045750) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 15637995717) (lf 1116978477548830748) (lf 15637995717) (lf 15637995717)) (node (lf 15906726091) (lf 778276) (lf 15906726091) (lf 15906726091)) (node (lf 3350935) (lf 93462515351594) (lf 3350935) (lf 3350935))) (node (node (lf 1269903) (lf 136352529055828) (lf 1269903) (lf 1269903)) (node (lf 131405532684431) (lf 981886985428484154) (lf 131405532684431) (lf 131405532684431)) (node (lf 1675403390463279188) (lf 13289119814) (lf 1675403390463279188) (lf 1675403390463279188)) (node (lf 3228003) (lf 990907372917112892) (lf 3228003) (lf 3228003)))))) (node (node (node (node (node (lf 90117) (lf 3309929) (lf 108864805060676) (lf 90117)) (node (lf 1826967) (lf 117660831318102) (lf 1826967) (lf 1826967)) (node (lf 8781650092016033906830) (lf 113261777895488) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712114405) (lf 1098987173548294214) (lf 16712114405) (lf 16712114405))) (node (node (lf 10268778631) (lf 10939432976) (lf 10268778631) (lf 10268778631)) (node (lf 11142112669538808283150) (lf 119852807749648) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 121510733373595) (lf 9150566947541339553850) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153058959936815324) (lf 666609714691473420) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 5570256915) (lf 12079972387) (lf 5570256915) (lf 5570256915)) (node (lf 67624059232283) (lf 8043699234030272217112) (lf 67624059232283) (lf 67624059232283)) (node (lf 1990887) (lf 14966390792) (lf 1990887) (lf 1990887)) (node (lf 3522833) (lf 134150351650836) (lf 3522833) (lf 3522833))) (node (node (lf 10805780629) (lf 963870386754863158) (lf 10805780629) (lf 10805780629)) (node (lf 1613961) (lf 113261777895470) (lf 1613961) (lf 1613961)) (node (lf 16846250155) (lf 129757338239012) (lf 16846250155) (lf 16846250155)) (node (lf 3506497) (lf 111062083518506) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1138823) (lf 3309941) (lf 111063962566726) (lf 1138823)) (node (lf 15100813465) (lf 918817891967762448) (lf 15100813465) (lf 15100813465)) (node (lf 1089988771729391762) (lf 113261778174030) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130743) (lf 14967079004) (lf 16712130743) (lf 16712130743))) (node (node (lf 11476770955) (lf 837759151089598488) (lf 11476770955) (lf 11476770955)) (node (lf 102816485367955) (lf 810733705034432536) (lf 102816485367955) (lf 102816485367955)) (node (lf 51132995575837) (lf 1008926169741606976) (lf 51132995575837) (lf 51132995575837)) (node (lf 2105583) (lf 909804095509299212) (lf 2105583) (lf 2105583))) (node (node (lf 10182728842672787832836) (lf 113262784528430) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 173727132655674) (lf 927827290380156956) (lf 173727132655674) (lf 173727132655674)) (node (lf 7852564517) (lf 1004410478438940684) (lf 7852564517) (lf 7852564517)) (node (lf 3440927) (lf 129749620293668) (lf 3440927) (lf 3440927))) (node (node (lf 12550627467) (lf 963877535123947578) (lf 12550627467) (lf 12550627467)) (node (lf 129207314800843) (lf 102260219002926) (lf 129207314800843) (lf 129207314800843)) (node (lf 1941709) (lf 909832139498405930) (lf 1941709) (lf 1941709)) (node (lf 3244363) (lf 127555295051826) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483134469) (lf 3506559) (lf 129756465823826) (lf 2483134469)) (node (lf 30239724199943) (lf 100059182383120) (lf 30239724199943) (lf 30239724199943)) (node (lf 12544308438262509764628) (lf 7527109351664846848054) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 13872528070710259515448) (lf 1099005865245966440) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 9887797112474035109892) (lf 107212585173016) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1499191) (lf 819754098428919832) (lf 1499191) (lf 1499191)) (node (lf 794719) (lf 9150566958536455831630) (lf 794719) (lf 794719)) (node (lf 8658034753) (lf 8707773006888699510796) (lf 8658034753) (lf 8658034753))) (node (node (lf 1677910035) (lf 102266662314042) (lf 1677910035) (lf 1677910035)) (node (lf 614467) (lf 1116991674104348700) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 1099000914021089292) (lf 16040911047) (lf 16040911047)) (node (lf 3162411) (lf 1062960569982205988) (lf 3162411) (lf 3162411))) (node (node (lf 85837127663781805736230924) (lf 119857706909760) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 59929625468941) (lf 1117005965339246638) (lf 59929625468941) (lf 59929625468941)) (node (lf 1657395039200723052) (lf 1098983324385181746) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3375445) (lf 13556596792) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2617434119) (lf 89620398407696) (lf 2617434119) (lf 2617434119)) (node (lf 58827831894059) (lf 12080513040) (lf 58827831894059) (lf 58827831894059)) (node (lf 1761433) (lf 963870383332311094) (lf 1761433) (lf 1761433)) (node (lf 2056435) (lf 1062924286098374664) (lf 2056435) (lf 2056435))) (node (node (lf 3154239495) (lf 918823944650850332) (lf 3154239495) (lf 3154239495)) (node (lf 135801968418967) (lf 8264961083723387158552) (lf 135801968418967) (lf 135801968418967)) (node (lf 1153045214564941984) (lf 1564767) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3482023) (lf 81367887446036) (lf 3482023) (lf 3482023))) (node (node (lf 14429905047) (lf 123157383241824) (lf 14429905047) (lf 14429905047)) (node (lf 12027736550504854511682) (lf 7896125283639350624284) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1908965) (lf 122606686879780) (lf 1908965) (lf 1908965)) (node (lf 3424567) (lf 91263492096038) (lf 3424567) (lf 3424567))) (node (node (lf 270351) (lf 1117004870861127756) (lf 270351) (lf 270351)) (node (lf 1062970472097464460) (lf 100067638411318) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16577880275) (lf 945863686705791044) (lf 16577880275) (lf 16577880275)) (node (lf 3342685) (lf 1062957271447273532) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 90119) (lf 3342701) (lf 8707773037675025088580) (lf 90119)) (node (lf 2214830105) (lf 1117012567442522202) (lf 2214830105) (lf 2214830105)) (node (lf 47834460741651) (lf 123157382692928) (lf 47834460741651) (lf 47834460741651)) (node (lf 1117027414004498612) (lf 14966931530) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1122437) (lf 119857706909712) (lf 1122437) (lf 1122437)) (node (lf 91277957943849737030778894) (lf 112155823800336) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 9224371956933029609626) (lf 981896874993221696) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 137455329968348) (lf 76969840771084) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 12013707411) (lf 100066497314862) (lf 12013707411) (lf 12013707411)) (node (lf 67623924883483) (lf 1008889885857841176) (lf 67623924883483) (lf 67623924883483)) (node (lf 1990851) (lf 1062954524547579912) (lf 1990851) (lf 1990851)) (node (lf 3293461) (lf 11140382756) (lf 3293461) (lf 3293461))) (node (node (lf 1269787) (lf 100066497790006) (lf 1269787) (lf 1269787)) (node (lf 1663051) (lf 123157382692910) (lf 1663051) (lf 1663051)) (node (lf 62129722712141) (lf 122606687027238) (lf 62129722712141) (lf 62129722712141)) (node (lf 3195205) (lf 134151828045866) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1204363) (lf 3424633) (lf 129755660517446) (lf 1204363)) (node (lf 319523) (lf 1008889885857349648) (lf 319523) (lf 319523)) (node (lf 64327672045651) (lf 12080513108) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577781943) (lf 15838576703) (lf 16577781943) (lf 16577781943))) (node (node (lf 11476885643) (lf 918817891967852568) (lf 11476885643) (lf 11476885643)) (node (lf 133602945163411) (lf 8264843990133075312664) (lf 133602945163411) (lf 133602945163411)) (node (lf 123709890977997) (lf 1117015860944044096) (lf 123709890977997) (lf 123709890977997)) (node (lf 2056431) (lf 882782497342455820) (lf 2056431) (lf 2056431))) (node (node (lf 99516071190675) (lf 117660831105070) (lf 99516071190675) (lf 99516071190675)) (node (lf 516155) (lf 1008892084880785436) (lf 516155) (lf 516155)) (node (lf 16443613413) (lf 9395757068) (lf 16443613413) (lf 16443613413)) (node (lf 3178789) (lf 120952453562404) (lf 3178789) (lf 3178789))) (node (node (lf 1286173) (lf 1008913531397734458) (lf 1286173) (lf 1286173)) (node (lf 8634058123378647646346) (lf 1116994970222805038) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584211023) (lf 1062954526829281322) (lf 7584211023) (lf 7584211023)) (node (lf 3457357) (lf 111055640952888) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630814725) (lf 107212852977692) (lf 134155183489116) (lf 4630814725)) (node (lf 10847144912192639614982) (lf 119852807602192) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12617996332616565440534) (lf 963870381587300406) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16712130805) (lf 7231754255613330292744) (lf 16712130805) (lf 16712130805))) (node (node (lf 13758472331) (lf 107212853067804) (lf 13758472331) (lf 13758472331)) (node (lf 31339772698647) (lf 927840489486008344) (lf 31339772698647) (lf 31339772698647)) (node (lf 1843423) (lf 119854284357716) (lf 1843423) (lf 1843423)) (node (lf 2105593) (lf 129751768203276) (lf 2105593) (lf 2105593))) (node (node (lf 3691175955) (lf 12080144448) (lf 3691175955) (lf 3691175955)) (node (lf 1663171) (lf 8264961085922410414108) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 122605479100436) (lf 15503777959) (lf 15503777959)) (node (lf 3309867) (lf 15838576676) (lf 3309867) (lf 3309867))) (node (node (lf 88521223348365) (lf 10939662400) (lf 88521223348365) (lf 88521223348365)) (node (lf 130305886871749) (lf 7516880942) (lf 130305886871749) (lf 130305886871749)) (node (lf 8255348851) (lf 778296) (lf 8255348851) (lf 8255348851)) (node (lf 3408215) (lf 14093533240) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11208302727) (lf 10939121680) (lf 11208302727) (lf 11208302727)) (node (lf 12550758539) (lf 963870381587218448) (lf 12550758539) (lf 12550758539)) (node (lf 16711950489) (lf 102260219052090) (lf 16711950489) (lf 16711950489)) (node (lf 16846315739) (lf 9002893888271801679880) (lf 16846315739) (lf 16846315739))) (node (node (lf 113259295359110) (lf 927848736091652124) (lf 113259295359110) (lf 113259295359110)) (node (lf 1107989974220062870) (lf 837753101091291160) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 876647) (lf 122604673597448) (lf 876647) (lf 876647)) (node (lf 3227913) (lf 990873288056438804) (lf 3227913) (lf 3227913))) (node (node (lf 31337759301641) (lf 136351522422819) (lf 31337759301641) (lf 31337759301641)) (node (lf 14430101703) (lf 9150503880653881835548) (lf 14430101703) (lf 14430101703)) (node (lf 7315742795) (lf 14965768228) (lf 7315742795) (lf 7315742795)) (node (lf 3178809) (lf 11140562982) (lf 3178809) (lf 3178809))) (node (node (lf 86441664369572614215221262) (lf 1008919579315667022) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 61028197556295) (lf 100067638640694) (lf 61028197556295) (lf 61028197556295)) (node (lf 16309182643) (lf 1044942878508122180) (lf 16309182643) (lf 16309182643)) (node (lf 3440993) (lf 990902974870536252) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 548875) (lf 3457393) (lf 129755526299716) (lf 548875)) (node (lf 2214797329) (lf 1117015865977405536) (lf 2214797329) (lf 2214797329)) (node (lf 102157552558725185994768402) (lf 112162266316876) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147479) (lf 1098989372571549770) (lf 8121147479) (lf 8121147479))) (node (node (lf 2885787659) (lf 10939662352) (lf 2885787659) (lf 2885787659)) (node (lf 11289668611578869858322) (lf 136347495596048) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 53332555817037) (lf 981897974504865856) (lf 53332555817037) (lf 53332555817037)) (node (lf 1056879) (lf 990868890009763852) (lf 1056879) (lf 1056879))) (node (node (lf 12013756563) (lf 4295344163) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124557991190806554) (lf 1008889886931681304) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 7315726437) (lf 1004384090159480844) (lf 7315726437) (lf 7315726437)) (node (lf 3490073) (lf 97860561813540) (lf 3490073) (lf 3490073))) (node (node (lf 3959644179) (lf 102265520652346) (lf 3959644179) (lf 3959644179)) (node (lf 99739700883462732043010058) (lf 100059853537326) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1639370194860933196) (lf 14966636582) (lf 1639370194860933196) (lf 1639370194860933196)) (node (lf 3342661) (lf 990889780730888242) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597587) (lf 3187075) (lf 127556905664586) (lf 1597587)) (node (lf 1400995) (lf 85766202163216) (lf 1400995) (lf 1400995)) (node (lf 64327135158293) (lf 117659824685142) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528440393833) (lf 16376127604) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1155085) (lf 927848735823216664) (lf 1155085) (lf 1155085)) (node (lf 8929043885775664726162) (lf 819738698689396760) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121510733389981) (lf 1008918473160163404) (lf 121510733389981) (lf 121510733389981)) (node (lf 2023647) (lf 1062926485121630220) (lf 2023647) (lf 2023647))) (node (node (lf 99516071190661) (lf 123151745310766) (lf 99516071190661) (lf 99516071190661)) (node (lf 1564855) (lf 837768497206870044) (lf 1564855) (lf 1564855)) (node (lf 1892455) (lf 945860934504169484) (lf 1892455) (lf 1892455)) (node (lf 3309861) (lf 945863679390810148) (lf 3309861) (lf 3309861))) (node (node (lf 51129237020685) (lf 112155286831139) (lf 51129237020685) (lf 51129237020685)) (node (lf 59928551710789) (lf 119852807749678) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943823) (lf 891817741525762098) (lf 16040943823) (lf 16040943823)) (node (lf 3490127) (lf 129749620326456) (lf 3490127) (lf 3490127)))) (node (node (node (lf 10000375941) (lf 107214866432035) (lf 8707854110164899299410) (lf 10000375941)) (node (lf 127005875298439) (lf 102266661453840) (lf 127005875298439) (lf 127005875298439)) (node (lf 16577650899) (lf 1116992771199598646) (lf 16577650899) (lf 16577650899)) (node (lf 17249018089) (lf 74770549080072) (lf 17249018089) (lf 17249018089))) (node (node (lf 918820095354028164) (lf 107214464581660) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 65424633258023) (lf 98966247964696) (lf 65424633258023) (lf 65424633258023)) (node (lf 1843297) (lf 136347495825492) (lf 1843297) (lf 1843297)) (node (lf 3187075) (lf 9003001976861882023948) (lf 3187075) (lf 3187075))) (node (node (lf 10268893331) (lf 112163273736268) (lf 10268893331) (lf 10268893331)) (node (lf 11953940565911115702338) (lf 8264979100320919928860) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 66528037642341) (lf 1004413777510744084) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457327) (lf 1098993765584617508) (lf 3457327) (lf 3457327))) (node (node (lf 720662262378037388) (lf 112161125466188) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 130305886871693) (lf 1008926169741606958) (lf 130305886871693) (lf 130305886871693)) (node (lf 8255332435) (lf 778300) (lf 8255332435) (lf 8255332435)) (node (lf 3539287) (lf 16375513144) (lf 3539287) (lf 3539287)))) (node (node (node (lf 13356032135) (lf 100066497314832) (lf 13356032135) (lf 13356032135)) (node (lf 1400973) (lf 918836583665713168) (lf 1400973) (lf 1400973)) (node (lf 51133398278219) (lf 7896125300132025040954) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846119099) (lf 127552476479496) (lf 16846119099) (lf 16846119099))) (node (node (lf 1224996691971784716) (lf 981874339434151964) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 66524279136281) (lf 963853888912883736) (lf 66524279136281) (lf 66524279136281)) (node (lf 942115) (lf 1004400582565707784) (lf 942115) (lf 942115)) (node (lf 3178765) (lf 1098959680723976212) (lf 3178765) (lf 3178765))) (node (node (lf 10330428900450345598996) (lf 837769597188259894) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 127008023109831) (lf 1116978477548601372) (lf 127008023109831) (lf 127008023109831)) (node (lf 7181262891) (lf 111063492804644) (lf 7181262891) (lf 7181262891)) (node (lf 3178813) (lf 129753513033766) (lf 3178813) (lf 3178813))) (node (node (lf 1564833) (lf 123158389325908) (lf 1564833) (lf 1564833)) (node (lf 131405532717255) (lf 927843789899939898) (lf 131405532717255) (lf 131405532717255)) (node (lf 1675405039932162148) (lf 1099000917779185732) (lf 1675405039932162148) (lf 1675405039932162148)) (node (lf 3539297) (lf 15570108476) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1138821) (lf 3424627) (lf 9002956971651933814852) (lf 1138821)) (node (lf 6509830161) (lf 98966247243792) (lf 6509830161) (lf 6509830161)) (node (lf 133605092909203) (lf 112162266546252) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986798647) (lf 14966997074) (lf 7986798647) (lf 7986798647))) (node (node (lf 5033385995) (lf 878287699444989976) (lf 5033385995) (lf 5033385995)) (node (lf 92487031319406406267060242) (lf 1117012562409111568) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 51133398229021) (lf 7516880960) (lf 51133398229021) (lf 51133398229021)) (node (lf 974959) (lf 801717703512834060) (lf 974959) (lf 974959))) (node (node (lf 1220629) (lf 112161125400622) (lf 1220629) (lf 1220629)) (node (lf 1126004372998078618) (lf 819740897712652316) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7852630117) (lf 860280996711710732) (lf 7852630117) (lf 7852630117)) (node (lf 3473693) (lf 111055640920100) (lf 3473693) (lf 3473693))) (node (node (lf 12550643867) (lf 927843788759089210) (lf 12550643867) (lf 12550643867)) (node (lf 129206509478091) (lf 100063074762798) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906726093) (lf 860285396771553322) (lf 15906726093) (lf 15906726093)) (node (lf 3293511) (lf 108863597101106) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409359877) (lf 3383707) (lf 8707854105766852788298) (lf 1409359877)) (node (lf 1315106069256880132) (lf 1008892084880637968) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 64327135043605) (lf 123157382824032) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306077753) (lf 1004423677276291154) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 42332338626565) (lf 981891931351760920) (lf 42332338626565) (lf 42332338626565)) (node (lf 12148162708) (lf 83568521232408) (lf 12148162708) (lf 12148162708)) (node (lf 15101304989) (lf 1008918474234003532) (lf 15101304989) (lf 15101304989)) (node (lf 9445859000902036996286) (lf 8707745985290935238668) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 810731505810817156) (lf 136347495284771) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11806492703664705568800) (lf 963869286773473308) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7986798631) (lf 1044957718492545036) (lf 7986798631) (lf 7986798631)) (node (lf 3227943) (lf 1098986069003108388) (lf 3227943) (lf 3227943))) (node (node (lf 85837127537679366701088780) (lf 10939433024) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 59928551710733) (lf 112155823800366) (lf 59928551710733) (lf 59928551710733)) (node (lf 70926084186217) (lf 14966734898) (lf 70926084186217) (lf 70926084186217)) (node (lf 3227987) (lf 990899676335603768) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1105927) (lf 112161125400643) (lf 1105927) (lf 1105927)) (node (lf 1908873) (lf 12080283664) (lf 1908873) (lf 1908873)) (node (lf 1843415) (lf 963870381587464246) (lf 1843415) (lf 1843415)) (node (lf 8255332411) (lf 97865662087176) (lf 8255332411) (lf 8255332411))) (node (node (lf 3154255887) (lf 878304192388087836) (lf 3154255887) (lf 3154255887)) (node (lf 93696104730989123407855638) (lf 7600878297068635340824) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12987084341976450695200) (lf 105013293342740) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3285391) (lf 9932406804) (lf 3285391) (lf 3285391))) (node (node (lf 12282159251) (lf 13087703124) (lf 12282159251) (lf 12282159251)) (node (lf 97926681115943859833552900) (lf 1008892084880932892) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16712016103) (lf 1004418175557320724) (lf 16712016103) (lf 16712016103)) (node (lf 3195187) (lf 1099005860212703268) (lf 3195187) (lf 3195187))) (node (node (lf 990878240020267148) (lf 1008918477656555596) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 130306960629901) (lf 136347495825454) (lf 130306960629901) (lf 130306960629901)) (node (lf 16577896691) (lf 13153894463) (lf 16577896691) (lf 16577896691)) (node (lf 3473755) (lf 1062977062656868408) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13745036271621) (lf 10939269136) (lf 13745036271621) (lf 13745036271621)) (node (lf 15839084684) (lf 1116994970222805008) (lf 15839084684) (lf 15839084684)) (node (lf 104576584825608357357895706) (lf 9150503897146556252218) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17248985325) (lf 9002956938666584981512) (lf 17248985325) (lf 17248985325))) (node (node (lf 1543675923) (lf 89620667564060) (lf 1543675923) (lf 1543675923)) (node (lf 1531963) (lf 1116976278525181976) (lf 1531963) (lf 1531963)) (node (lf 1990885) (lf 909832137216704520) (lf 1990885) (lf 1990885)) (node (lf 3375377) (lf 115458653700116) (lf 3375377) (lf 3375377))) (node (node (lf 84122774184073) (lf 918834390481076278) (lf 84122774184073) (lf 84122774184073)) (node (lf 13356277897) (lf 100067638165550) (lf 13356277897) (lf 13356277897)) (node (lf 15906726059) (lf 1826852) (lf 15906726059) (lf 15906726059)) (node (lf 3375425) (lf 11408965674) (lf 3375425) (lf 3375425))) (node (node (lf 1564827) (lf 981902379597906006) (lf 1564827) (lf 1564827)) (node (lf 1071978770998051014) (lf 1008908583192756282) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1675405039932047444) (lf 13288333382) (lf 1675405039932047444) (lf 1675405039932047444)) (node (lf 3309923) (lf 1098993765584617532) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 155653) (lf 3342697) (lf 111063828348996) (lf 155653)) (node (lf 1564815) (lf 1008926176385433690) (lf 1564815) (lf 1564815)) (node (lf 1728595) (lf 12080283712) (lf 1728595) (lf 1728595)) (node (lf 16712114357) (lf 1099000917913403462) (lf 16712114357) (lf 16712114357))) (node (node (lf 1122439) (lf 13086916624) (lf 1122439) (lf 1122439)) (node (lf 11142328850567594852390) (lf 123151745286160) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 9224371956933029675210) (lf 1116994970223247418) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 140754267570412) (lf 81373255860236) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 5570453523) (lf 12080930862) (lf 5570453523) (lf 5570453523)) (node (lf 32439015923739) (lf 8265060162915189489688) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892547) (lf 945860934235734024) (lf 1892547) (lf 1892547)) (node (lf 3178773) (lf 8560235087493820203028) (lf 3178773) (lf 3178773))) (node (node (lf 10268876937) (lf 963877534855512118) (lf 10268876937) (lf 10268876937)) (node (lf 15637979273) (lf 12080283694) (lf 15637979273) (lf 15637979273)) (node (lf 15772246187) (lf 134153237332004) (lf 15772246187) (lf 15772246187)) (node (lf 3522881) (lf 115460130095146) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1204359) (lf 3342709) (lf 115462009143366) (lf 1204359)) (node (lf 123156108116120) (lf 83568521052176) (lf 123156108116120) (lf 123156108116120)) (node (lf 1089990970752647314) (lf 117659824472148) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880279) (lf 15570821224) (lf 16577880279) (lf 16577880279))) (node (node (lf 13624254603) (lf 878304192119652376) (lf 13624254603) (lf 13624254603)) (node (lf 133603213615283) (lf 6715317487938654404632) (lf 133603213615283) (lf 133603213615283)) (node (lf 12839366271999406669900) (lf 119854284357696) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 2105567) (lf 9395699724) (lf 2105567) (lf 2105567))) (node (node (lf 10182981044251920580612) (lf 10939433006) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 173726931304476) (lf 85767544487964) (lf 173726931304476) (lf 173726931304476)) (node (lf 6778560549) (lf 891817738975625228) (lf 6778560549) (lf 6778560549)) (node (lf 3473695) (lf 134148203675684) (lf 3473695) (lf 3473695))) (node (node (lf 14698111115) (lf 981886984287633466) (lf 14698111115) (lf 14698111115)) (node (lf 8634058124478226456770) (lf 963872580610506798) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1957999) (lf 12819185706) (lf 1957999) (lf 1957999)) (node (lf 3342667) (lf 129754318340146) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630618117) (lf 3539327) (lf 134154512400466) (lf 4630618117)) (node (lf 56628540203047) (lf 102258474074128) (lf 56628540203047) (lf 56628540203047)) (node (lf 1761367) (lf 918834384642506806) (lf 1761367) (lf 1761367)) (node (lf 13872496543863466164280) (lf 1099008064269221996) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 9887797112474236461060) (lf 1116982327987077144) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 31339772796967) (lf 837768496938434584) (lf 31339772796967) (lf 31339772796967)) (node (lf 778331) (lf 1008923970718318676) (lf 778331) (lf 778331)) (node (lf 8657969249) (lf 115458116829196) (lf 8657969249) (lf 8657969249))) (node (node (lf 1677910023) (lf 102266661527610) (lf 1677910023) (lf 1677910023)) (node (lf 680003) (lf 819740898383806492) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 122605478903828) (lf 16040911015) (lf 16040911015)) (node (lf 3195179) (lf 14093533220) (lf 3195179) (lf 3195179))) (node (node (lf 86322065875085) (lf 119859854393408) (lf 86322065875085) (lf 86322065875085)) (node (lf 12249124504285601153092) (lf 117653516222510) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1657395039200723048) (lf 107764957872184) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3391829) (lf 990902974870536248) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4765048839) (lf 107212584452112) (lf 4765048839) (lf 4765048839)) (node (lf 10994736881380318601250) (lf 136351522422800) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 16711868569) (lf 9150593966940080570422) (lf 16711868569) (lf 16711868569)) (node (lf 2056427) (lf 107761266884616) (lf 2056427) (lf 2056427))) (node (node (lf 5301985295) (lf 918820090991370268) (lf 5301985295) (lf 5301985295)) (node (lf 855784546461073558) (lf 819738702581776408) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 843877) (lf 860264503768612872) (lf 843877) (lf 843877)) (node (lf 3383707) (lf 882786895388934164) (lf 3383707) (lf 3383707))) (node (node (lf 7896026202252887867526) (lf 123158390014048) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12027664488512300269574) (lf 8043699236229295472668) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 2040041) (lf 122606955348004) (lf 2040041) (lf 2040041)) (node (lf 3473719) (lf 11140530214) (lf 3473719) (lf 3473719))) (node (node (lf 221207) (lf 113262784577614) (lf 221207) (lf 221207)) (node (lf 8707854107422429315212) (lf 963870387895713846) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577880243) (lf 1004418178778546244) (lf 16577880243) (lf 16577880243)) (node (lf 3318163) (lf 1098986069003108412) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 155655) (lf 3285391) (lf 115461874925636) (lf 155655)) (node (lf 2214830097) (lf 123156241973344) (lf 2214830097) (lf 2214830097)) (node (lf 63228026200147) (lf 12080513088) (lf 63228026200147) (lf 63228026200147)) (node (lf 2023543) (lf 1004418179181199434) (lf 2023543) (lf 2023543))) (node (node (lf 1253513) (lf 119859854393360) (lf 1253513) (lf 1253513)) (node (lf 1466419) (lf 1117004865827602448) (lf 1466419) (lf 1466419)) (node (lf 9224371956382669815962) (lf 1008918473160097856) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 140753864851676) (lf 882782497342259212) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 14161191059) (lf 107214597963822) (lf 14161191059) (lf 14161191059)) (node (lf 94902964506261946789871642) (lf 83570400591896) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1990819) (lf 1062972116733624328) (lf 1990819) (lf 1990819)) (node (lf 3326229) (lf 93462515236900) (lf 3326229) (lf 3326229))) (node (node (lf 1946378259) (lf 107214598438966) (lf 1946378259) (lf 1946378259)) (node (lf 50033081294923) (lf 12080513070) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129722662989) (lf 1004410480183771174) (lf 62129722662989) (lf 62129722662989)) (node (lf 3227973) (lf 97860561862706) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335435) (lf 3449251) (lf 134153707094086) (lf 1335435)) (node (lf 352291) (lf 1116976278524854288) (lf 352291) (lf 352291)) (node (lf 51132995624981) (lf 136351522422868) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577650871) (lf 15839256684) (lf 16577650871) (lf 16577650871))) (node (node (lf 13624369291) (lf 918823944382414872) (lf 13624369291) (lf 13624369291)) (node (lf 133603213598867) (lf 702645112269930520) (lf 133603213598867) (lf 133603213598867)) (node (lf 15101305051) (lf 136347495825472) (lf 15101305051) (lf 15101305051)) (node (lf 2056415) (lf 9395732492) (lf 2056415) (lf 2056415))) (node (node (lf 99516339626131) (lf 119859854393390) (lf 99516339626131) (lf 99516339626131)) (node (lf 516151) (lf 85769423536156) (lf 516151) (lf 516151)) (node (lf 15906676933) (lf 12818939916) (lf 15906676933) (lf 15906676933)) (node (lf 3195173) (lf 129749620326436) (lf 3195173) (lf 3195173))) (node (node (lf 33537051025429) (lf 102265521045562) (lf 33537051025429) (lf 33537051025429)) (node (lf 8634058124478159274122) (lf 112155286831150) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584210991) (lf 1098983323848310826) (lf 7584210991) (lf 7584210991)) (node (lf 3359055) (lf 491576) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9463472261) (lf 89620667195420) (lf 129757942218856) (lf 9463472261)) (node (lf 12282290311) (lf 123151745138704) (lf 12282290311) (lf 12282290311)) (node (lf 12618104422856248672278) (lf 981884780365217846) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130793) (lf 76974940848136) (lf 16712130793) (lf 16712130793))) (node (node (lf 10537246853) (lf 98966515769372) (lf 10537246853) (lf 10537246853)) (node (lf 65424767508519) (lf 98966247735320) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827035) (lf 1117012562409111636) (lf 1827035) (lf 1827035)) (node (lf 2105569) (lf 134149814779916) (lf 2105569) (lf 2105569))) (node (node (lf 5838659603) (lf 13087703104) (lf 5838659603) (lf 5838659603)) (node (lf 1728707) (lf 9150404801462079504412) (lf 1728707) (lf 1728707)) (node (lf 9076870068535266164902) (lf 882810540257738772) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359023) (lf 16375513124) (lf 3359023) (lf 3359023))) (node (node (lf 121506840682645) (lf 13087146048) (lf 121506840682645) (lf 121506840682645)) (node (lf 112713566560397) (lf 136347495596078) (lf 112713566560397) (lf 112713566560397)) (node (lf 7852679251) (lf 1826872) (lf 7852679251) (lf 7852679251)) (node (lf 3424599) (lf 14764703800) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13355786375) (lf 13086605328) (lf 13355786375) (lf 13355786375)) (node (lf 15772115115) (lf 981884780365135888) (lf 15772115115) (lf 15772115115)) (node (lf 2039961) (lf 1008908577555349562) (lf 2039961) (lf 2039961)) (node (lf 16846315707) (lf 111059801817096) (lf 16846315707) (lf 16846315707))) (node (node (lf 9346855575561) (lf 107212853379100) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653868811560468630) (lf 9150422813661565763608) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942183) (lf 1004393985495842824) (lf 942183) (lf 942183)) (node (lf 3260681) (lf 1098959680723943444) (lf 3260681) (lf 3260681))) (node (node (lf 31337759285257) (lf 136351522775160) (lf 31337759285257) (lf 31337759285257)) (node (lf 15503843527) (lf 981870486714220572) (lf 15503843527) (lf 15503843527)) (node (lf 7315742763) (lf 107764957872164) (lf 7315742763) (lf 7315742763)) (node (lf 3277113) (lf 1062940778772791334) (lf 3277113) (lf 3277113))) (node (node (lf 1319067) (lf 113262784806990) (lf 1319067) (lf 1319067)) (node (lf 43435743043599) (lf 1116992775226589238) (lf 43435743043599) (lf 43435743043599)) (node (lf 2007157) (lf 1062957277017636932) (lf 2007157) (lf 2007157)) (node (lf 3473761) (lf 1062960569982206012) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 548883) (lf 3482023) (lf 134153572876356) (lf 548883)) (node (lf 4362346521) (lf 136350381572208) (lf 4362346521) (lf 4362346521)) (node (lf 102158438020455122562727954) (lf 963882482523619404) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147447) (lf 1099000918181838922) (lf 8121147447) (lf 8121147447))) (node (node (lf 5033271307) (lf 13087146000) (lf 5033271307) (lf 5033271307)) (node (lf 11289920815357227327522) (lf 981902372551442448) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 53332555816989) (lf 1117005965339246656) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056863) (lf 747674507984289804) (lf 1056863) (lf 1056863))) (node (node (lf 14161240211) (lf 10939269166) (lf 14161240211) (lf 14161240211)) (node (lf 102816351084699) (lf 9150593950447406153752) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852597349) (lf 105012755988492) (lf 7852597349) (lf 7852597349)) (node (lf 3522841) (lf 11945787428) (lf 3522841) (lf 3522841))) (node (node (lf 6107389979) (lf 107214866481210) (lf 6107389979) (lf 6107389979)) (node (lf 99740291179273090748661770) (lf 918834384642424878) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1639371844329701452) (lf 1004418176765280294) (lf 1639371844329701452) (lf 1639371844329701452)) (node (lf 3162439) (lf 1062947375842558002) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 129755928952906) (lf 7158066364012550996100)) (node (lf 1466531) (lf 918820090991050768) (lf 1466531) (lf 1466531)) (node (lf 64327672045637) (lf 1008926175378800730) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528440393785) (lf 16375513183) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 15944059559947) (lf 107212584943640) (lf 15944059559947) (lf 15944059559947)) (node (lf 8929061900174174208146) (lf 837753097467314200) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14832853149) (lf 112157702914124) (lf 14832853149) (lf 14832853149)) (node (lf 2023615) (lf 7453367388276404027404) (lf 2023615) (lf 2023615))) (node (node (lf 99516339626117) (lf 123158389325870) (lf 99516339626117) (lf 99516339626117)) (node (lf 70922862567481) (lf 98966516006940) (lf 70922862567481) (lf 70922862567481)) (node (lf 7986815079) (lf 1004418175020449804) (lf 7986815079) (lf 7986815079)) (node (lf 3326245) (lf 990899676335603748) (lf 3326245) (lf 3326245))) (node (node (lf 51131384569877) (lf 112161125400640) (lf 51131384569877) (lf 51131384569877)) (node (lf 42336231399437) (lf 123151745286190) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911055) (lf 909832140035276850) (lf 16040911055) (lf 16040911055)) (node (lf 3539279) (lf 909834881834975288) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13221601413) (lf 13086752803) (lf 8707908158857985982556) (lf 13221601413)) (node (lf 1035927981061849222) (lf 12080119824) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14430134423) (lf 918834385179476022) (lf 14430134423) (lf 14430134423)) (node (lf 1153058410315284712) (lf 74770817515528) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1171471) (lf 819744752848519196) (lf 1171471) (lf 1171471)) (node (lf 65424633258007) (lf 1116991673835913240) (lf 65424633258007) (lf 65424633258007)) (node (lf 1585337444088922204) (lf 1117010363386036310) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3195139) (lf 81367618846740) (lf 3195139) (lf 3195139))) (node (node (lf 10268893319) (lf 113262785364046) (lf 10268893319) (lf 10268893319)) (node (lf 11953868503918561476612) (lf 918820090991345692) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 13282196226605860044900) (lf 12819005460) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3506479) (lf 1062970465587003428) (lf 3506479) (lf 3506479))) (node (node (lf 8117288054694580748428) (lf 112163272949836) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 130306960629957) (lf 1117012562409111598) (lf 130306960629957) (lf 130306960629957)) (node (lf 8255332403) (lf 129749620613180) (lf 8255332403) (lf 8255332403)) (node (lf 3359067) (lf 990907372917112888) (lf 3359067) (lf 3359067)))) (node (node (node (lf 7305658333200028598407) (lf 107214597963792) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1941675) (lf 102260219002896) (lf 1941675) (lf 1941675)) (node (lf 104576584825608357357961290) (lf 8043699252721969889338) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16846332141) (lf 129751499767816) (lf 16846332141) (lf 16846332141))) (node (node (lf 1224996691971784712) (lf 981891931620196380) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 66524816023577) (lf 981868287690801176) (lf 66524816023577) (lf 66524816023577)) (node (lf 106994141370981130044981282) (lf 882810539452432392) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244301) (lf 107762072190996) (lf 3244301) (lf 3244301))) (node (node (lf 10330428896601853558792) (lf 878304194132918326) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8486466157489704943750) (lf 8265123215508996046876) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040960235) (lf 122609103093796) (lf 16040960235) (lf 16040960235)) (node (lf 3244349) (lf 801734196187250730) (lf 3244349) (lf 3244349))) (node (node (lf 1826977) (lf 10939662420) (lf 1826977) (lf 1826977)) (node (lf 113813078204559) (lf 102266661666874) (lf 113813078204559) (lf 113813078204559)) (node (lf 1675405039932162132) (lf 909835989198389318) (lf 1675405039932162132) (lf 1675405039932162132)) (node (lf 3162467) (lf 15838576700) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1204357) (lf 3178869) (lf 8707854102468317904964) (lf 1204357)) (node (lf 6510092321) (lf 819738698689216528) (lf 6510092321) (lf 6510092321)) (node (lf 133605361344659) (lf 1117004869854494796) (lf 133605361344659) (lf 133605361344659)) (node (lf 7986667575) (lf 14764703807) (lf 7986667575) (lf 7986667575))) (node (node (lf 5033517067) (lf 89620398587928) (lf 5033517067) (lf 5033517067)) (node (lf 102816619602099) (lf 1117015860944044048) (lf 102816619602099) (lf 102816619602099)) (node (lf 53332555767885) (lf 136347495596096) (lf 53332555767885) (lf 53332555767885)) (node (lf 115457138689183988937637950) (lf 97865930522636) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 46731190509587) (lf 112163272884270) (lf 46731190509587) (lf 46731190509587)) (node (lf 1126004372998013082) (lf 837755296490569756) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7315693637) (lf 860285394758287372) (lf 7315693637) (lf 7315693637)) (node (lf 3490077) (lf 458788) (lf 3490077) (lf 3490077))) (node (node (lf 14698127515) (lf 927848738104918074) (lf 14698127515) (lf 14698127515)) (node (lf 129207314784459) (lf 1116992771199516718) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906676941) (lf 105014769418282) (lf 15906676941) (lf 15906676941)) (node (lf 3342663) (lf 7748524321546269409330) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483101701) (lf 3408255) (lf 8707908148962381332554) (lf 2483101701)) (node (lf 1315106069256880132) (lf 85769423388688) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12544308438262509879364) (lf 1117015864970772576) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 70926621024313) (lf 1062972121699680338) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 42333143965709) (lf 1008895936929988632) (lf 42333143965709) (lf 42333143965709)) (node (lf 16376045746) (lf 1008889885857529880) (lf 16376045746) (lf 16376045746)) (node (lf 14832738461) (lf 9150593979034708475980) (lf 14832738461) (lf 14832738461)) (node (lf 2105473) (lf 108861046964236) (lf 2105473) (lf 2105473))) (node (node (lf 810733704834072708) (lf 136350381572142) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1597507) (lf 981883685282988060) (lf 1597507) (lf 1597507)) (node (lf 6912794663) (lf 1062954524816015372) (lf 6912794663) (lf 6912794663)) (node (lf 3260711) (lf 13288128548) (lf 3260711) (lf 3260711))) (node (node (lf 85837127663781805736280084) (lf 13086916672) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 59929625468997) (lf 1008918473160097838) (lf 59929625468997) (lf 59929625468997)) (node (lf 13577380161132323242088) (lf 945860937054306354) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3277139) (lf 1062957271447273528) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1543577607) (lf 13086916643) (lf 1543577607) (lf 1543577607)) (node (lf 15570616456) (lf 117659824472080) (lf 15570616456) (lf 15570616456)) (node (lf 16711950551) (lf 1008906378532257846) (lf 16711950551) (lf 16711950551)) (node (lf 8255266907) (lf 9127264264) (lf 8255266907) (lf 8255266907))) (node (node (lf 5301739535) (lf 89620667170844) (lf 5301739535) (lf 5301739535)) (node (lf 93696104730989123407757334) (lf 819738700702728216) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1585337444088922144) (lf 12818571320) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3293443) (lf 945837291111481364) (lf 3293443) (lf 3293443))) (node (node (lf 14429642899) (lf 117660831875158) (lf 14429642899) (lf 14429642899)) (node (lf 13758931077) (lf 85769423683612) (lf 13758931077) (lf 13758931077)) (node (lf 16712016103) (lf 1004423673115541524) (lf 16712016103) (lf 16712016103)) (node (lf 3227955) (lf 1099008059235991588) (lf 3227955) (lf 3227955))) (node (node (lf 990879889489035404) (lf 1008918479804039244) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1062970472097464516) (lf 837769598329110582) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16846332147) (lf 13154902084) (lf 16846332147) (lf 16846332147)) (node (lf 3490139) (lf 909834881834975292) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1188959098322862084) (lf 13086752784) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 25841409253391) (lf 112155286831120) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510733439179) (lf 1008908577555513402) (lf 121510733439179) (lf 121510733439179)) (node (lf 17248985309) (lf 9003001974662858768392) (lf 17248985309) (lf 17248985309))) (node (node (lf 3422724115) (lf 107212853608476) (lf 3422724115) (lf 3422724115)) (node (lf 33539064487979) (lf 7600977376260437671960) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876163) (lf 1004413776705437704) (lf 1876163) (lf 1876163)) (node (lf 3440913) (lf 120956211920916) (lf 3440913) (lf 3440913))) (node (node (lf 10268893333) (lf 918841538581725238) (lf 10268893333) (lf 10268893333)) (node (lf 1908935) (lf 102266661453870) (lf 1908935) (lf 1908935)) (node (lf 16040943819) (lf 122609640030244) (lf 16040943819) (lf 16040943819)) (node (lf 3408193) (lf 11408998442) (lf 3408193) (lf 3408193))) (node (node (lf 1826971) (lf 1008923975214694486) (lf 1826971) (lf 1826971)) (node (lf 999912930287337614) (lf 102266661896250) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16712114419) (lf 14966898758) (lf 16712114419) (lf 16712114419)) (node (lf 3342691) (lf 1062970465587003452) (lf 3342691) (lf 3342691)))))) (node (node (node (node (node (lf 286725) (lf 3178861) (lf 7748542345840383574084) (lf 286725)) (node (lf 8191210140627507527822) (lf 119857707090010) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 50033618231379) (lf 117659824472128) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641205941) (lf 13557555274) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10268778629) (lf 117658683621392) (lf 10268778629) (lf 10268778629)) (node (lf 11142328850567594852366) (lf 7516717072) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8191345281055680184474) (lf 112155823800384) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 140754267570396) (lf 8707529812508821061644) (lf 140754267570396) (lf 140754267570396))) (node (node (lf 10134659219) (lf 12080144430) (lf 10134659219) (lf 10134659219)) (node (lf 67623924949035) (lf 918817894384107544) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990891) (lf 1004418174752014344) (lf 1990891) (lf 1990891)) (node (lf 3195157) (lf 8707854076080038838292) (lf 3195157) (lf 3195157))) (node (node (lf 10805780617) (lf 981891933365026870) (lf 10805780617) (lf 10805780617)) (node (lf 1908873) (lf 117659824472110) (lf 1908873) (lf 1908873)) (node (lf 9224444023324234301610) (lf 134155384815652) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3547567) (lf 120957688315946) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335431) (lf 3252619) (lf 120959567364166) (lf 1335431)) (node (lf 1335331) (lf 963853888912556048) (lf 1335331) (lf 1335331)) (node (lf 8929206034056095482002) (lf 119858847760468) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880247) (lf 15570108511) (lf 16577880247) (lf 16577880247))) (node (node (lf 11476787339) (lf 89620398735384) (lf 11476787339) (lf 11476787339)) (node (lf 102816619585683) (lf 702645109048705048) (lf 102816619585683) (lf 102816619585683)) (node (lf 105180088500219139439820828) (lf 1117012562409111616) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 2105535) (lf 990868890009927692) (lf 2105535) (lf 2105535))) (node (node (lf 10182981046450943836164) (lf 13086916654) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1564735) (lf 963856087935991836) (lf 1564735) (lf 1564735)) (node (lf 16443580645) (lf 1004411577950584844) (lf 16443580645) (lf 16443580645)) (node (lf 3490079) (lf 107756703416356) (lf 3490079) (lf 3490079))) (node (node (lf 14698373275) (lf 981891933633462330) (lf 14698373275) (lf 14698373275)) (node (lf 8043708269824413548682) (lf 1008908577555300398) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584211051) (lf 11409285162) (lf 7584211051) (lf 7584211051)) (node (lf 3375437) (lf 107756703416376) (lf 3375437) (lf 3375437)))) (node (node (node (lf 2483200005) (lf 10939293712) (lf 127558113624156) (lf 2483200005)) (node (lf 10846928735012479320070) (lf 4295344144) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 47834326425623) (lf 927841584031465526) (lf 47834326425623) (lf 47834326425623)) (node (lf 13872528070710259417144) (lf 5460866824533992112136) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10537246859) (lf 1116999920173121560) (lf 10537246859) (lf 10537246859)) (node (lf 31339772796951) (lf 98966247571480) (lf 31339772796951) (lf 31339772796951)) (node (lf 778327) (lf 117655261069396) (lf 778327) (lf 778327)) (node (lf 8657969217) (lf 120955675049996) (lf 8657969217) (lf 8657969217))) (node (node (lf 3691192343) (lf 12080119843) (lf 3691192343) (lf 3691192343)) (node (lf 1614019) (lf 7527091322972686172188) (lf 1614019) (lf 1614019)) (node (lf 16577781959) (lf 1004393986301149204) (lf 16577781959) (lf 16577781959)) (node (lf 3244331) (lf 14764703780) (lf 3244331) (lf 3244331))) (node (node (lf 121506572230805) (lf 123156241842240) (lf 121506572230805) (lf 121506572230805)) (node (lf 12249052438445024641036) (lf 119852807913518) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1657395039200706664) (lf 122608834625592) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3424597) (lf 1044946171204288568) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9597689991) (lf 89620666875920) (lf 9597689991) (lf 9597689991)) (node (lf 10994736874783047434250) (lf 100059853537296) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 2040033) (lf 1116992771199991862) (lf 2040033) (lf 2040033)) (node (lf 2056411) (lf 7748515291257270468616) (lf 2056411) (lf 2056411))) (node (node (lf 13892706443) (lf 918841536836894748) (lf 13892706443) (lf 13892706443)) (node (lf 1107989974220161190) (lf 837753097870065688) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 876645) (lf 1004379691844468744) (lf 876645) (lf 876645)) (node (lf 3178761) (lf 9932570644) (lf 3178761) (lf 3178761))) (node (node (lf 1253401) (lf 12080930928) (lf 1253401) (lf 1253401)) (node (lf 12027736546106338197510) (lf 8265060165114212745244) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925227) (lf 105015306240036) (lf 1925227) (lf 1925227)) (node (lf 3506487) (lf 882796790993616934) (lf 3506487) (lf 3506487))) (node (node (lf 221199) (lf 963883583041880142) (lf 221199) (lf 221199)) (node (lf 1062970472097415308) (lf 981884786405228598) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16846315731) (lf 990899682979577924) (lf 16846315731) (lf 16846315731)) (node (lf 3375457) (lf 13288128572) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 286727) (lf 3375473) (lf 120959433146436) (lf 286727)) (node (lf 4362346525) (lf 123158389456992) (lf 4362346525) (lf 4362346525)) (node (lf 63227757748243) (lf 136351522422848) (lf 63227757748243) (lf 63227757748243)) (node (lf 8121147507) (lf 1004423676739420234) (lf 8121147507) (lf 8121147507))) (node (node (lf 1138699) (lf 123156241842192) (lf 1138699) (lf 1138699)) (node (lf 32439284424723) (lf 113257214492688) (lf 32439284424723) (lf 32439284424723)) (node (lf 1810525) (lf 112157702848576) (lf 1810525) (lf 1810525)) (node (lf 1056891) (lf 909804095509135372) (lf 1056891) (lf 1056891))) (node (node (lf 12013723795) (lf 102265520603182) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550665754) (lf 1116976278525345816) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8929278100447367282850) (lf 1098983321566609416) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375385) (lf 909820588183601188) (lf 3375385) (lf 3375385))) (node (node (lf 3959660571) (lf 1116992774085738550) (lf 3959660571) (lf 3959660571)) (node (lf 58829174317131) (lf 136351522422830) (lf 58829174317131) (lf 58829174317131)) (node (lf 1639371844329750628) (lf 1004413778718703654) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3260741) (lf 11945836594) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1597579) (lf 3506553) (lf 115462277578826) (lf 1597579)) (node (lf 417827) (lf 85764994203664) (lf 417827) (lf 417827)) (node (lf 64327135158341) (lf 981902378591273046) (lf 64327135158341) (lf 64327135158341)) (node (lf 9150697582724241866934) (lf 15838576735) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13624500363) (lf 918817891968114712) (lf 13624500363) (lf 13624500363)) (node (lf 6863008549520194945170) (lf 9150287705672744402968) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123709890977949) (lf 963882476215369804) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056383) (lf 945832893065166860) (lf 2056383) (lf 2056383))) (node (node (lf 86321931657349) (lf 123151745138723) (lf 86321931657349) (lf 86321931657349)) (node (lf 516143) (lf 1116978477548290076) (lf 516143) (lf 516143)) (node (lf 16443547845) (lf 9396019212) (lf 16443547845) (lf 16443547845)) (node (lf 3227941) (lf 909834881834975268) (lf 3227941) (lf 3227941))) (node (node (lf 33537051025421) (lf 107214866874426) (lf 33537051025421) (lf 33537051025421)) (node (lf 1679437) (lf 5637668910) (lf 1679437) (lf 1679437)) (node (lf 7449960527) (lf 882810542271004722) (lf 7449960527) (lf 7449960527)) (node (lf 3408207) (lf 115454224334904) (lf 3408207) (lf 3408207)))) (node (node (node (lf 10000343173) (lf 13086605347) (lf 134155988795496) (lf 10000343173)) (node (lf 15503646887) (lf 136347495284752) (lf 15503646887) (lf 15503646887)) (node (lf 12618104422856248573974) (lf 1008906378532094006) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17249018101) (lf 666607514057605128) (lf 17249018101) (lf 17249018101))) (node (node (lf 13758472325) (lf 98966986522652) (lf 13758472325) (lf 13758472325)) (node (lf 65424767508503) (lf 981883685014552600) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827031) (lf 123152819290196) (lf 1827031) (lf 1827031)) (node (lf 17249018081) (lf 8117513225325939146764) (lf 17249018081) (lf 17249018081))) (node (node (lf 5838659591) (lf 112162266251299) (lf 5838659591) (lf 5838659591)) (node (lf 1613893) (lf 837755296893321244) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 1004411578487455764) (lf 1908841) (lf 1908841)) (node (lf 3408175) (lf 990907372917112868) (lf 3408175) (lf 3408175))) (node (node (lf 121506840682637) (lf 136350381572160) (lf 121506840682637) (lf 121506840682637)) (node (lf 130306960629963) (lf 1008923970718318638) (lf 130306960629963) (lf 130306960629963)) (node (lf 7852679219) (lf 122608700391484) (lf 7852679219) (lf 7852679219)) (node (lf 3473751) (lf 15570108472) (lf 3473751) (lf 3473751)))) (node (node (node (lf 11208351879) (lf 12080930832) (lf 11208351879) (lf 11208351879)) (node (lf 15771984011) (lf 1116992771199516688) (lf 15771984011) (lf 15771984011)) (node (lf 136354475983000) (lf 102262098100282) (lf 136354475983000) (lf 136354475983000)) (node (lf 16846250203) (lf 115457848393736) (lf 16846250203) (lf 16846250203))) (node (node (lf 10035172900632860393480) (lf 963859940924637212) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 35737953558553) (lf 918817891968090136) (lf 35737953558553) (lf 35737953558553)) (node (lf 942187) (lf 860280996443275272) (lf 942187) (lf 942187)) (node (lf 3293449) (lf 9932603412) (lf 3293449) (lf 3293449))) (node (node (lf 31338296188937) (lf 136351522422851) (lf 31338296188937) (lf 31338296188937)) (node (lf 13893165191) (lf 1008892084881096732) (lf 13893165191) (lf 13893165191)) (node (lf 8255266891) (lf 122608700391460) (lf 8255266891) (lf 8255266891)) (node (lf 3359035) (lf 107763280150566) (lf 3359035) (lf 3359035))) (node (node (lf 1319063) (lf 117660831105108) (lf 1319063) (lf 1319063)) (node (lf 12322920488879339945998) (lf 102266661503034) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 66528306159701) (lf 1062972120760156228) (lf 66528306159701) (lf 66528306159701)) (node (lf 3490145) (lf 14093533244) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506545) (lf 8117513256112264724548) (lf 77978150488493595035746308)) (node (lf 6509830169) (lf 136352529055856) (lf 6509830169) (lf 6509830169)) (node (lf 102158438020456222074355730) (lf 981896881033134156) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986896951) (lf 14094426194) (lf 7986896951) (lf 7986896951))) (node (node (lf 2885804043) (lf 136350381572112) (lf 2885804043) (lf 2885804043)) (node (lf 11289920813158002606098) (lf 1008926169741606928) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 51133398294605) (lf 119852807913536) (lf 51133398294605) (lf 51133398294605)) (node (lf 1007735) (lf 91268860657676) (lf 1007735) (lf 1007735))) (node (node (lf 14161436819) (lf 4496818222) (lf 14161436819) (lf 14161436819)) (node (lf 855786745484361882) (lf 1116976278525575192) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7047258181) (lf 122604942032908) (lf 7047258181) (lf 7047258181)) (node (lf 3375389) (lf 4026990628) (lf 3375389) (lf 3375389))) (node (node (lf 10537361555) (lf 918836589504331834) (lf 10537361555) (lf 10537361555)) (node (lf 99740291233316286277107722) (lf 100061195714606) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15906726093) (lf 1062972118746890278) (lf 15906726093) (lf 15906726093)) (node (lf 3211591) (lf 107764085456946) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1089541) (lf 3416479) (lf 134153975529546) (lf 1089541)) (node (lf 160531180961796) (lf 85767544340496) (lf 160531180961796) (lf 160531180961796)) (node (lf 51132995510293) (lf 119858847940698) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528440295481) (lf 16376389748) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 42332338626571) (lf 963859940656201752) (lf 42332338626571) (lf 42332338626571)) (node (lf 8929061901273685835922) (lf 83567179055128) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15101305037) (lf 1117004865827668044) (lf 15101305037) (lf 15101305037)) (node (lf 1958111) (lf 107761535320076) (lf 1958111) (lf 1958111))) (node (node (lf 702645114753925252) (lf 10939662382) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 96718788228421268288241696) (lf 918833290499686428) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274567) (lf 1004423672578670604) (lf 7047274567) (lf 7047274567)) (node (lf 3162407) (lf 1044942872669356068) (lf 3162407) (lf 3162407))) (node (node (lf 51131384569869) (lf 112155286855744) (lf 51131384569869) (lf 51131384569869)) (node (lf 59929625469003) (lf 7516717102) (lf 59929625469003) (lf 59929625469003)) (node (lf 131407344877774) (lf 12819251250) (lf 131407344877774) (lf 131407344877774)) (node (lf 3162451) (lf 13153894456) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13221666949) (lf 10939293760) (lf 13221666949) (lf 13221666949)) (node (lf 1368201) (lf 112162266251280) (lf 1368201) (lf 1368201)) (node (lf 16577650887) (lf 9150503894947532996662) (lf 16577650887) (lf 16577650887)) (node (lf 2056315) (lf 882780298319003656) (lf 2056315) (lf 2056315))) (node (node (lf 1140973579) (lf 878301993364799516) (lf 1140973579) (lf 1140973579)) (node (lf 65424633159703) (lf 819738699360550936) (lf 65424633159703) (lf 65424633159703)) (node (lf 1585320401457348640) (lf 1117012562409291866) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3219847) (lf 81367887282196) (lf 3219847) (lf 3219847))) (node (node (lf 12282175639) (lf 12080283683) (lf 12282175639) (lf 12282175639)) (node (lf 11953940561512599404548) (lf 85767544635420) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1621357445551800420) (lf 9932890132) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3522863) (lf 1098999263142838308) (lf 3522863) (lf 3522863))) (node (node (lf 990879889489084564) (lf 963882483530252364) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 121509793800333) (lf 123152819290158) (lf 121509793800333) (lf 121509793800333)) (node (lf 7718199347) (lf 1004411581708681284) (lf 7718199347) (lf 7718199347)) (node (lf 3391835) (lf 1098993765584617528) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1122313) (lf 102265520603152) (lf 1122313) (lf 1122313)) (node (lf 15906201741) (lf 981886979388424208) (lf 15906201741) (lf 15906201741)) (node (lf 104575551798932480008470554) (lf 8265060181606887161914) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846332125) (lf 134149546344456) (lf 16846332125) (lf 16846332125))) (node (node (lf 1224996691971768328) (lf 1008895937198424092) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1405158271937331224) (lf 1008889885857677336) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1892581) (lf 891817738707189768) (lf 1892581) (lf 1892581)) (node (lf 3293453) (lf 108861583835156) (lf 3293453) (lf 3293453))) (node (node (lf 10330428900450345598984) (lf 100066497396790) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1630405) (lf 1008892085954936860) (lf 1630405) (lf 1630405)) (node (lf 16846266603) (lf 1564708) (lf 16846266603) (lf 16846266603)) (node (lf 3277117) (lf 97867943788586) (lf 3277117) (lf 3277117))) (node (node (lf 1269911) (lf 13087146068) (lf 1269911) (lf 1269911)) (node (lf 131405532717199) (lf 963872586918969402) (lf 131405532717199) (lf 131405532717199)) (node (lf 13724918087124272316500) (lf 1004413780866187334) (lf 13724918087124272316500) (lf 13724918087124272316500)) (node (lf 3195235) (lf 16375513148) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1335429) (lf 3195253) (lf 8707908145663846449220) (lf 1335429)) (node (lf 10805813401) (lf 837753097467133968) (lf 10805813401) (lf 10805813401)) (node (lf 1089990970954113218) (lf 113261777944654) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130803) (lf 14765514844) (lf 16712130803) (lf 16712130803))) (node (node (lf 9597722763) (lf 819744752580083736) (lf 9597722763) (lf 9597722763)) (node (lf 100617462112403) (lf 136347495825424) (lf 100617462112403) (lf 100617462112403)) (node (lf 53332555767837) (lf 981902372551442496) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105595) (lf 76969840934924) (lf 2105595) (lf 2105595))) (node (node (lf 46731190542357) (lf 113254932529187) (lf 46731190542357) (lf 46731190542357)) (node (lf 35738222026781) (lf 85766202310684) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315693605) (lf 105012756152332) (lf 7315693605) (lf 7315693605)) (node (lf 3522845) (lf 115454224302116) (lf 3522845) (lf 3522845))) (node (node (lf 12550627475) (lf 102265520816186) (lf 12550627475) (lf 12550627475)) (node (lf 120410282221707) (lf 102258876825646) (lf 120410282221707) (lf 120410282221707)) (node (lf 1941733) (lf 882810541734133802) (lf 1941733) (lf 1941733)) (node (lf 3162443) (lf 8117477217419641045042) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630585349) (lf 3441023) (lf 120960372670546) (lf 4630585349)) (node (lf 1315106069256880132) (lf 1116978477548142608) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12544200348022960848916) (lf 136351522422896) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 13872528070710259515496) (lf 1098993770618060882) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 9887797105876965343236) (lf 1008913529116033048) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 134152566751380) (lf 83570400280600) (lf 134152566751380) (lf 134152566751380)) (node (lf 1008927827197264028) (lf 1117004865827897420) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 8658034801) (lf 111060070252556) (lf 8658034801) (lf 8658034801))) (node (node (lf 810733705035423876) (lf 136347495456814) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 565315) (lf 1008905283047260188) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 1062972117002059788) (lf 16040927463) (lf 16040927463)) (node (lf 3309863) (lf 13556596772) (lf 3309863) (lf 3309863))) (node (node (lf 85837127663781805736280076) (lf 117658683621440) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 51132458639373) (lf 1117004865827602478) (lf 51132458639373) (lf 51132458639373)) (node (lf 13577380161132323242088) (lf 1044940128856637490) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3293523) (lf 1098986069003108408) (lf 3293523) (lf 3293523)))) (node (node (node (lf 2617319431) (lf 117660831105059) (lf 2617319431) (lf 2617319431)) (node (lf 1400875) (lf 119858847760400) (lf 1400875) (lf 1400875)) (node (lf 15101255833) (lf 100063075008566) (lf 15101255833) (lf 15101255833)) (node (lf 8255266875) (lf 1044909887320424456) (lf 8255266875) (lf 8255266875))) (node (node (lf 3154239499) (lf 107212853215260) (lf 3154239499) (lf 3154239499)) (node (lf 100617327796375) (lf 7896026202248525037592) (lf 100617327796375) (lf 100617327796375)) (node (lf 17248821469) (lf 107764958093380) (lf 17248821469) (lf 17248821469)) (node (lf 3318163) (lf 990873288056274964) (lf 3318163) (lf 3318163))) (node (node (lf 12282159239) (lf 119858847760419) (lf 12282159239) (lf 12282159239)) (node (lf 1026932878448541828) (lf 1116978477548437532) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1908967) (lf 1062954525352886292) (lf 1908967) (lf 1908967)) (node (lf 3277107) (lf 765703200144965670) (lf 3277107) (lf 3277107))) (node (node (lf 270363) (lf 112161125695564) (lf 270363) (lf 270363)) (node (lf 990904631520952460) (lf 100067638247478) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16443662547) (lf 13154115652) (lf 16443662547) (lf 16443662547)) (node (lf 3244381) (lf 13153894460) (lf 3244381) (lf 3244381)))) (node (node (node (lf 1188963496369373188) (lf 112161125400592) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 61026049810471) (lf 5637668880) (lf 61026049810471) (lf 61026049810471)) (node (lf 121510733439131) (lf 102262098264122) (lf 121510733439131) (lf 121510733439131)) (node (lf 17248919773) (lf 666609713080860684) (lf 17248919773) (lf 17248919773))) (node (node (lf 5570207763) (lf 1116982328255512604) (lf 5570207763) (lf 5570207763)) (node (lf 33539064422427) (lf 918817892505059352) (lf 33539064422427) (lf 33539064422427)) (node (lf 1876131) (lf 12818907144) (lf 1876131) (lf 1876131)) (node (lf 3457297) (lf 127553281785876) (lf 3457297) (lf 3457297))) (node (node (lf 10268893321) (lf 927848737836482614) (lf 10268893321) (lf 10268893321)) (node (lf 1630345) (lf 12080119854) (lf 1630345) (lf 1630345)) (node (lf 16040943787) (lf 122610311200804) (lf 16040943787) (lf 16040943787)) (node (lf 3440961) (lf 1062942977796046890) (lf 3440961) (lf 3440961))) (node (node (lf 1237135) (lf 1008923977362178134) (lf 1237135) (lf 1237135)) (node (lf 1071978770998050958) (lf 1116994974249844794) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 136905641320629) (lf 1004418178912763974) (lf 136905641320629) (lf 136905641320629)) (node (lf 3178857) (lf 1062977062656868412) (lf 3178857) (lf 3178857)))))))
set_option maxRecDepth 524288 in
private def p30315 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x435c0dd4ed99dba3ccc76c842d1e69137626184dca2630ccc0ab82e4a25f130c36084d90c7e3fee3f5882b905a20aa7f2c4c30422127c26c4ca5993632842038ca49de71d643c44eaf867e012409287f906b1108e2f584229d573bcc7fd84311fc9108e08b84229d073abc74184311d5544b626186c909b2430c19c512b8322101c23b512986961614287435f80aa0d7a18dc3310635449e0f681f7031144960fa82030311448e88b821f03ee075a890c10d0849447e26784cb08dd447635185750d11446e26684cf083d44662a485450d750a5e1178296a22f087c0c4511596e6320418f8c9ca2270d3408684229dbf19a418d4edda2263b742148edea22710dc2188f4ea22332445b5831f18f5443e1a68422900714dc030855900fe200c377c7e50ddd428e2e2874da1461d3229dc0db0511001e29d85d105a613d412580070ff90c76198831ca21b0cc4334831ca217066c0ec4ec18a2e15621aac33f06a93aee116809304d12b5656a8ebb1d720ecc7684ebb95aa3b041d88eba9d87145c1ac4ec1876e2b567618ec1077a3ad2561cac315aa2f7c17a8bec95ab0bbc1798c0e95872b5456182f1158d40761dc83b5203944260228e789cfb08b404e82689cf314741ad47918fca1e42734c0ff008e10cc3cb870902491c2e3f2870a8ff31e4c386c7790e191d1e73c8e7d085e39a237fc21b0d8a130c2d6832f01b60bec3f387ed10762054390874d10721bfc4099107051203cc07a85c30b8a097c29c805f012600e42b6851304d21d2c3a387e5104e1b743fc873b002e13d4125814b0c2e07ac34e818b0cae0c72883c5ad065e036c14344db89861b1426d437981a2031c1bc806f0069441601e823aa207146c2c951018e861caa87fd0e50d961aea87ec34909a2133c1ba50fb813a099a3acc8330eb143e687c90130a42414287cc51b0a3a405287bc5fd0a1d109e08b842685b70cb416d50f58dd21e2a860c329218143ce01f83569eef08b41178f76855700d483982ab05d143c605283a6a1df1dec876c83b0e9943ae26184db037643a63f48719906e1c62873d0a30f59439633286630a1d438e2be85b6a1c302941d450dfa1ba404c8689004a1bb43741da83b31d95437681a83c11d7d436e2c083a9074a00b4335850ea1b3399473a83b31cd9435e0f380f2a1ab199c25a8688a1a7064423d50d187760ecc75b50cf814a0eaa866c4b50d15432e7328e7507823932864d0c920260efc76550c9877a0f0c75b50c79d8e41241e0900ea18b130c10e90c109b6430e3c187ef8fe21fba860c21d067542fe3308195061d42f626683310ce61aea85dc5eb022e0aca0eec5db0a1e188430541db83b607b40ee50a989ea42a42c950b9887603f4093423d8a3208f285bc53d00ca0da285ac23b216701f441ac72d0dd320d437450b184521cac11e50af90121cba856c05303a2034a855c6d30f1142a640388330fe9427621c85f8847308a411c423f8452010c11f5097a0fe201a848c3570b261e34404c82710111b7e3c886df211b1ccc11d46db8db620842fc50878c5a058c174479f8f3e20cc3c441818f3e20cc395417b830205ec103506d8a1613ec1afc3d706bd416621980ff024d1e5e291823e8e8308440f584d90e4220ec3f347098e62203438446d78e261fc44174653865a051c30a82dd0c8e1d8441d8828827f199c2444139827e007409c464d8c9a194c35d459586961b5a2c8c59509ce16421f6d03507da40aa39bc56b076e164a36bc585015e0ea2084c109020e081a000c001210e423401e909b068e00dc1af803d0a5a3d2a346c559213a1cda000c0db01ba421c000908d007a3c4484c87450dae1e5c84b83771e790006000908c86f307140e580c7040e041c3a04001807a3d24848800106f11a2e345869f0d191d0611880d3006a07140e590588dc308d415c906c87ff055c0c4400989a20ffa003c6e10e8100060048007000214f41248367214f1cfc3cdc7e50f35429634e85c51072428e41d880ea14320cc3cf4795868e0d7a369c6d30f29427e3ca909d90661ffa3d5c8150f55426e1ec8f4aa1130d1c8444f0f8ada15ac787474390661d0a84cc007000615b413347bd8db61ef284bc0090002425629b8366a1270f541af48018dae2002848c2591e151d7e36d875ea11f1b5c3cb4f1184e63c42846c03f007a3cc2845c5930f3e20cc4034739906a1ce21bcc3791e794226297835ea10f00f401c8e90a10b042c09e50838e7220d43a250818d7e190a83fc8330e6d1dae39b88330ed51d763ae907d904e1d1a83dc10d027941e607b90778fda41d640a86fe82c305740b08034a0e7057c0ad803482a705540a98034a0e3199c0ce84888dcb036c07a433986520ce2371c5ad0d8a131406d821b09b61f9c3f686e50dc61f5437f881308f603cc1dd85c2a0df029c138506d82161784159506b83de07dc0ec4fb59f6a3eec1da8fc49f6b0ee41df8fb4a0d341a47e483c11f6941a61dd83b51f793fb61a5834720d23fb41e08fdca0d30eec1da8fe2a0cf1a9c35281c7039a081a832c1f103f2076211dc2290475418e118850305520952830c9d920bf101c4eb505d8d4e1a7c0cd831aa0b701bc82cc071040d39fe02a90589c9f014c09e4e47a0b6391c01c803d1cfd391e82d8e4f0086391a82dc03b0082011c7245059879a0d7a82bc21d066d) (ReplayFast.packedGroup 6 0x160c13851c78cce12b434451c58da242c28e1c0db0b5a43228e0c18f063e06fa8dfd13501e546f606d80f2a37712dc34451b9825e04a401a518f8d9a463a8b4d1690b8546de26e915902ed46d61c583eea3671e0c3f784dca3631cd43c951afa0ee13728d6d0ed0df546ae0ff8188a35319841c6847aa34f41cc17551a581ca0fc28d1c6730919468608f817297db0bac5f6519f82ae0ba28bac5ab22e9467606d9198a337014c0695199867245f407951978b5a46048b585c28e3706fc38d80f2a32b065423d519382ae0baa86bd0d7037d46460a48176a31f088425d84e2a31b0674245518b8b560fba8c4d16f22590e661cc848aa30f147c8af9185a15e164a2e3c36b07f917062e386930b81460e1089162a303083c8bfc6c7067145f63808782a2f7127461651798d920ce28bbc7ef0ea945d606e83eea2e741d407a5171902617128b7c49f185945b60df90e922c545ae3c28818a2d344ec26e5167880e11e28a9d16322771fbc40b51358f5a1bea895c5b105111c6e83a871aa2131ef43c750fb876a3cc287bd16121e741dc07a50eb86ae436e3c8872680d31b743f3406780ce01a41035079a0f24582869c1eb0ff9432607985c3218f1c0c40c50c58a42454a85cc0dd01e942d608b85eb0569427600c802502791bfe19886fe86f3014c1bc42ab86660aaa84ac52b21ed1d062618740a1230cfc84846e389261b8a82bc6132275001e1158006a03b08448754ec3807a42d273cc4c52255136636084d88ca70bcc3294e698a364272422c5230bf1210e19490c490834324863483f898a44d241ec3bb203920ee1e09108906f00fc761453b865e14ea419c2291cd120b619f8e78904f0cfc87948218ae643ea40ac4c521a51fc61a090948f2f011c3cb423d845208f23f2c34b21b51f7602490b8852708bc1494237845208da19dc32906750a1e197828684cb08b41324269845a09a2133c22d04cd1b9610c86e486c70d041b1436986820da216ec32d05b9092e115824a849308ac12442478456091a144c32f05110a0e1978282872b0d0c1ca42d9865a0b62145c32f05150a161978284853708bc14d4299845e0a6214ac22f05291e1e1949056866f0ca419b4357867e0d5a1a9c33f06a50d6e19f835a86cb0d041b2436786820d9a208c3450821105e1a2841688270d142094477898a11da23dc4c508f50fbe26483ee88eb131423a47238f0e1c8a3c2c7870f091da63c387688eaf1e1c3ab47158f0e1c52381c7870e0507ae3f881ea8e3b1fc438e47b38fe21eca3bcc7f10fb91c063f887008e271fc438947358ef21cd237cc7790df11bc63bc86f0802f1f9400b46f78fca1bda3dfc7e50f7d204e40a88128f6320543d84753902a1d4a2ecc82d0bb11f1e41687c68f9b20b43e647d7906e1f5a3e2c8370f891ea641b87a88ee320dc3b847f790761fda36ec83b0db91f5641d87d48f9320ec3e447ad90761eb23b7c83b0edd1d8641d8760901b203441047e1901a1f823bbc80d0eed1db6406876c8fbf209c3ef47a3904e1e8a3bac8270ee91bd641386f48feb20cc3fa46d190661b423dbc8330f6d1a76420869c9073211434e481b907a1a723fec8430d391fee41f869c8fef20e434e45d99036176227ac7f709e91fd63fa84f48e531ff427a47278ff613d20f5c72703d51c9639281ea8e471ca40f547218e4607aa36ec72103d5005e36e80168db31b6400b46d58daa005a368c6d1002d459602b879486270cac189430d86560c32187c32b061d0c46195831088f3131423c4449898e1122226c4c70899112e263844a889f131c22743f189920fc21c9c34307250e5e1a1839687230d0c1c84415868a10528b1c4c309b1135626184d489af130c26b5093868e424a8a5c4cd2295450e10e9142a2670cc4899413f899a04fa88ec6ab22390d7e1a3835ea25308cc8944edf86623b7a890c34d2241458610d84daa1831b248604e7d8ae639f2878c34b21e1109e2f58426a19f0d2c867515f8a3e08fa85fc32b217d43861a590e0a16f0d0485b506d80aa41b2838c4b520e1100e26884029cff0d2c73f4485899a12121d6c34b07590e9e1a583a6874b0d2c1d243fd89a20ff21fdc4d107f51006268840085cf0ccc17342eb86660baa176c33305d9107e1a6841e86330cc418c431786620c5a12ac23104a941be119906e855f08d415742b3846a0aca210c34d08411166267845885cb0ccc17242e986660ba215bc235056d0ac611a82b0856b08d415a4271846609c21bac34906e90ea61a583a887570d2c1d54425869a1092246c4cd091912262668488890f1334243448b899a122a271c4cb09c545261a49148a2370d3488d50bb846a42ea843c333210d457602b9088a2b705cc8acc7eb0e2320b4388515780920d628aacf191e3e012407f87f9824e1fe41ac47d18fe21f423b1c82d0ec5454e2fb915186b21e44411514f81fa3aba8a6c70b1045424e2969092a297069409f514980e6152c1ba5147846a19a433182b686b30cfc1ac51458666188c0ab82e8a287130c36484d8a2831b2424f811f1fca43a489e513f863e44fa211c34d084544fe24f9136a27b083c18f818f037944ee36084c7226a101c3ea87d7107620dc3f387cb09b2078422651398d82127c7f2871f84221fcc0de87870e3d44de10e912ca26b0654330840708f144ce33483189dbb)) (q (ReplayFast.packedGroup 6 0x95402d8023004a01ac13882b719d233bc7018e431b8636147228dad068214dc117803d0ada08ec39586d30fea0da42eb8445221e38fa677c33106660adc1388cef1b66359c6df8d9b1b820d0429b8229007a15b411d872b0da61fd41b485cd1a2933be6fc8e250682173c117833104e214dc68486d30fea33bc3f88dab07d215ac1d48da29a131cac6bb8cf7807a08f2677c537068233ba678d25f1cd133be36987f50fe215cc2b683e907523842674cd0f1a1633dc6848ce919de33c42b683410a6e08a42e787f50e5608e2960d1cd0aad4afe2b687f4a4e709646c851cf8ae60e526facb091ae735cc62b4dbd803a1e526dace1f036635526b9c2ef05e63242672cce51b2134e628c91cf0479349641a807e9a3728741788a209a2303f49394ce5a57a0cc435c820506661e5400c801b003a00dc02b805100aa095428085030a66157c1388ce508020ea267dc7bf0e6533961988333056e339467d8343012a355467f8df91aee01841988333056e08a468886d30da20da407f80fd1a2b11148878dbc9a231cac9284cfb9aa237d46d18cfb1ae636d41a0822d0126018407e92bf24a1339669c8d111a4a34746948ce51a2a346c1a0822f01fa018404e823d257f005c39952bd86664aee2a5807304a94ae6023816d24e54ade2bc90cea56b147c11d90af0e6d4ace01180d2a5631cd411d52af90164ab639a8238a5572d0c0de52a98a524592953c0950e661bdc06152a58a6e0d8a951c47d219d4a8604e8573072d4a7e04a80c2a53b006c138529b8a5e0d7a94cc731101a17ca94bc333252b2e4c1798ab6a5270f643ca529186620ccc947c1170bd60ada946c529251701543ca52899012163a943c003000a09a43ae8298a50b32b41798c50a507203c2e252818b5a0a1493fc757107149f6193816b02de49fc1798bb924fa2a2293fc32706662e4c533927d81b6441c3a98724a4f7178415852798126030a93bc56d1d7549d60e88e4ea4e70494384823ca4e314dc937c06106d149b6023812524d71c2411d52698a6e3b02933c451222549960279263821a04ea930c23b0bee497e4068730a4bb177c890525b8b5a170a92cc7610ef5495e36391998432466292ac7851071106e20d8458a4a7101c1c684972071474e2f491d2a4a3011c11b524f817a08340df51d581ca4752926c0a9013e0f82903c21b01ba481c26e524b807a148c924c07f248f20d411d52458a9e0e22921c1a70ce61222920c22314cb1b34532517da2fa0cea91fc4b70d9a48f62d18688a477124c91cc38d206148de3649232a46b086c4b852338436137216ec61d02a20b72918c1490c261132917c28d0bda0afa916c52506b148ae8398035053e0ba2914c2a30635489e0b18458a44b184c321522395aa20f480483c12075044608a8111040d46de10b91b6a4430cc40cd8206a43f066c18e521d833a0e7424551ff82a247fa3bec05702751dc618887710ef946268c48356a2f308748bc521b8cc2465290cc19b1dbd47de2f0860a8627441c8fb8312a42f086488386c721da48563bd833aa3d31fdc8f450d7841a1c0438e90d6a42741dc07951eba3d603ca908c21b241f46bc07a40698986052403484dca41b09dc18e520b80be092a904c6a90c4e18b48898488a40f0fbc902c7b10fd90abe08582ae8ed31da441c520381ba036c5e15201869a0d2c24351ff8c3a0b6a8fec39f034a122a8fdc7230f6947e60a8861d21a547de3b8874ea3e30cac3b786dd061e050414682e8a3cb064423c46f98df21e4a8dfc26900be005c3a551898ab245ee400878aa2df1abc344509386d6100282ec0552125019e0278067006930fe388877f06750e663338398987b084408f91e51fc930e627c85070c1530b613591f0983b1f343f54c0fa37e0fba5c7c5270c15299625b84e292d7047c0dd4843971e210c532896b181e0864059918f187a1b240688c1d237a41d43f6917b22c5210e4218c3e97ff087c0ec484392d629945ff8c1d231e30f46078843171d2ffe8c78c3d0b4612f434583e707c614bc1c58c2d0c16198c2f085df0d121a9482e9071187e2ffc61c8661032a124423d916112db1f5c3f4496b987e25ac139896ca12f0ce40df8b438e3a1e0a4b8c0dd01e525b660786c701660ca45328b43041a25c44b68b8f01b646f48e185ad233a1bec83a8701063e43b43c0881717fe441c29d833b0b8a44342b682410a9e144c29c818b034e067c0d1825d1872013426280d3006a1b741d7805b0596164c84b824a92d730fc60786c712d630745a18a65017a08345c791bd23861bec2c490ed220e25be12f827a92d72d0c2d18c3f171e25bc61e896b181d25be36684b70d160f9c344852f0cc6182a4b5ca65041a25bc4b59189063e2ffc37f916f22c147d68d88358a3e71f243f384dca3e30a9c01a51ef832e066401a51ed8bbe444a8f5d0750e491ebe3eb87aea3d3203c2e151e7833644328f2d15902f12fb6297860a90874794835917b0b5a0cbc362821b098625bc4b59161108644b43f386ff21da2ffc883853b060209043fb860d059a2fb28f2c96f12d6123c25a916118721bfc5ff91e3832a1b8e33086e2a3c31a843548688a3bf1be440551dd84e209ea8edc6cd0cd21a228ecc6250d75475e1c691d58b620fba8e9c5e50d7547462d88286a39f15648e6c8010e59472e02280c2a393) (ReplayFast.packedGroup 6 0x38fc3cb4dd18ada08ec8808eba9b6f0f041ab4daf8d521a8430486849b3f18b49134d9d812a15ac1dd908b07291dd611d83250eea1cba6c2c043007a392a6afc26b03460c5a6aac105053234f411d4d51857247da6a6c5df1a9311f48904d3d8eb21caa68fc02b04e134761d98d3c9a0b083c84b4cefa4d6049a4a2c1051289337e292804b047525162eb8414864f374409281f303f60c9c68e81d30576251266dc3b30ad6164a4a2c3091aaa0b1468f43279aee049466d8d4d057604946d780fd008e337c184822b06620c9c19982731b3e0bf44a28b7d17de2f7413e82d10486494439586d114a602646824cdb8576336a672c0110531336e6db852500960c2419881f303f60ccc66d8ce501fa33bc1628b7b17ba2f7c6aa823b063e0cd40eb87330e1612ec0918a5117d205b406d921099df09cc6ce4ce58a4a012c6a48cef19ca36146a88d5f0ace0ecc66ed1850475336e292804b06120cc4193833305fa08ec5be8bef17ba1cac13e82d10e86337466d827914a6357c10c856d04d202648f54cdd85fa0cc41998bdd06122df416882c504fa090c5f7833f04560c9c07e86d1013233746828a529bd71e144184de784f21a226f1c3d125453716361864310621e1419d4d9b8d860cea6b6c47d1b2210926b3c3bd10593556198833317ba2f7c18f8b309a430cc41998c43968e311418f8c429a0b08648f54125824a35da67ac16d1d5d211683f8248824b4a4414688451ada1494291851f1bc6366c6f88ded057237146a680471ace4944399870b024a10b43408de6824b33d409248459a4221146aa92911a0a10c470b4d05809634126b3c0f925a1312617982f5189134864228d671bd634847198d4c9c7f1b6c3984e3384f237b402392911bc60cc4199823b0e661cc4397870b101a20246a08df10bc20adc6e2801d005638cc0d580d3075e38e41398d9e9c7315b42c94e3381fe048c67ac16d070e33d26a0c4331b4921166b383330dc2211469086af0d4e09e4342484580962114699d2b11049211602583330dc24a444228d331a8210bc682d1f50475211619992c902161b849488d051c66211471c4ab385e20bd455948458b92211271cc25b1c8536161988d849c67014c7198e3f0852453c7204e3380a610bc21a914f1c713416029804b0666042c370929106121abc353823b0e661bbc3c883591a0a017c03f8167026e07443434e1f8612384e120825c9c0f385c2178e329a1f017c03f4d059a0a10bc6874d67a5220ccc6ee804b1ace1b8496485c9047a1cc44068e171c6637242178df98c7617da6b3cd551bba012c948823d0e6220346b3843b1c2e36962e685f89acf34b46b382731b49359e025823d2522385c39987910e160c2429c8331066603fc218812706b606ac1d78d671b6b0adc6c8c01d0056034a6b3c5c90bc20cfc184822b0e561ccc3db87f50f2210542b6857306b611c47228e13075e4ada685c3d3256d3396198857b1b09338e39a823c904311cc1cb430999c60c246bb92730a3233941d78d910666342c7168db704721ccc37b879125be208467f806b04aa140c9648d6706ae37726b3c3af07b20f546968db524f120866718e2d1aee49cc28c8d9104721cac36992df0e5a200439987910dde1d0c95e8df90a6e342c1148ce500c24b6c2ab855906ce01f46ee86bf0b560f2c96188211c0d342e6718e2d04ea3692671cd0b19de364495e8df91b4a15b46714d0b9b224af46fc8e070ad6338e6c883091b6e49cc29b83411aee146411482390e561ccc3fa86ef0b924b246aa8257008e37246d18cfe861335dc939851919ca4b746b38309079a0f5c11d872f1012338c70387371c3d338e6b38ce506120f6471645d1a562202a184d2e125ba35dc93985191b220cc4193833304ae08ec39587330e5a1b4c37788011a160d0429b8ce319fe3724030807f0ba215642ab836902ce0bd417986310c2618f494b927d18820c249404d0b9a163642970ce2d1ace339413a8da507aa4b746bb92730a320ebc11d87330dee34b493c8e1f036e37426b3cddd25ba35dc9398519047635dc939851919ca0ebc6b351b1a36208f296ed2dd1b214b7e6bb804b1bba35dc0218ce507b234b296ec2571aee00f467f52db9aee00f467283af06ad49ce9398e24a50f0bf494352d98a6e155a96bc83524a14b562ef910e99cb364412c8ce4a5a7141c13852d181fe0cc41999291056e178471f52cf8f361c9a6c0c631158535b66c085190a2e35b26c0cdeb0a4a3602966c6050ca94b2e3d887ce9c074ab44024ce59b22339470152c986620ccc963c10b056d4b160a492250daf1b5c0b952c3a4b61d3429d514f830a074409b4e6988fa107a701d2bd04ae0e226e1c43b229d37063188dad809636b411d4dbf80c201fa6d9c04702da49226d6c72d100249a26d5c58b0fe9368e030816d00fd366e19883331be249ec6d74d85814609c2394d2b10e5134560258d149acf1ccc3c883569a2b1b7c1ab4d0ba57a37e2684c50104a9303e01f87330f22209c1e083b30a6e018439587330e5a1b4c37788010fe201fc03e8557042603742dc8c0e99df0cc4674c585015e09c22e8c53700c208bc2b6823b0e561ccc39686d30fea1bbc40087f106d2175c2ea85d100fe155c2ac85ab24621afc3e887fc99cb364495e83310666339427b851109f213ec294852f0a5a))) (q (q (ReplayFast.packedGroup 6 0x1acc2a786551a8e132c267811b224a11ba6a3cced084e14dc1bf8dff1b12351c7078e0d09ca0e0c6b091f51c1a139411d89449c2b13942768df89c1f10c41c18d609c1b011c4a24d89830a2012676c5390a6e362c7068d4719da14dc6fe4ced8a72139429984cf099a13448a490fd06fe36246768377004a03f40b68d611d5e10c42108d949c1b14e429b84e50a6625144028167030a33e401e823b0e661bbc6fe8e01a1fa016c03f4cf9899e134467c914919d9201629c85370a9e046c4a283cb1a32380440283d51b1e012c01e8d6106ee0e0c67c4d8f8a6e139411d87330f22363c702cd6106ee37f26c7c4e5099a13441ab83af076643c46c74e018a9e376635284cb099e1acc6e3c65508dd362e26784d11b8e45246c54d19899e134468c4d638216014c09d4945899e13446b143d99ab20f2c71484cd1a4e20146be8d171a160f643408d751ade35fc28b83b108520d4c3c487b7128a35a46ac92e90796345c35681fd2419373e21483b11d75201671485191ab2349c1e584cd1b9e012c402823b1a161ccc3c8835706b21a046ec84291c4537de01e805f2491373e6ac83cb1bee373c6914df787b237826f4c1850711376671d83b11c19373e6ac83cb07b234c26d4c4cd09a202941d64da1899a13441e690f09b2f0f2c6984d71843641e26b2c185223d35161168513257d0f2e1e58d7a99c745ec76048038072200a1e7c5cd0bed0f2e1e583cf1c610f5626784d10a7214dc6a243cf879e0f547148ce307860f0471192c91bc1338e02185190ba3174471c43cf87aa4b746d443cb87aa49ac1d780431c5214641e7879306ae0f2a1e7c04319c638a21e5c4cd07aa13442bc83ad011e49ac1e583cf008638a428c8de921160ebc02180c3036e373a1eac3d51c6238a42898e0b0ad60eec8c28d7b1c5238c46b28513047535960218d7a9a8b38048a48d968dbf18543fb43d59a8a356436f8e290d020f5469382751ac91b7e6938681008638a428c8da10dbe35c26d0ce290a3208a46fb83d51bb237946b08db10686175c975872b0fea15cc13a8da09bef0f5471484270d0209d46b282290a32010c975872b0e661e446b88dd91be637946b08da1068617342b987f49ae335c46fb8e0d085e38526b8d2df1c15359626784d11ade361c6be8d751aca0cfc28b80450b9a10bc96f822d0ae61e243fa8d638a7214dc6b191491ae137de1da83569a9f0874364833b2186450a37cc6f906ad35166a28d589a8f133c26885390a6e351c8a48d4e9a8b349c70d8d451c4637dc2158e369bef35147118e0b08e637dc35286b3099a19546664df79a8a38a471b863b1b99363e26784d10a7214dc6c791491bed36668fd83ee9b1b03749084d61899e134429c85371b1a45246eb4d5d86c20e226a9c4cf09a236648a48e049a97042c15a4d459c5235146a58e231aa64af43568d5d1ac2383c70d4e418996133424c849f1971383e2148e409ac30ee495e80b30d5a132c0fa81fd099a37942398e411972127c0ec8b649abb02cc1ef4d5ba276170a6a9d2bd016638347078dd9077e10a41ef84cb03ea07f42668cb1196612540ec8b609a9702cc8ae83e30b4645726a2d2bd016607d40fe8d5d1aa607546ad84731a963584289856b10421e9439a823f1a89352e1dc92ed036e352a976c4cd0b462d92975c519047d25162398944a5d3178408582b905690f3e1e7926aa5cf019429e8366a52717348a690588a5b015429692928e431f3439052e5876615ac3dd87bd0f461e3c1cb800310594b8e2b583b708e60e4236dc6db0f1d0f661ec915c87ab0f54970c52d22c94b7e1da835aa5bb133426892db815e16141d652d18bc20ad2964c3c9256f133426883a7074a006c27c8794a5471a4c8b14427899e13342135297877e0d6a948c10b027545368a685f8a4fb0ba417582a124e7093c28751d181ca4742913c6ad0d4a45948ae852d0d0945c61088d439a6e458a673cce7067534ee36291611a6f44ec2e24d13817e1bd436c4ce7a2e21e02402cd3b0a2e2014689804925920d643c58801244e18c402492c906b21e4c378911f02ce3abc046800d00fe339a402c8051a76350c9398d271a6a145c948927d0de21e4c1ac84290d0234da948c1f503fa04e434081d89a87349c69a8d3b0a2e132c2678d4324e610bc1ac87930f161bc4400927d252e489a693c4cf099a4a8a402d2731a76145c402929106b1201669d8517256e447c31892271a4e201295bd2b71a2d4b2621d84311a8634d495ec5df22354ade267823b0e661bbc93e8d13057610c42118d34a547043421052978c6211ba213c34d084d4a463c98d278e6a08ec68b4d199a32349a93ec4cf09a2059c0c28ce71b7e01fc693805f1a33452468c52738096345a935c4cd09a249462bc83a4a44f145c26784d124d2349c8a48d190a7215628fbc673034e0c728a7c0650491208604a83b91041440614c875d24ed42362778414a1171bdc8464e45845239126f6c05100ae37b47284e41880a123c8454ded80a239046f68e58a12f199c242508b890a11cc1dc8cb09d7711cc6584ded8a4608a421985cd1bd9392e2bc83a89c8b1cd43cb4e438b0a0eaa720c0511ced38fe0b3846e81230d1408180910da10e5604a856b072938ce29b806106cd35066a081b110461c2c82c4e178a72482a6f8c5370ab10e561dd83949bdb) (ReplayFast.packedGroup 6 0x47c58c52fd842e051c97a4d5d80ee357297dc4051b3d4be607f809aa31b12d48c646d78dae190a97bc6c109b94bd68ad84d6a5e70a7484352f182c60bb2977c15108994bb65a0811f18551c7e38f9162a5d743a460752df9d9218ec7664769865a18743b482dca5bb101c22652c985ea0bbc63352c3871a40ba8dbc147236d4b0614e8edea57f0a7476f81f705d94a5e0a38d868dab1ba436a5293891612140d0910ea513184c22752478d8a137291fc6c509a9489e8a48388a43b14dc69c514f80960d6a834c36b0b6d3a868348ea91d420ecc7515099834e067c212508b807a33dc03090b29f0b058c1754845908a1caa0f0c42f1f09077e944872e8387201c40587430e6a426411d40efa0ee03ba0e0c53d229d0306021908b018105e60e081df038505d60bc81e102e948460c79138a41b07940de51fb99a6326c1788c5e9eab210c50d82f314a13d0e4218beb05e62b4a062c0c51e863ce41d88f54a3e718540a390d2a3af1b048e0c21709b9420e1d988268493420c12451bda2b613728d4c10b05651e1e8a190c30f0d46760c78740a32f185432340c5818a3cd41db8f2e818b0ecc1de8f408183031400180c0a2f743d4413512d9ff61372892c3d121c116f63f688130b79423630a87612119446e2e780fd053143f609380110185424607e83caa11b20a4321437984620de283cc433252535562eb8d5480d3085c03442ab8a160aaa838c51d212137e628a8df8985f12446174d418a363502688c0471a213fae2d692c29b5b145c6d64fe18d8e465a7eec219233922e610888b89a0f086c6834ebb808e08ea73cc4bd244d3906022929699b7147466d4e3d81ca475a71dc1952351385610c91bc9c1f086c8964e0d893239e226cc4c309b1371e2928dc69aff057c6bf4d8589463902312c04b1b09106e312841a9c0b19a491f4e01896648721ccc4b1073120ee19f883a906f0cfc41b479784521e5a3c3c6c90f0d37fe26690709b8f012c1ab4dc18a6e14e47b84dbd8a2e209a1ecc43307b136a623e83aa9b47042409e4da18922450a6cac04f030a04ea29fc53f0a821aea6c9c2291b1f1b4439582369b0f185416d43f1a2c648141f84d83833a12226bfc24d05d535f68e982b49aeb08540b9454b84620d242a590e4917312548b148b7916e22e42874d6f841e086410a8a189ad735ac1de83b31fd535ae7f083b71fb935a659a8c051a8f047c5634d3597b2036c54e4d27863e2cfa68cc31f1675345e2c280af097a12d41d54d0d8b66143a683c0db2426458267ec0dd0b560fc2679c0ad09060eaa677c669053a0c6c0fb82e499d7124c8b04ce18b5634ea617c83f12da135a607c211037d2c5610791c08e1b0bc41778b1489831b049124447884213ec6de43d9808e4a4a1e5c5cf052d0da6360821723e648c2070c0ff24d9026e0238cee801f003c6f0870d0136351c6bd800d1b99026e2a783d91c6214bc2a78d5922ba0ebc1e58d190e1a018495e83d50982386c6e68d7b19c234c401e835f1b42388c705856b08e608f439587330da642843778369072e36fc03e8447013605bc8f580e11c65257e236860a8e1b0e0c681400f92be003c61785171a8e012407f83590f261c3439a823b1ad6303c68b4c2f8a9e365a607c1b1024d257e00792bd1a6a153c1e580410a2e351c1ac87930e6a0104607400f9a32145c95e800f12be351c02483590f261cd4607c23b1af9257e28b84cb099e153c6ac83d91a4e38f46be804b047636b460786311a0e0614237400f9a32003c617800f0092145c6a383590f261cd4386895f0a2e01246a383590f261cd411d8d8292bf03fc093823b0d02257a617c5170996133c2a78d5907b2360c025823b1b5a1ccc31886ef08de059c0c28dbf1a19257e6bf81b51ad5003e68c8517001e257c6ac804906b21e4c39a823b1af5257e6bd8517069e0d841ea854f00960d643c588010ab218c46f4911e801f34646a384291ab2003c01f804b19d635fc0c28d6503a2181409c400f8852145c1a083d5099a33f46b786d3185e1fd40078229045e0da46b484070572257a617c51707aa133c2668409081a175c1b48c2f00c20ae46798d691b8235926b7c4cb099a1cac3c4823b06ae35fc1d78cec99fb145c2b3856b1b5235d46d6823b0c62303c6b28cfc904311cc84688209a8f351c68c8d8f1ade146468c84cb099e364c6d686311b0d364e6a38de09b0f02342374d6f9a8e364c6b7843b1b0d364e6c992bd1af9364e6a384311add363e1b092449a8f351c27d911b0a5e386c2198e369a8f0e0c68c8d4706be340c08d8e471af6146467c92471b7d33e628c83d502ce08ec396880119f215626a3cd8f1a8e388a6c7d2bd1c4610e471b4d8b8f361cca6c4c03b1b45358635284cb099e1acc8928dc69a8f10b470d4d1989a2133c6c991491bf933e6318911e801b146495c800d1b6533d6960823a928b10cc2fb47078dd21c1a402c945100933b60e884be928b349c6ac43d58a7214dc6c584e519da109c6a38cf907aa201470280ff086233d2402c4cf09a236548a48dfe87ab0f5429c853719da1ab4352854f0796356468c810b0572014c09e81d107b21a221eac5390a6e362c6a38cf919da109c27285330a9e354c6c483cb1ab234644a28805007a059c11d8d8f0e661cc41ea86ef101a14b47008e151ac210bc6ff4d898d4a)) (q (ReplayFast.packedGroup 6 0x2a5417882f514da467c5144a958bda2a6454a8a29111a4d0a54ac6c7111a08549ce877f1056190c9128615152a488c5364a9795362a64445888d051a4ba40ed80cd018e4d0c9aa8a2914da29bc10a929724b24e7253bc6c70cce19a453b832b0cae123c25d93d9152e1fb43f784c310261ff46a786370b894f669ec84bb043a2a5a9ecd3d909762a5a9f0c6570cce19a453b831f031e2a648c0877b0ede0c4412f830f051a1e0c38e820f14be09ec05981b902360aea9efc667111622349ee869f0d521954333860514bd4f762b0855d21c94f6e302868aa36708748d953d9891e13629ebd1d123aa4f563d98754801f003c71440e18a4a10c40704d8f8452017c6c751718d8a45c2914c0af19d248a401a53bd88763bb21ecc52307b135060208d40a0af124482b53ad84d64ef22a2c57f0a894e9629293aca70b07449d2530b84264e12964c6bf25914a5e1799296a34b16c48d2518d8c4e4c2a7c2c6672319106e3168f8482bb057420d4e018cde38026ccc4c91b314a061979280a7434e8492353d38d020b029e8cfd1279f3a941e08fb6a79b0efc7524c79991e31e418f8b68a797280c504840713ed4f262be83a4a78f10c477653c5a24212d49af53c3894a1f7c3c653c187623afa9dfc49b094233225d1cba3175e0c7c59253bd83460c729a7c04900963b6a91fc32b269d356e3628d5b247d4eee18f8c768b7f16fc9ce51538d8a454c2e153b1a7624e729dcc29d226516f636285bd22c54ede6cf846e8a8b15142db53b5823e483297ac211023e4bd28b5c3c120e116fe8b585bea76745fc9d8d16b2731473e04e91cea3eb0bf46aa514ba296392a73dc435085239ea776ccdf0a4a012c8fa4ee99dca3bb42178ee89d5f03fc2188eaea75f0b049ca82bca75b147428b8f58a757146428f8525203d3f5e7a583b31e7d3efe7df843b08623f5a7dfcfbf08663ee29d4c5cf0bf14e9e22c846ea74b014c9af534d863e4d326a1c6c51a854dee28f8ec2a1c70fcc87151b18b9a17ca7ffc5eb26f53f8e28f823a9cc7398c7ff8f2d1fc600fc8d88dbc9ee3018402f8f70969b18242984aa5969a2a929d1c2f516094e863628d36a6d308449b4539f892a32c29a6c18f1a09311e1798c46955f0bcc36b49d193a22aba571c21505ea4e72552d3572699191636186450675274617a8aa49323087410a88bc8e1b1c344c882f515c5231e4e888c6a73b1b1c19d4d158a4a3452998c2f105ea2b624e8c9d105ea4cc216cc61505b14e6e08f931aa7331b1c2e15397a47e44ee89d85c0a36746cc8605395821604da9c1c6c522d125ae105896aa6b7087436484dd218645e22dfc6c70b7d4c3629c8d38a4fb007c0188235270549ce98e927ca4474c740b18f85261a49ca8b6d35b071131963098448969b4d5c10a820f15552abe5a682ef155d1ea63d487e893231c3463248c79322231a834c3b51f85402e2a1906889831b0489684c08d6f1ae435b857f04e24d8c05382069bd707941874ad5843637aa41ecad5244620f41e183bf201537ae05e84a122d919166f58644a72742d46cf539180ca092a758c0bd09363ac29c7c11b02e54e361b584589783037406d8bc0a71701340695389892e4c929c3cdeb2449346e2d18d1aa70b08541058a32a70704dc15d5381843a13729bfc59f0a1d4df60779162a6f7045c2124683895a1a0a9bcc84314aa0bd450d537785e22dea9baca5510860bc452853738262445a9b8c13105814cee35586b123770a7499d831a9a371aac35191ba94df29bc68d82f505e6299a537ca89145a0bbc537536f83da138a535c61314d54db600f802d01a54dae1b78074a56700649594aa5954e0bc45525369831e4baa4e8d33105e222824c8c9d105de26424c7c9cf05de263a9b3c29d1abd4d9630082a105794d8e0559352a6c31b0c19b535f821a04da9aec45107114d6e1b5846ea6b32ff460652c98d821b0c6544ae595ca0bc457c5285a5924a12631c6130c2a318a9abc21d0422085c55353559afe48aa9a9c57f04e14d4677c8f0107663bd2155cd7f05554d3e3099324a69b2bdc1058b5a990706440c78c8297cb184c5f24bfd96820c7c5fe53458d721aac35b86a326894d2e050809f040d4d2600c801b01d54d1e1c4846306e94d1688c8254a65b054c9968034a687087c098912303ae021c0408197033200d49a0c23505754cfe0a89334a67b0a7476f933b83ee0ba299cc57d21c14cde0158136a6534ca438752f5893e4bd299ac49503221d02999c2f316f5468610591a0a66322a41798978a65f361c3b387610fde1c4c41484d902e610e43215275821649d2996c12b03114cae8fb84bea653064436e53278a06141c2db5325899238ec3309318a41b082c9068336a64707bc271520d8efe1e0c388871d24191b5e0a386150dad4c860cd931f853a0c6a98ec231046a0b9a906d20d02e54c6e91884410f8a1f2a98cc7d7103542ce01e90b319ed34362da8d0ca62f39640b68edaa62b0a9418d5159893e047c26b915902e14c4e2f69224a623014c09b530f846a0d342f5850ea61b0a84174519785e2465a985c2a1233d456e10b811f22b63f92984c14906d2489421991bc8d2319840ca84788c93177c30546458c921a44322530780320952982c0eb040d4c0e1088a32a5d74bac26b5301842e127421d92f48f5f38ec3d78e3ca5ff) (ReplayFast.packedGroup 6 0x48ec13b86c9211909de8f382770d1542362f6860513f24234a424de7937a48044f886d71bce124c9824de78d9248044f881950656256ca4088b5042e522c36b84c52912458c3f386dd290e1a8c6f3548b86920d340a38149290552260ca832b042e13141a4834d0d521aac8b187e7290e1b740a0814908b227baa43c3490696035420189e501ba2212a42c28d053a4a5c4c05481843e04c40eb523b8dae256c90089f106920d2c17a82ef13f22604990829d0d56510c0ff840301a2279491d89d48daf256c0ed81d90262082411089bd110a1b5c4d089f3116a4b044c082ef218627da36bc1d9044227cc4de86c9110a256c0ed8131116a082408d920113e20d241a694810bda18144fc82f50dae4b14a41c9811b3e27baa40d40513aa27dc8f18926a60b03444ea52218bce107a797c21f24413ad633f86790d753a3e781843120892db624984a1093a2db2708c3c1076a38422bbc5771d1e011479745778086012c75a45758aea15dc35d45a1a6964c122cdc5a10b36143a976d2ed15a551fe7f88fdf077e3ab2a3ec3b31f8551ee258813ea7572fac56982ef18194e962ef84249e73029c05485869e6f4eac9d28f390a263cdaa3cc5fd0c06143aa28d4511d9145468a885f88f3f177c3cf5477818e4cda672c2fd19ca09a2a3ac65923c94bde2509152a5e3086c97b52cb8c2605242d580dd07de4b2c2264dbd8c5a4bc2671cce31b7951ce23e8ffe881f01841a286d30da2103c938472780c214dc1a280390a2608b4049856d09ea1c9c8478017081649c2240c58109020eaaa38c31b19d151be2408a6ca8db120c0e384bea8d711f421254698c46464aa33c49f1a9d470e10680bd2385428e2d690a3220d4e4e18f9180a55b0bbc9d851b5a726421a412d2ad1049390621a8e408f671e0c3d985ab01ba46d406e87830f021c0440980f327d602cc2c483e2a8cb003c9f851d9899e47623edd1d3056d1ec61c68661032a38ec23d87db03c61ec41f7430d831e0c32a06d285162d03de027940c81e303c40f180f6a8c70cb40a38722a8c3458c22187c50fd125b6249838d08f7458c4b6847a8ee30c7c8c0818f0ee14cfe360933ea62b19b498a513ba2764582a2fc5ed0d0d3efe2d68d378d8a34dc9f14ee99f7e3ba2a29d4531d9951767ff8d9e916326e44da8034915b22c44568034a8b7210c17a8ac8a8b3101c918545782ea30fe10a8c3e9ad735ac7fa4297820a0a5a69ec1051a7a0a5aa2ac519047143ee87d8f3ea8a740541e09050a8a340441e0904ca89f15e41d5544d8aba1584287544b8d520c6a834cea520d23edaa24c23304f5511e7ff925d057951161e08f4aa887188c1745441853e0b92a1fd1ef03a5030e02081b1018505ee084804f1b4604ec0e3817a9b4b085410c8a2a9a67148c6998da4a83f03fc21984158b9a1052272c3cd283d0926a1f84e709ca0924133543f8476211439584eb0e86099a8e6c51919ee47346f84845908a08ea861d3e321864e72a1ec4911b4225b441f4d63a432066c8858d6303ad479624c91e4a873036c8f547cb8fae1f2a994d32902e550c606883e6a3fb12b409f4597896247f20d2c1a50b2d360e237836b1b052b86a1882f505e22b82a18d43915e9360ea1884008bbb17742ef8d82a877069c339831aa8730bcc626479f869614ac3cf4597834200d21cec39d0962165c1ee4b4396860cdaa1bc36d0b6a1002a1ac0bd1a0950ce1fd83fd0d6250c60ff8458a85f07e4246542d8cce12328d1c1a7234550ae39a8fe2a85319ac337850ea84f148c2158da4a84b199c343533780364cdaa11c45108fa36a4283841ea8431f84253479f8af2143a1c9c04507261e7c1ab47bf8f7e208aa0fc05501a51f8e0128136895312a43f1941d8e6a457aa0dc8070e6d362e6c592a4872713242628392894b131426184a4a833131426385cd082150260269408a2131314263842f0b9a44244165417830a4e12884d10908210d963698364a82b1324262856b07214a9626484c725490e4e04a8392a8274424a0754118366129aa07c4c5098e03fc209540d821a00d2a05c06106c9502605280d2a80f1d0c04c826903261b4214bc5d7052d501625e8a76a80715ac1cb5401807201f29ffc79d27fb1cd467b53fba0fe482a60ed247183a113a2c7c51b0b1d49fe072927ea7f333a400453f78bfa180c68653f58666188c35d4e43815e390a82dd05b04a9498629192608bc7179c2f186ba9e6710ac7994f4f885e3d3a9f9c20b041a288a9f8c5dd0bb61aea9c3c2190d864e1c19d411986360464339866d083d44ae072912aa3671b248d9461f8c42187c28753ef8b5a14ea9f6c68526ff16649bf53eb8b56170a8bec21922f94fa63098646a2fb45f407a53e78efe43029f2c1490c261b0c19d877f0e221f344158d75246210cc321528982924a229f1c6c524654f8635f92330fd61fb441588130c7e1a6c2e2514d85ea430220ec41d09191f7629087dd0b9e45329efc5470d754f6610c93b2a7ab086419c474d8b5a170c3a68288a4ff16c48ea93d505114966264832f0b6249fc1444deba2fa03ca54dc04704761c2638481229533096c0c44a978bbe107a54ac5e1056d29de2d1868a94db16041d24a4b8efe1dec3b1876f1bd60b6a51cc6671506199c52586690cca1aa454c85ad27be2a6c9f08a3914be29dc3458609152e)))) (q (q (q (ReplayFast.packedGroup 6 0x1f9c19e87af0fee170c69d86110ad6154c8544727a7c61fcc3f3821b06920d3439387af0fee183422c81410e46036ca5147af8b5a528a393d3e30fce18543fb85ab0b5a0d241a5834d2866248a36fd48b065622641a4834d0e4e27544ee89e1123a276444090570986124433091610dbe275a393c89906920d2c1a687af12021c9c4fb8a0f1412415ca198a028e4f1ebc480948b0656226439384c50cc21ec4a4889f3126a4714448869d1036125c06d907510261f5c2e19195107e0eec4ff80f308c6084c45f47b18cc21314a45832b11320d241a5849309aa1fbc3d894750ff91ec630986152946478ca474727865622641a3834906960d344f88a05125a2504446849d0986135406d8fbf0b5a086c68387e70fda454c87687f720ea0eec1e082870cb603d48008727200d1ebea4583470f5e16ac3d889f1140a24b4446849d0436481c6839153016643424bfd13f0ae51ebe5078a090f5e24e24b6c2f1218125061a4834d0c261854a4046df9b3e1f9c36f897c8f63250424987b092830cac44c9491271227ca480d48b065622644f289eb13da27a42619057092219844bf84d50c2a1fbc3fe85ad124522664a0889912da24045098a0b13c627e424e821b09ae1fb440985730d92496c50b496d9132285c4808a1312da282c4f189f9093a250469d858d0d8a086c26b87ed20ea0d1c1a4834b1a0e036c1e083bb01ea481c8008e33213e37c2505c901142627e41a3834b142e522c42a8a0b092252d43f688131282226468394b324b552e628990a8a96f0cf437f54b59202284c50b93e3113152ce2c480b307c152be1a3834d201a10ec82254ad869a3bea480c9f9005e0d1c010834b069a52b4a5789e3231e240444c80d3017a437c7628eb70d0252c62178ecca95f12dca56c347069621f44fc802f0042278ca4c918f141624040698899092e52ae05e8ec6a4a70d2c1a69252a37b085c8de54a98a6e436a6c3c89113ce13149c887610dba52a46c38195051a48644d548b98d8222e2a54c8f9272222440c889e70db9529e3f587630fce21a4a5394a90dba232e06d88caa953062c0ca88db1dbe4b04146929711ad529e19788ca9143142c27e85090a0a0d241a686130c2a22dc6cf88a0a1e7086c87954a5853a0aeaa48c349069a184c30a949093f7131c26289fa93cf036c49a48bb86960d3445d497f86920d344bf8d9f13cd523e1a4834d291d528e1a4834d121a367c495549786920d343098615254552568a68572a90327ec6cf89868ebb175c3ae54758b4a0fea9c8c32f12694aae36385c4a38b16b449a518b91f212f44ee517b81aa0ff2841d2ab27a9418605e8d069b3b268c8d189fa939b083c0c881bc9393188c173475b858a0a5c3ad873911bd1d76082829985fa0a643ae8e7c938b066c18b49c181fe2a6a4ded49908be12dc8304417898e131420b49b98452010c04a91c48e5308a428f856b0e5103be10d80ef09ad2656017802101a525e628e9082923b16b448e496d8b5a25024a6c1f912d924668bd807e91bf14f49c848b18caa22a635486848f5f124c3d748558962425a2b9c347069621542b9887d8b460f722b9c87d139215cc0178021231e034a43ec855212e27142b980b3139a246443e8033005200bc0108d070926125445880d111bd21562b980b3139a21f448c848f10aa341c4e4457390fa15cc4e488a9129a12dc25d9474929b22a42b989c910fa25344dc80bd231e237a4a6c5a3292d22a62b989c910aa525c2d188a90ae62724a4c89c51372125c4de48a98ae627247638855a932271426289cd123221f406d832f091e12ec46f89bd041a064407991eb0df622a487687d51382441c41f815104be26544bc93b9129915ce4e6887d1232462c2478d0710fa0d342b989c51bfe12c4a3a457390fa273410d89190b5a123c8a9857322c234ec2898d9d0fce43b429d8539220e15b43ea8855067a52041d784bd2152237c32c8814a90311c448c89cd10fa123c8b087e721da441c12f84d3137212fc8f191e7132951d64dc80bd11bd462e4e69097292e27142c49481292915ce43e821b139a1b1448c85ad01b621540198029005e0cf4010848f22a6458469d83f10fce1fb4289853721da1eb43ea9075220e462c07a80930ae60eec01c90a91162164c25e84b1100e237c4e289bd081e51d2a50c34b069a50b2a4fc0db293b086c079549b816603ca909c21b2426458aa4ac9190b5a525443e48a986920d346cf845f12f2051c4545499895a425aa4bc34706960f9441e89b8a92b086c8a948bb9176468c452549386920d340a38149292326246cf89fea91f21d46cf8888a91b1b0426a548ba916284c3628a16a9171afc3608a0ea91341248079487876640c2951c8d71b3e23c284bc34b069a425a3d5c5ab27051e9e3d387ab0f5a1fb495183eea90b0a7415e5481892226f2982c0bd1ae148ee0fb81ef03ad480606883e4a11b3bf4218903e8daf088c271427791da1b5c13b89bc92db0d241a585a50b56100c4f2427784ee07e4442908d240206744f8819b134219840c5896ca4030d1c1a583e5107a27524b6c5890d92086c1a4834b0b4627544fb849312da279420185a522a5423613b819d13e2066c4d0918f13e6221449389f723c64c126f3c0db124d09de13b86d7a31e27ca13bc95b290222d436b8de713424b0476f8981137a) (ReplayFast.packedGroup 6 0x23f40c88121141e05d44f6838d08b64f2c50184770fb21f342349231118505d6062834d069606f44d791a311fa0ebc0178021069a034c44a80bd02ea4f2c762417586920d2c1a69432824303141a6834b037a26bc8d18a0911fa06443d88497075e226401783470042134c36084bf01a622542bb80bd1d7210c480e40c5824203141a3834b21be09d434087b1068e0d2c0ba90fb06a240dc1da901486a3010c3d881bd11320d2c1a685f104761cac3a18351085e0ed48174351868e0d2c8028e7d1f0105d61a3834d0fad04860de80c50166123c1d7802f0042034c13984bb23ce26ac43c8d07122103163d880c5024209d413c8351092e05d42bb43518cd215cc8f390970f62226447a84a306a21a1c35086cd02b225821a8c7b123ce425c47a84a309fa15cc44c850b068e0d2c30593b9130e0bc47da8ea682eb03140908275221a07b42b991e70b121ec444c8497080e05d436684e282eb0d241a68175238a27fc47c8d9f041e262417893b082eb353c6ad82f10f5d05665028d4f05e24cf44c34121818a0ebc1a3834b107a00bc010827323ce034a062d0970f6206f44d3849706a20484062868a82430d1c1a5834d2072405c1d99052818b17b41a3834b0f6206f484b89a7092e226435f8349069a101c4d1884b0c2a21842c691e108b203140a08159114a0bcc321882f10521c4c3b082db1aaa048401e817490c30d2c430903a86a31ec424b81bd0a1600cc1a4834d04f215dc20383511346367c15b4577868e0d2c1a69039202e0ed476743518f62125c0de83470696101c4d188611f3e40247a0857706a23552430c34906960d341c694331339212e1a4834d1346367c4ba481b8d521a1a3d8c89913ee1afc0de89a10f62249c0d58277097627cc24784d510ba52dc44247b1869a0d2c0de89a1234627c41d7834711da126c3d889f3097e084440d89951079206e4fb858904ea454c4a6910c8f631b340de89a10cd21ec4344827526de44323d8c6cd037a2684334834d0696468c4f8834706921ec4342827504f244340fc83fd13ca0e342bb9037205e34cc79f47b1875e0d1c1a58681132a437a387d1430ae506f60de9097091e52840c5834d1bfe526419588990e1e23e443486c10436458c3f988cb0f62130c1a4834d00d2518c95147b18e1e0d340de8dff10d2232ca4c88f9043622643609097091e458c3f690750fce215447384c3109652840c5832b067a226c23188f10dba03d4079805d016e02ec0a686d58daa01fa387c1bd10aa526438787b112fe27723d8c1bd2932522c0de9097091e52840c594990ae6083c18f87b102361c7c84188908f630c7c107870f005e06f442a8021069a37fc0699097091e52840c594990f62206c44892eb27a63fb240dc347069a02f474147b192ca2b54438470f837a52840c58855293222644f989d5110a1b0456a831f0ae510363099319107d0cde1a3834b0b4648020dec70f081a1b34017802106920d2c8c786df066e138c2b981f10446034c1fe87b1037a23b44758497247106f624d81bd295622120dec573063e126c44c850b09fa142428281bd0c2222dc92988b28c231b0c30847b191321b0c0198029005e00844ea88e7115a126418f861185ea4ed219bc40d0dbe18444f08611081a463c47e8611091e1c3c3d88898837b15cc18f820f11321b0c0ca8349069a367c22f88c7066e1e0c38e8779037a38ec08f88b28f6315cc18f86c3032a15cca1a88948c23123c20686df231e1c3c44c834906961afc3d88611103616942d583fb13c9184644c8349069a184240dc9d50cc21314195802f068e00843fe87f70ef2203c8ca892701a6434492d47b191321afc247840d0dbe463c3878661098a0cac1a4834b069a1ec4473949710361ff4992877911d620fca1988f090370d241a585a50b560fec47547b18f6215ca3ebceb729623b123d8c8990d7e123c20686df231e1c3c0ca8661005e0d1c010834b041e0c7c06987d721be1a043d8878322fd1ec618f8661068e0d343d847d7841e123c0198029005e008444093d521061e0c08f8779115a26f48f247b18e3a1de489e91e5023610cc755470f881a22644f88a090d7e463c47a86df13b2128c0c78573111a0c7ca1a46df868e0d2c25b887c8cbf124424989d4881b22641a4834b069a522c20689f7141e282482b8a030cbe24e42d8943313d9197e1a4834d20ae280c6cf898d0c2a1984261849106561fdc3f384d904362252206c6df075e522c1958899067a10344308a051282130c496888d0b5a086c9f18fbf0fce4e0c2a8855308f71fdc32d865f21511036a45832b11320d241a684c50cc21034a4889f3238a1fdc3fe880f0ef211ec38789891b3e27fc20387d68e1f1314a4591c5113252443fe87d10fee203c38789f30e4e27fc3d88463117e0bcc0a391a08faf47943d8c3af231627ac1a3834b07ba16249f54727880e4bba23dc34706920d2c1a685a328660f744ff848f107d1036a45840d08f518463098615290511ee33084c50656226444290570922523c30a847b0fee1f9ca46447b8b5a21b2206c1950cc21314195889904364f8c3f3840d0c2630bc23d440da7c61f9c262889906920d3420689ef1b3e260430a847b8fee16b4493440da7c61f9c3ea821b098a0ebc248847b08f21034393885f0c2218543fb85ad125518469f187ed1026)) (q (ReplayFast.packedGroup 6 0x5348d180c3004200a410b88990986059c36f8349018a23b447a802f09b2234c2378d9f11ae051ca5340c5818603140de89d5097a09da0dec14d24320a34334834d0696468c0108029042e22640ba828b264206f44c3878309221fbc26c428b8042059c36f850b00660d241a693b7056506f60148021292a22620bac2170d8218540a3932e829b030c0108029042e226436081670dbe03140de8349069a26844cc88db029a215425e89a7092213643f58711105605d40b9811b08de111491d884b08b2185435086a928be190a0bac0211132056617a85728187226401486c1004203140de80c3134226647f288550fd6269c3e6814d22b60bcca2c884a829b00840de81470292212a061c34d0696468c44c80210ae60bd4061889900420bd401489f1092a353a061c89900521b0401081670dbe0d1c1a4834d1fca1fac415915b187a050403b846f08b218349228646805315cc36f889113ce008410980c513ba215450281bd135619a4a498899272227cc36182f512ca00a447c93211312361c90a4029898a1c4a010c029066e00a442a86df004200bc4f888ed092a27ca017c02f0922127c47a402f91f2126450240218052215436f8899004200bc0619391292222fc44888f9140a279c1458191041a1314203814d13121c9c0a88720829b053436f8964829b06f436f89ab2772097c36f8349037a26ac96081f906964cf4358840313d60234a4291270bda24d408d91d108821f143a740c38d8213647f2821b10d100be36f889913e223b445c89f2804300a442a86df11321f9c876802f029a0084061817513e2221447689f31bce4cfc4c0895b19de4ee4120825f0506249a061c021088a00bc0a6802910aa1b7c44c850b0a0a101c06185ed12c215cca42862f02b1030e44c86df0052215450286c10c261fac415863f0a9e06f445d83470692030a010c7eb105606f40108463053615da010c8990dbe0a2c360850b006613f4284850500420d241a6843c8537226436f828b0d8200bc0a687f30f0a1fac4158463111223c40c8829b06a2046c4ae8573011a449c960812113090d4636f828b04361fa438c8029068e0d2c0dd80b3067b168c1f0429b843622642f6895d0ae6280ca42939d05e226120a6c02910aa06f44d089a7114a101c23189a2805f1fa438c87e70faa1fac3e6802910aa1b7c06281bd11320cf41a6802f1342214c4d588db134e21e445286c1042206448f2846308ee1a5c32c865d13461124226814d029e0a6c2f88479087606ec05c90711372168c7a8429b90561f1c0628899067a0d42017c7eb10561b7c44c850b006613f4284850500420d241a6802f05161b0414d843d916e228409b8d9f087a231c321443d916a17b41a3834d118e3ba214dc8990dbe00bc14586c10fce1f543f581bd08c622244f7857711e2086c8f286970cb2197414d85ed12ba15cca42898505e2430c501429b90be27bc41587c7018a06f444c833d06920d3431f8643088210f428b811d009225741ab87890ae61d643fa82f1053614dc4c2829d1f390a2e45f846313fd00be3f387d521da1fac3e6802910aa1b7c44c8613089a07a40a8802f13e623e4502898923ca1a6414543518c7e110421e85370a2e0124875428b8dbe259467793b90482097c1458934805f1fac3e688990c2611340a886690fda204c014885506920d2c017898706a217b44b092c1267a15cc0fc86a107fa1a1450489e90b1216ac9cc4351837a22ec44c86c10fd620ac1a383490c7e153c061c08d071100be01780c30fd61f3444c8613089a11e421d85f10d82053c222882b0dbe0d1c1a4846f0cbe191c2a78de906a1197e44c863b0dbe0d34237865f070e0614782465f818a0d34737856f807e246223cc5ed0f8e52bc21f43518bda0d1c1a6863b1dd1030e3f387d50fd61f3444c8613089a079423c8659068e0d3480680c50a421b6c1a9402f8fce1f543f587cd1132184c22681e508f2196423b856f0d82112441580c5067a18fc29b802f10ba030c28b90db06a5030e062833d068e0d3480d90170d0252e480c402f9132184c3f5882b0d821f34224863f0a6e1f9c3ea844d03ca11e432c869908ee15bc0f490ed0f8e031419e8441087a012428b83570f121fd4115822d0516213a014c6df018a06f444c8033005200bc19e834700420d2c1a6899913aa21644ee8351115a468c32f846313ae1c3c3098881043613643f587cd0f8e1d8422688e7097e034c0a6814f202e3b3c02280b50db21b4437a87891ff20d5c061852108811d8606281bd1332066c44c861306a227543e6872712fa4b044a94337897a0cda36fc45b0dbd1c4e08f93288dbf1b7c8c7870f08d2031447389d5006600a40178021115a04dc08f94ac8e1f03144ea905f06a115de1a5834d1b390d4606281bd06960d344cc91a313b105d61978926824318541788642818b1ec40de889906960d3406289af234628240ba948b141e04849e58497068e0d241a5834d286627b41c6900509aa3fec1a84121818a0d341a581bd135e468c50483490242280ca1992c313d90d461a4834d1b3e263430a84631186051c17993010c85048644c87b1018a06f44d7834d0696468c5048497024205d45078613069a0d2c8d18a0912d219a4990898d0e4e1f243f3870e82eb463c090c7b1018a0d341a581bd135e468c50484971132) (ReplayFast.packedGroup 6 0x466489b80bd07861c9a39ec993031e2372389c713031e219a389c235046644cc43b41e3848e1c4c06d887b048e1c4c06d8867048e0c4438991790f061c7413e80df01c6036c0f186d90492091c06d887e8db308c478482351ec2089c11983af0b4609ec7b680b30ada147c0dc88470b2603f402388090db11c4e38985a30e7a44dc46e89cb136a1b1456a887a8e4f087439382468e7b1c4c2d18589048e1c8410e873d0e4f1c9c47d473d848e12847f089de8e43237425089b48e2708d4118823304f602cc390848f0e251c86390873d11ba383c433473d898608d41188247065e08442b986dc8e431c5c3bd8c0f0e411c9e2d693b28e4345e446e42ed85da123c8f0470f848e036c197823504623a5474d82d123d516be2d692f686231c3c18889c711ee091c4478a0d220e43bc9c943118e1e091c119831110f623744e580db041a1b14883875521da1c0440780f30b5e496a188c24704660874188886711f6036c2d691070eaa43b4380880f01e616bc9cc4311848e08d41188233063e063c7af8f7522f21dec876876f06221a64330828701b6222c1248f7910fe0b142d184b110e61c4e8f082e68e1f08d41199133048e23644d48993042221dc06d89ad0b5a441c3aa86df0fde1c048bc9161036e03ca384c2bb226204da37ac5ad0dbf1e0440987830e02091c11993990b5e3852367c81324b512e61658f8c85af1dec8768783065e036c10c853b05ae07aa187c22109721b3a003c30f000e0c42367c6cf09c51b4611a82311391197e4c889c7042e229a32ec5d7250e35522d8c58904f516be2c480b304f5001e13180068aef4db413d457382820b92181c3030fed142e2a7825c865b0cb411a823104663e447be8f6b060a0b4e18382d105a6434a284c7ed00ee45ca282c49d110513f624e89ba89eb127c4dd44bb91ee0c7c4d4447590f621dc18f8866889308649ce42678f9620fa123c247046a0af44824249894244da123c247126e21ac4648235046644cc487818f122a083c23a86c727aa1e0c3c0871d1026092448d936d017a493c13d8e8b1d3606e42518589089234442e04249922a11d436393d50f061c0438e8235046644cc487818f041e214411883af0b465124059934d0372123c22491e1113a464c485925701e2035c06c8001049200ec11a82310466035c06c82671ebe3dd478680fd1b1d099e11a82270ada099c25d874b100e005c71c828f0a3e3c4a123c937048e11e62d180d12891091e48a886b08ea1b1c9ea87830e0208d490c890f10a2089c1188233123611e4a2480b324ae03c406b80d9000209242c6858b09761cac11d8f091e1a3c4c133874b0e8a005c39c8246897708d4113823104661d0c83f86d104ce3d7c7ba8247851e091a124c23104663db479682491efd11e648d84750d0209e40ed915d28fd11d62f68915046a08cc899890f063e24144648605127a11d444e847782620aea23ac915042a0bd443590c3270e24c422d89288893047c49243cb846a08cc899438f8c2a051c3888763105605cc94b86430327046c917416f849613b414a407d8b9e14f4290803f067e017c11582c511be1cfc39e87390f361bbc3c8875f09ea4b9c6df807d06ae0f2c14a85af071e03740b7816b0326366221ec64b0c9e1aea1a8c1d1069b02948cd434b886e10c47ea43498a7214642ac43478f2e011c38443378c42153214dc03f20e10a2e7568ff103663bba0bbc211041e083454240c5841e083443d402f8d8e339a010c021051615ca010c02108ce22442b9802108da119c45f8215292603148e2802f13ce4e743bf877b0e2243b40bb80770aca09741208289126905462908358818b00842338a0f004211b414d80c5005e0d2c4c68a0313ee230c0a885730d92353c8ad849111fa3e14504428b805e46ca0dec49d1a9d031606288c306920d346cf8a03029215cc10a8021005e0a2c03b817708ce1c449f38a0e818b11b401040338c3a1c9a017c02108da00842b2834706920e2401780c5117e01dc01788651186086c1a4834b0d8a4f8c3f681bd20ea22cc8bd80f4805f00bc010834b05160a6c2b9846705de00cc4ba8981130a26248a0943d11ae3e144c340338042095c12d850b0066188c4e4827705690a6e230802085170d241a380210aca0e220a6c5ad029909de36592cc837b037490741598dca46b429d40c38b9a10bc930402f8ae60bbc01780c310ea24340628989069a0d2c8d1898705f600844c08da109221fac3f387cd21da1f5423089850292101c226844b0d2e1a6c23a853b050e237c39d907d1cf903162338020818703140618870818b03140108623005e15cc99e890902b200841948215069a0d2c8d183491b3e27ec2d8895d029206f44b0816704ee0644469828b23a21d543f7923312ca088425d8d628517097c8f342778b62085419487250ea60a1c12f910c837b062c0fb872500521d4c0a6c241051103160178573018624244aa8349069a367c4ae81490696468c4fd8021018a07fc0148241029905663638968829b0d341a591a312c20854194814d0eaa1fbc0f5819111a625a49f1918f12c9053614485ad12d103161a5834907f9030e0108623267900be2b982ef004200bc31180c3267a21c2061c0d506920d2c06d80dd1212248c99d8402805f243406d88748053188c1754021913200840ac834d0696))) (q (q (ReplayFast.packedGroup 6 0x273c034861306061f9a0dcca0d0d9208d411880c51182097415e82bb00ee181408d8a1505ea515a062c02d046a11da018c54f005a08d415e82bb0bda1814098918f0cbe031412380310c8a0bd445e88631f7e2302062c247138e21ec7df89ca8063091c50888971f7e2852016c235005a031443388dd119e00c493e82bd11aa117c2f6860511de23fc1789386818b091c0df8893046a08cc8998877031e11d443d80c527261e0c38e82272682046c0dc80b304f616247f0422790de06fe123827d037e083406d8235046644cc1978231044e36f413f89ad1402063c263828f0dba1dec140428f846a08c42b94281a7aa1b0c4e48a14844f091c13e81bf041a036c11a823322660cbc1188227050213140c8827f135a262c50a86610d860bc430a93d50f06292c0f582d11ec50a06113827d037e083401682450d9a262c50a8a070d860bc430a8667095a4f54343877f0bda20ac321422784fa06fc01686cd044e1624140828f140e199c25686870c0a259a147cfe1048d0a061138589048e09f40df8fe104f206fc4c582811d62168c4ef4281832213140df820d005a12dc9b689df017a1c3a113c27d005a08cc1318281140e089c34584b70aed0a0613e81bf04ff0834122c24522fd089e302827f031e1314113896684ff00b41318235046644cc4d689a5098a064411342638d9a471a122c6f5048d089e10681bf048e45fc3c1824501b60cbc0f58281044d0916235802c844f091c2d6820d037e45fc3bd90ed0a76036c14387850d8e08d41199133065e089c451889f1092098c16b824505a620e47898f9504fe196c3af4281805a051c0a4845d130509f60df820d048e036c01686cd046a08cc899873d139609f413c936d096e1a2c34491e10cae199c98e89770502273c30289488503270c26282470b5a0cbc35f91f323f2229c22f89be84fb0834123823304f616242d189b5238602f434a86bf0e1e273c130c6d112ed06fe130831f046a08cc89981bf005a272c13e82bd0c0a273c35f827f248226d213fc24704660ebc8e1936d0b6109f611a8233226649f40df4031846a00c4118801f0e11098611a8233226606fc0188231003e0984384897284c308d41199133037e083413041e38b5a078a130c247046a08cc8998993135a0af42d6860513620bc40f1c6df273906fe4a1831f129100b60df802d11ba08d41199133138e1d2c4e5824703c609ec059847509ea341a0f1c2470b5a16242d1872122a506fe0168235046644cc25d874b0d9206fc13d85890b4609840f188fa84c3091c18f89ad0b5e265a0dfc235046644cc01684bb037e091c0598261063e26b44a185ad08ea09e436f8d0712da123c9ed89b084c300b411a82332266233c12388fb0b5a12ec05981bf08ea09e436f8d0712da123c9ed88fe837f09840df89c684c306fc4e581bf005a08d4119913312ee11d411a82311b7a26fc11991330e7a1b14123832f01b601a489888a6837f00b41888235046644cc123832f046212ec261874b0d9206fc46c88d511f60c042d692470fce1fdc30682e683c7091c2d681e2837f08d41199133005a12ec364874b048e0c7c4d685ad037e078e2c49168837f08d41199133005a0c7c25d827b037e127c4cf41bf8166091c4d68d0708e900b60df81e3005a23544bb86c9048e08cc124897b0b4609ec0598fdd10e500b60f1874b062208d41199133005a23641308993048e09fc13e86c9046a08cc8998249132e168c13d80b3233221da13fc235046644cc123917904920cb43c1899703ce036c07180df0e3a1b62130c235046644cc12385ad135900b60f1874b09860c44123832f046a08c413f8f61060a00b42d68281139645e43c181eb058e3d8a016c235046209fc7b08311060e0c14123826303c61d2c261832f04c200b414482ed0eaa1d4c0f582d50d3900b60f1874b048e036c01685890b4626d443392f7112500b6118824706220394784802d046609ec7b6851f051e164c403880b21421cd48e78cdf1ed213947b3428f84661c9c13d4261846a08c413f8f61051e0a441888307060a091c130826303c6130c19782330d9245e419687830ef6036c071871d0fee186c25c827b1eda1c4c393c3af26d91c4e1188f090a3e078c3a58311044e42a442686d910b512e61188f09044e16242d182790e4e3a54021824910b6344a196d17921de0a2213fc311048e098c0f1874b09860cbc11a822704fe09f4122874f1e260cb436491790ef612e4389818f06160ebc2d1884d0fee3e5430b875f8a3e42a225cd1790f0608d4123874b09860cbc25c81ea865b1d2c26189cb0d8a0cb23a7c24704fa09fc261832f060a0bb4169474b843a084446e42ed8d921b144e541e391ee078c12389c7111e283406d925683c708cc059827b0b46276c05e888e837f078c44781e3138e23dc0df89db046a08cc89989a90622091c11880bd26da3a5413f8a0d0dbe4e4a0dfc235046236f44fe84c7041e08cc89989a9031e091c2d1827b0166223c06d81bf0f064f5436189c9142106fe123832f046a08c438e81eb037e050417641e3846a08cc89981e303161cf438985a304f602cc8bc87830e021d2c46c8867032a48d4479839911d11d2e0c58235046644cc0c7819110ee269491a839913351c4e11a823322661c4c4cb818f11c51c4e11a823322661cf436481e70e26) (ReplayFast.packedGroup 6 0x3c75a464d801e193235dc00f0fb505ee007817a8d67003c6be46a5801e4d2a2f1c00f0bc517ce00793f08a7f003c82d44d1801e4fd2267c00f1b451336007853e8997003c8e94111801e0442033c00f00cd109e007911886f3003c1bc438f801e0e3a084c00f02110f5600786ba840f003c103419d833a12d45ff4203823e2aba0eac20f063e2d0c89e400f840618c400783871c520dfc6fe81d51b5a35ea101c1d5001e0e1c71485170996133c6b28d591c7e109a0eacde10706003e681800f03aa388c26584cd040612fc1ea83811cf235821eac00f1af600f41ea8cdf0e661bbc26885f302ce36fc41a45f38d4a1acc2f944d19af63bb400786a50d6607d421d84d102ce17ce88f85650ca9134666f87330dde149401e8df71b7e20121eac4cb001e37346bd803d099e37cc414852304761ccc39886ef101a17cc318863b08de38a40b3837d1b7e375a101cd7b075e34546f0800f06ee0f541018e3687ab059c1c08dd8840735ec01e852304761ccc3778dbf1bf907d62e687c4801f07d408d87d910a2365c26684cb03aa388c0fa88470fb212fc4288d7b001e080c26784d10ca211bc9b98b8f0a0e0e9486f83d48fb30ebc6bd800f07ab34546f0400f807a0e047148cf9001d07d60fa8203031235ec3ec911f1c52356431883d5101521460ea8e230996133467644279d5e386c95e84271c6e21446dd48538e5a200496c48359aa637cc2928df6801f38a4007883519ed21462908dc2909f157c181484d8b9a3512425c5030c1520fe01e922d21ea20fa424c3c11a2920d641a883e908f07543408e22907f00f468748218e8649da3dbd0a10f6e208232ec2fd0cb920b629193a88d5b145c024835a83ab07542d1848f0d5a1a94344405d80ba1b52405c0471a711f6610181f50ca22a6488f41d5891e1ab435284cd09a21a2434392510fb24af40ea880a83fb516c60041d583ea07f429692e103a9202e7058e1b1b9e37823ecc80b099a1f64412c825093e4e7a412cb6509222d82405c80b1c160ec46f088251016382c1dc852d1a61202e935880a905317342e78de5084e36c2412c80b1c620edc705480b899a134487892b7101637bc1e18d2290170ef41df8d3e8fb3132c26687d916de2d9c24b8b748fb3132c2668d8500d232ca303c0d103b517fe30385ff06051f2e6a8810b0dc20ae4a34813a8f8b1494025842f22a11ec62908435077a1b6c41647afa3ee0ada3cdc72b1fc51bce37992788ed31b142e244b381b61c4a1efc4a120c10e7e25b83e2819312cc064839f07bd1d8636291828ebf02f486b4673834e19cc98f474f834e19cc921842306351d2e10f912703a51cf607480348e4f187c1368daf06051c8606680c702c11c7e2ef90991dbd1c4e10d90f68e1f148c4128df88e13012c6928cde8deb4b3c1b346df8cce1a1236cc05724c51b462a193de8d2b429c0e0426784ce00ca010c0212451197e01094788b3700842cd461f80424dfa07bc02101ed186e010944c8b5f00849f64577804250a20d2c021034915ce010943e8a1f00848f7450d80424f72284c0210c3d141601091a689fb00849fb44f5804249ca272c021244512ee0108c2c897300849aa447980424cb223bc021268511d60108d0c883b00849154393804246e2033c02100cd0de60108378871f008487f432d804242520eec02103b90c4601090e4860f008483941538042054a0b0c02102c100d601080348607008428742ed846a08c489842d784320cea16ac5ad25550b461849464858f0ed41c942ab843a430a0dfc50d037d0a463649380851f148472042818a323aea13fc21d1b49098605284e482b7056ca2041a183421072122c2172611089e108871e83c7086c9be41c3841645620dfc627055506e62638768818b147c0e1406989464efa031c0e926d500c63619196805b443c6ff40078062018c003887b10fe09fc4478505226d001e003802d00d2018c4ef918f0062283489b849d13e901a610c80310489001e03189cb000e086c062406388f200b2003c2470b5a08cc4da800704f6162413f89c709fa454a003c9b5048e036c059827901e61bec3b781b90b1a018c00384c3098a271c13189c280c701a4018802d046a42fc4e184b504c63e4c27e89c6800f091c2d690ed0a76441c3b7885701b601a4018832f060a0c1c36e8063000e1fdc13f86c5138d06e612385ad01b603cc37d90ed0a76441c0348031065e08d46ea8f9521920c1435f86dd139e0b441304069846608d489980690166091c43b80db006226b492b899280d308d4119913310ee00c4123827b0b1226b42d693d9132500c6016918f0062258c437806912cd031613f89c680d3086c12385ad01b608cc9f193830fda162483a949b04f500c601680311396463c0344031805a08d412382310062031411388c5112e285410985ad0dbe4e744c78dbd231e11ba018c0310d8608d411880c5037206fc431821505ea4e743bf882b071e21cc6de888726260af20dfc1b903c6031413f821905ea06fc45e427fa31e00b20f1c21903c6091a0dcc02d231e06e20dfc1bf10c609f617a91b2837f091c11880db04ba14249f14069844e031432f8235046644cc4e3899310f6229c4e782ed037e01a44bb4227846a181415e41bfa3ae0bcc1c787ea80d3271c12380db098616b41978235046236f436889bf27c6)) (q (ReplayFast.packedGroup 6 0x12c72949f59f6e27ce68a8f1c93e33eec68a8f2093df2bf48d28ab893db4eb418c82a3063a00d40fb81f900e9141606680c70a0927ae35280d293d32d84643831f18e1178e2f1841e93cf09b418e49e593be034a4f1c2bd258e0b024f0c12d06f1277e052826f0b0d27765958ba7063e2ed242fc85f1f6d276e0758108939f00944e749d987763f0a4ebc89905d50f1e1c680dd078d275628e8eae875b02941d6462f87aa003c31749cf804606a442847e380321f8a4e5c89905cd271e33e83d48bf720d49474315862a06a22fac5fb09d217d24e1c5ad27050ad608782b491b7236c7db49bf88ea0fea4decb6f19320c7c63e49bba73a0cec4dcd2c919b126d66ee8327078238b24d8cd151aed26be7a284311db526b628c853919e9268648d89839342260a4d5d00f1a2a3d1a4d4c14718b501a60348b6e91ab235478a49a79a2a26967a2842f1e99268e2d685ab16451d7681f8f8720621d747d049a1877e4f0249ac1f71269267e2bb848891771ac445d499da8ba11ba359c2b5264e1aca3fcc0490ff1243e0b0837f08b1043e087890e93370dfc6cf4999a2520f724cbc675084e0cb24cac5810749264e6d4850728d526462c083aa931f3cc4a228e90931b00a4159498b8d9619524a4c9491b8d262699385f28b0315f42c0498788fa10824c2d037076a3b324c1ceb7077240124c0d0151a2a3d324bfc2f5108525f6301838e92f70ff41fd81f103fe1ada4bbc3330c4615d24bac59f111525ce365888a92d31b2c34348b7866622da4b3cff11d8e06c477e490d893a24324b2d00d085640524b1c6bf2385258625a81da92bb0c544add2d3056d15ee28084f90a0e15ea4aac46f210e51cc6cf4953833624024a1c94319d12536721943b19d1252685592e6928750ec96d494199d20f8249ecb4b15562ddc4918b2a8183146406041f383e6074a49ccbbb196a321c62a892315fd24de23a8400926b07bc0e942038416080a0bac2f302e9248e10a89228ae7001c2b94931842a4f92496c51f1c71048636181208f5f17843d747dd88761f72272c62d09c9100e2d9840292571b047f2466b87a20d420d0c66b034124a623e83c909f20eac01584fb0849249e0458085124b001c01a44278482109a279c20d2105103e279840e924716b4956491d845a501a08cc19f023109163608244897708d425d441da63a1072442c3af1109217ea3e8fd0855b067c15640218b0a217c01047a79f6e3b9c21d8fd2878f1e9c1e348cf85d24c7418347a9919e08c417243c5878a1ea48b1491ba0623b1c1da900e92333c747768fb68a0b4c74282470f8b9a1c3a48acbe110ce3002449cfd11f6e0ef47e6470d8e1a224a488cc0b15a20bbc5f442ad800e0ab418e490f8226081a486d00f1dfa10ec825490b87763f1236fcc0b1a4e2fea18dc6df0d150ab613682ad0635242656392fd17bd160e28385830a820f52482cce9262a44a210bc21715dd24060558270915b22b41ea48ff815a0e9a47ec5f3171d23ee355868891f304b409a803491ef3fd475683c11fbd23d6099812b0069077e0ef823a884f0c2421348f38b9e1ca61a1872891e3001c0ec81db009e143a243c1a5090d049e216812691df07dc058830689970c740cf84cb063123b61bf833690bf069442f48eb8056392a3b3c0e524b11d9616e87670eca1f443a980332256324a474c29d233d239e4128cb9196612645b3482596da2092471c389001e4d1a314c6290a99237687d8e9091b74f347e648d980a6133a46bcef3052d23562e78f4c8dbf1b7c25f48d3907a07f22a0c5410c5d17a62f482bc90bb37d442e933115dd217642e8d72919f226417448cb9132467a464c18f044d231e35f8646918b4bfc55848c3826611e2460c16d01c122fe31684b88cdb19b4338861a91771aa445d48bd9f6e18ec80a48bb8b0e226245cc5e3221d14fe213853e916f22641ea48b58c4609da459ce911dda3ada456d1d90c520c0a453cad105e62fa2452ca5514360bbc52848a394fe2a4c1788a689127313c4498caa9143085c510489fa0a218ec826489d9d523a8c1db8ea682230444887485d90ba0bcc622489b99362c341778c5e913318ac31383028917069424548978c2a2b7a2c0c58107a9225610391d902c9224e1798af69123029c075488f843e074a446cb9d05de2b02445c5090ca922260be8183040d221e96f8ea4910b165486f488390f61aa413b488188aa21fea1684be90fb09041848207060e14fa43dc60510f31b2c34241d783f207c40eb469f8d521a7c32a487788da18ba156c2ad060521d615282bc90e705fc0c3820690e3109c12a486f8a1e081a436c10b006921ae52d8a1b023e28c21d0c3a1016121a642193331561219e178884290c7218c3994865816200d2242c5770909218e020870b0dee43f2430d28515ca50323dbd24319d11c1618a827a8997132c15943ad8b020eb2093c0ff036601043db8705024d068e0d1819f0069217e05683aa90bb0bbc17a8c5690b707c48d548598666055c1034857a3ee3ffa337c4331ced100e1d1866f285e100a2bdd1290af60f8242ac525229d2146038806f040d211e02081b320b120d620d8422905314848ab480b805604ea402c0ab040d1f6e1d483a70b021222368c51f0471003e00786d0887b003c21e45a1801e16822bac00f0ae91f660078f2e8f8b) (q (ReplayFast.packedGroup 6 0x2d7e59a82f515452a1e60682f515a50aa613c827508d2167c2cc800718ce2264199845b0d9a16241c1879506ee0e0400d8a8703fa4de412e8241049e0c0c1888ce7055222dc53a84ad0b4a513c1fe80d51086318c35f874d16be2c62631cb4126b236f2543c27904ea167c2cc8589000e0974543824f06060c4415488b70b4a318a633cc6708d2116c366827905820af408592e1266e108c8a38687095a513c6eb885d14de274446e80bd1d8a3b340fa8eb69baf12b4a27827920d227d26eacd151f6d319e2348ac30272319c6884dcd8712370e95d825c9a233b9c7e98f1d277a3eda633c469158604e422d859f0d9a16241c18795070214b400c801d04ba09049a283091172319a59dcded1cdd248e5648be118022e044918c1a950f33e44218d1116762a1c6dec0bd1d59319e67c88431a222cec6338a87950e3052633c0bd1d0a3b342198ec498c74d6467c884317ee344459d86bf150e470c6318b7e96bf083405e90c8950f2b244988c008d73081435c800894d30db42da83fa816306640584a3d96fe295449ec3df18191e1e90f932a83ab169455281d516be24f45438a69147a1e1c54e8a8518ce1842543caa5150e36f449ec0db127907565528dbd17b22e9c55e8b2b17922ed4964811f03a936f68d99383176d36ee01288709b47368c21c842b1df536c621393069b5f1b146564d6587f60ff403793448083359402080471d21359676d80431d090a2e6b2828a9b533b6c7a284331e9934666d1903f08663bf25fbcbf71a32301a6d2cbef18122f7c1338c0696772cec55189311669368e7819045085a412a6d0d1cd209d36767378f45204a47348204a3f947e2a226cbc73d080115de0d285769b1f09ac151892696632cc45a04d878b9e074a6c2cf29036e3a420e9d299047105ee0bd81d29afb180430f4d7b968e2d545548b6912462c82598cb19166a2a8c4918b3097cb18545f24d119a22296a4bdcce912f530ce5c3925b186535960da81b71d092bd6003855f06fa35946734a17942e00d23c3ca2b1432287c510831f0f0d2b9e5738af49ae7084426e4d619ac2258a6b2c61f0bbe176c9d3496592ca304a6b0cc1b13862e026acc6bf0b85258e4218b8b167e30ec60c896314c1190e36086429aa7076488589009a7f36449884d3193863032693cc1b14ae30041558c1890cb19d433d860110c92786120830913c1209633d84979312182a034c825092e01a2692c45108452a1e8d98d5b150d28f65198c631479344e0fc81f103a533567f98e611e5247347f34cbb9dea3bb476d47fd8b5a1ff2638c3f307112d7e5af91b3276232ea4e2c9c5137630345bf8a5517de30248f18c0a94eb29d41ea473d81ce1cf25bad25f0be90aa6154913296bf323c5d689c3191926ee8d98c3b16ea2e2a49ecaa5127a46cc26b87eb0fda1d8c83a949d017a2d7c5a29297154d24f655289bb01e602f449e8b5a93771bf483a87630f0226ec6278cab252e2bda633ca8518e228ea40dc6a11035318e6b793b08c3b318c633861d19a918a68a5925086e70dcc31448eb883e443c475929290cb109c30f41a18aea001c13a82790b3e168c3e28d13097e0fe41f9847506de06840d288649a4707340e382069a2719e43e2800f0b6d344650d8a5512622972405c01b1015261680a8f4d130a345262ecdbd18ba367a53ac4270b6d29a65128a7f152229a44918a48946f29fc51b831f14e9343e29192990475343619f83452019340e7038ddc99f3296c6028b85185608645ba4cf5959a301413e8c2899db210c59c8a5b170a30ac4b18c1298b7316c7944ce7800e167c1888686997b296c6028c2b05562fa66058be917162b444918c3a921312748d989089273259449c4cb988a2178a63ec5ad16fd24f66a7893c98e3353c18f8a78988b31c46228c7c99271afc7f54c7d9e663cea638cf571e9e3cd2630ce7b1cce10ac7354493984e124c6094af598522ce425085a31825239e6388c1709223062034c82500d2239a579c21f18c10c5e8fb8fff062d2b9e573849d093e168c59b4ae7967e128c2d18c18862f0c6418b85e721312b5e56b8ae715ea099c5794b758b5a4ec224bc8e7092e128c5ba49a7a07e412c217900e92cb26ac4d3896498e3127424b8c34872707640cc839298bb31747ff4c6183b6442c6a54c5da3ee42d262dcd151fbd311621a84291ea530f61979438985b02f40784c0f85f60c8a5ffd0a711bd2fee0228e90915b1aa435886b51159215e42b928e97c73cac76b81b31d152dde1d7944f097e268253dc8e7135528fe53d831f147d2dbe14e88e90d520c625b6cc8d27762d9a5b2cbd5185e2eaa5a5c1cf039216825a1ca0f0e9515de2bb848c95fb00ec83c4ae59f6e10bc7e54adf993231741788cd095ab210c60582f117d12abe360912d0d8218fa555c843180a0bc45f14a6d814e222250aca151421294611183fe94970c443424a1782a601d250ac131141d284e44c919283c33e040f08f8a942304c43a54a0f819a031c0a99116900b029c4024a0d8b22282e85786d094133bbc7948fdf01c23fba503d04308623c02502cec508623a12501cc6105de32722f4c5e913c51a5634a92e693a327445a28aa705e62d7a500c3e110b91aee35d82ba91df07fc47749ffa43e47dc53649fd991a4e8c65e49fb9086302c17a8ad093f31aa42a649f7807e) (ReplayFast.packedGroup 6 0x1c0ed906b20ca0e4c12b808506fe0e1c046808b11e21f2c104822105ca1ea4237815d025a249c0588579033211643c3879f019215342d2891b11b61c349c18860923721744fa415d9b2a057430547a9872609e446e88ef010a23c4110808d08c2181413c81db23da1ea42d18dff02491ea613c81db101647b42d18dff289e26844d5439391de2374003827903b614ac835890d1aa241942cc918f0cf61ea46e6825906fa2bd403a821f072524362b284610c9e09741c48dcd08160db44bb832c92130b0402b93ae91df237401685650d3e25a2473d0271ce23d1c8e6904691bb1a0446e8565000e19fe2cc867f12e92376340802c90cb08c443248c38b2a27fa45ec0ab12b922de17a893086e716d41b948818ce2279a436c23510d90b4e19582d290fb07dc440471b841a1c6a37ac3410de9160e2bf85828e4f08c443e43cb87961c9a2d7c0070b5d1d8637f8760915b169c2d487f4913323bc4eb402d8b4600b244ac0d12621223617a8c46907f22345dc436f86de365a3e2d35709b11e1e237944708b116de44c85b68d9f1acc0db81b51d010a2e14589668d673b8c7d881b31d3d19e6843846e8bcb033c02c45b791de0ba22bbc16d1cc113d615982b102264432249c6cd095a5092092c8e7092630a2073cd4b2352055c3ec402d81ce04949b88125231e00b226ac8df2005102e12b8259244d0de678588df1e7900b607382bd024a09d48f3827906f24b8409a8589000e00b47c2944708161724150898507f221743868a6f10c223744c1913b099f148c31d81d28817167c2cc861f13c618ac47784f4805b049407382bd04ea479c13c859f0b320de40968007005a17942f58dff24a2102c8358485a71a11ba205c0e7057a001c0928379025a16642cf827523ce00b415085eb1bfe49442f292e10b12123c6c185a507f21c346ad886087f324645728fd2805b278c0d084e5005a49421bcc2c101cd0b76120830906f10abe631884283b326ec5bf8d311815067604480830069066635088ac81cf04948c780e7024a001c13a91e704f2167c1c0838306ee4b8412e8b4303b611bc33f86790f2a46d46d840e7824a463c092827523ce09e42cf85990b12001c16e83f908c6067407388cb0332239c5558cf88333210c0cc8ad515564dd46d2821b05e212120ccccf91b4a353c4dd821914c1039e094812f043e352c15781bf066606640ec88590cfe039c35943f985ba046c2c483f908de421c561892317d2242465e43f985ba049413a91e704f2166485a8d4b055e37fc2f2833308de202c4ce944f20161f144d0896485bb049413a91e704f2167c2cc858903b6258449a848f0cfe19e416e821f011a062216ec00708de22b416e82e91586248c5f48d4f138a0f1610d8a5485bb11bc45690b508b2344480588b715850aa688a8b73193a33441248cb683c3128498241a191320c0c23a855f049e0db42a6414f84364c0a092c2a9024a162442192c912c6053c5528a8709ba46cc3f68b7f0d9e30320a7c589024a0aa416e8963108602340a783ff041233b46b0859f0b12001c04692c907fe0824573885b1b7a15dc0d0834f06ee0f141c583fd0666166446588990b6e4c3c3e28d18834309e4199800700b20e24486867f0b3222640d0414f8b120494154896310864b2457384d50fda204c2cf814f23662dfc92d8c0c829f1624092800705520b7442192c912c62b9c26a87ed10261e1c2318c330c261fac3e68ced03064b84046827904ea0ccc2bb83f903f2133c01b838925be0d84632844f080a0d14205814f03c2269c049946d1b2623721fcc08d0552001c09282dd0b12258c970884325922b9c26a87ed102615dc12e8787213a060c6de827910b20e249a3854b07f20fd42cc88b70cfe246a3c3cb8124b6306a2bbc2590b32284a16ec1250552162416e8ac3154a33b44b18b311a4e26ec6a3890885bb0aa40468463024a07d62c4884315ce258c964948d03ea1fac3f6854f0ec6204c12e8c33048215dc6a782dd17bd15de4b1884326ea245410d848505e22cd449e8b7e890b2dec4e18bea83eb210c4b1948d0fd620ac9cb8beb006230320eac8bd2021049615480070b32167c092889909ca13d40ab846e824b09e413a859f0b320aa416092e1057a042c2c4885703ea4ebc3f18125009e075446d893883ab089423782bd10ae451c1468589000e123c33f8787115a278c281825504ba0df422c81f703fe08040ea889483eb0af442b92e10216001c0c281330aee1a8c33f81f504ba157c1be8d970c5226842428a7a8e8f2d245b982f116ad1a1e63087468aef060c0be8185057a215c085914725c21a1c25f878713c6140c0fa825d06fa15dc011806300ea392c0fc942c8aef04cc0b38007118606942bb80a9040e0c246ee8cff1aee340c41f41f584b23732092c2a9057a09d46eb885704f2049433f870d10ba27446f084a11d263ae476981f51d9d37a60ab8de7913213d26f2c2b3055a0ac26f0ca6f017a27426ecc2590835049615e82c10216046c2c48dd7275e4b843f1885d14de27444309147009e083405e8687024a123c438825d0a9e170440b871d0e023b72633c0bd16710aa663384690552375e00382c1275e4d94027861f1b7b157c127825c855336f41548469027234426dec4690b122a1e0fe937910862a1c35f8b5f2386318e5bf82f51561)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xab40b0813b11121ae444289b11bb9058630585db0bbe24d40f9874b090a125a03ac1950a4e001c2af85650162463c300827b0606096c12c9129142a01d425e867d02c2065e20d846e82c3001c50a827b0afe09b413781970b06058400e81350d7505862f6854f000e42240b085dd1a261b8e2e3888512351776691812d0e7a221437189f4832f001c50a81f325523774535891a80eb0654058800704b6157c293860104f60c0c137825903b64194835812d026a00d41be8074832b02c40ca91e10bba001c2b2918f032e177c43cc37d08de1c8422c41978a4e001c2af819706051916079949d0f0d065e0cb918f000e02c40ca91e110b2177412c86450fb7159423746e38e1a218453793e11f7e20fa322c0d122ba07140e58505019a15942f6854f0e42081c61c812d0e7a2f0c386886114de1ea49d093e115e9065e0cb8565057630e20cbc2590bba02c40ca86a323c2031c0688527000e157c1888565231e1784181827323ce161c28292e9056e4a3c91d8197090a1f6a320c035049a0ada2eec527016206542b2918f08ee2dcc3058c390bba03448678477024a23ba0cac0c7019a001c0e881cf032a0f160a98a98832b09cc8f38259096a123c06380cd01a202cc2b285ed0a9e001c8c781950c1a1a6c282864104fe19141e286e319a634ec54946458c8209fc34d8a6710f21c3432248799a7621e2533c8610c8921e653786448c831a6c320861514ce313c69d8c508c832a246568d3b195506568c781950c8221e45448bb9195a3efc6554879a5922f8431f8bb5194631b4654882b065e16b426286610ff519068c7827f078a2f8443c8a2b157a2c4c3208e14878b463c13f86e3078a2bb45848b11162e28b48f18ac08dc7336469a8a9d17b203cc320d0c705a90f163648d4f22c60bbc3f6884320ea204c1e28e1505aa2a7a1e2cb9d16ca22fc5e8419596160f143208cb7190233345498bcd032a334c3718cd08c830bd43204b0b961a289455d8d0716150f165d78c9b19320f142d693a08c834b24320882f10621fbc3c28be9193632649f18a7e97d309fc19d4be18f5244ba5e1c89313e922a635088a88a1b001c2864b7798162fbc1688c09185e301a0fdcc1b183230446708a5683e707ec0f94b7381a203343ca4b5f9e360ecc7914b4983b609ec6a98271043e202a0efc51f03bd2cc60888206847f010c953823e818b03144964af7a4f2477c71c4af58b5616b45e14ae7826a0162426c34510992b967d58faf1f62373c7d34aab8322459a4bec241061208c44be4aa7871a1bec3d69174954b0e348ba447b8b7211ea543c2150c2621e617a8dc48a1b143443c4a7b8ada09a237cc0450df2472a536cb9505de2ae210bc217191a08545824217843a085a535ce111a3a34a20e9c52303a51e6e83f879a93ff0bbc5f049f9a1ce47524f8d013200a0edc80749e7877a521a47dc3b320451a8e35188fa81e341dc07849db807a4922094c12f025208cc01a850f14d920d641a885693af12f40ed49c5841a02f40dd49bba0860ecc81749ab88b60dd22a1c54321c5269e6d18d1893434d74237411188aa04424c2c5390495260e137827a92eb1a8c355868492cf07e49b193f892cb19a44b1c6cd0d0925767eb8f30918f3fec463493d897e2ddc42049398546046233fc6810cfd24c604a940292473b9c7db84311f952436a2e908691e3461411c48efa91226aa475cc55196e0bc464348dd8932335a46dc23100e600d2459d02b1cea3d2c845904c91433eec1a58eea909713dc4254867800e0c444b441998332116242cc6a722dd1b6e4338bea821f148436d40ab8666216408780aa9133225c7ac851b1eb5225e28c85150a263d7218acc0d1a9e30ea055c0ab062921c63578684904b081c08788bc8f971c443e691911aba4a223d4c27f07891e1e13f878704262a123cfc61514d5151e2a383748f0f09fc1e28af68c531c0407945b78c26225a2dac213187914ae34289f914950d4e28b8352878b086c45040eb813e03aa1c9cd6f154d0cde7e58fb7123210c4773432d885a3ee216ec42704a90ab601582ad04e1094e129841c85a30f14605422196be210a104c12905b907d6a3b90ac83430db449b409b81fe10b404d40c98a32380c2ac40b1800e237447780b107060e0412e88650191057699b89db026d03261c1838104ba0904184852b0b46166433a867b0f2a07742138019065a0c0c43885e1210e467c174932308dd02c647788dd04f209d400380b10192095c046808b02ba07d42d185990412246c29581a11131082600388db134206844e88de11d8e128c45941a18c0214ac20d815b03424b5431441f582ba1814477415d8192023412b80b111de237409c815d0a5609e430585a30bb6178417381f482bb02c447780c9011a04e4045838706fe095c29588dd04f209d42c4800708c2168c2cc86750cbe17f419b85b511d60a2c31489a1113235ea064c0c9000e23bc0ae825d0abe35f20aec0c910ca23ba064c00711ba23bc48680b10a5609e413a860b0b4616642ed85e101920b9c0ae813903eb2b0c46d89f10d9e2cda0aec8ef000e2434295860b0bb6178413a82790162166406482e70b46118c23481f4819314ac30585e10bb619ec120825906120b441c48dcd104a0fcc06480590b6d032609c909d233e4d12058c8ef0a56237413c82750b12) (ReplayFast.packedGroup 6 0x71e0e38bef243630220e3c1c724362f741778ac4838f2f9c1778ace824b30044ff8ac8819b033433b80b1008250c48c7812d00522b0c2fe80cd0cd20ac433b86af0d5601d40588603000e077418193ab0d96435402081250a9a04d612b8dcc824b24443d4836106da32e41d292470fce1eb409a88411ad609cc092875c826b30044ff89ee819b04b40148ac300ea02c430180070bfa0c0c365918f12221a2421380cd231e04b4014891127561b1424787a922c61f9c87684bd0162010413d825f1a2e437c60089ff14da441c51140cd891e4eac059825d00ee35c44524029866604b40588041231e00a4237908702c618b46bf80cd097a12d40fe899d06d62d2c442827a819b04b4014918f08de18b46bf908701621a8c09a91e70976358c06681f121260104058812d038e0f9c2ca41c787ca234a09ac0b10d1604b4014918f08de421c61c813513f601048da92e9090a0dac30390e103fa1274477402980ea001c36586230caa180c0e386770622093c311850520d600a20e3c0750d96188c32a85fd0c0602c4199812d000e1a241ea8475038e15148f381c928864b440128b4b04f5072616f827b019a031c46741c78c460ccc282802903ee07bc0ff817b04b904d6566884305ea3012096c135096a04b403a80b100820aec7ff81c71e6e06ac7988f451db603fc21887f8838f01d405881c7026a12d409682bb1ffe0b0433b867d0c02010479b8b4d1106463c11c872b0da607346ee81c900ee11bc1bf8445133629bc38688612022400c36285371b1a0d8a0e4c00704ba109c2378303039209ec573826f04da22fc6dd8640839b34540e38135096a04b415d8fff058219dc33e804100ea02c44418007231e11bc0e6825d04820c240e4827b1a2e437a0e6d18f08de3bb468a80b10082001c03b899b010a022c537870d0a1e26d443086c5140e3bb42478849140a078c0e7872101aa081a0e3c135096a04b415d8fff0162010403a8f370356248c0e341c984ba033406381c9039e22fc29f41c7838e455476a41c79dda3b9497c8fb8826b04b415d81db019a001c06380b123c212e403a88830082463c13988571b9a243c237412d80ea02c4003812d026a21640e380c713c2072c0e2806704b9071e05881350d160ae490c91e100ea220c020918f20ca41ac13d82e919d20f94371846e826b04d41008507278a07340e381d1025a01d405888830082001c8c7846f068e0e241b882be868f001c4c180670d6a243a15fc9830069080602080b103a20afc86f8200857f074468b827a840301d402080b1110612f48c7846f040227d2102c73d0b8d080642e8b4d09c907ce365899712e50106058804103e614bc5b941f3840201042978007231e275c0ed89611a2624d40f987950cfa19dc13d801b003a01449d2820506ee0afc13692190fb20c0c213819908de18144c642bf83e6076c33e827b040a19dc49a8961231e0afc9a9843d222e11ba15fd3a508c2367c30582b7057508162f085f324324d4a100c04122ba015c06884bd20ca058490c83e3032f33a413d41618bc20ae4073929080831a2ca02804122ca13e402b81c7039a058413d8075000e065c10280a720de4864085886d00ce07ee037825c832f1a2c02081c7032a08044448041032a041c345940502c209ec03a916509f613dc02b81c7039a22a48c7813b04ee0af40fd89e305be065a0fdc26b1b1e1c9c12e41958d16348c8338870808305840fd827b126a1a2c68b83770706010488b86310d16123c45490cd00ea463c23784591ffe486415f8631236a2b0c7c78fcf1f863c7418a8fd31fa2173c0ca41fb92ea05840f990cd068e0ddc0fd43479ffe0afc42186cb08c2178a0fdc075068e05840d5838303f50d1e44c8343912e147c82641fb99aa36741a183471ca2393473b8d411ce90586345848f280a22a48668975069e01d48c781ab03a22dcc836851109f2433c0b0837707060fec0fd846f083e18c46ce8343068e39441ec8e76868f00f411d8731101a46c46d0902c86873d3472c8afd1db507ee059800703561114230872108b23ffc21282bf01f2210c1a381fb1e923cfc7a58e5911aa3cf478a8551068615ac938822f259d07ee0fd8e731cda394472d8e771cea154402388f283f700f40fd90b0868f298c6118c371876306c5698213078d07ee3ac86d30d7e07ec8278eff20523e8c1a39091216e194a0fdc03d0aa249c4816902b204623cc7cd41958aa21ca20b0c3830d1607440038a0e80eb058403a852916e501d605880750d1605840e781d1018e033400383c5032a02c403a868b02c2074428688a9219a001c8c7884319ea11bc43c87211ffe0ba456187a6832b02c403a868b02c207441604161816201d428690cd0d1650148c7827b1a2e05849b8825905824aa4a2383f921be065c42e4161816201d4345827b1a2e05841c090de82c302c403a8975032a344c345827b1a2e0024a02918f091e05820cac0b100ea1a2c13d8d1712ea50148c7819506fa0fea0cac68b2552123c86f81618a9e07ea03ac0b102c2065483581db23c201d42b2825905d61b8490c848598722d220b0c0b1032a09ec03a85650a4e12f425a860b1872178490c8e43253a12f42b2852700ea182c2f092190cfa0654003855f062202c48c78160855b147437c4161a11215942938c390abe09ec12d906f1202)) (q (ReplayFast.packedGroup 6 0xd643c588010f1e20342fb84ed1d811ea64c3802b28451e9e3d381b503623b423d3ceb303663ff23cfc14913511e1e75b81b11fbd05461078d9a821f043c0a84769879225323aec1e50fd21c644b547278b063b6c01d8e588e2f16b4144457586060c442ba86888a1f24a43ca801b003a264a054c0a90e7a0ea209dc10b210a04ec6a588c30e7a039a1dbc50f20660ecc80883b71e920ebc02a8e2507060ddc3938eff03a21c5a393ce732052018428f8db31f9d0ede81983b7208d1c8625a8ffe853303f42e782988e3705b4551471786c61b8e99b80d28d9f507c72287c08a1f143c76443c5800e0f12176c2ed1bd10dbe24c8aaa81cf04c40734027804e0dba341c6cd0d051aee3c384d30f511ae603788908227044c45e414f843a053a182c00713d90b4e18282d2804308cc01046b58782281a265c3c114090cc619884ca8d67116c43e436f80320dba357c5231b0d1a9e5ff92e68d3f12dc53b46838cce1a0a346c0dd03220e344e287170f5a1f541f786991029198606d80bd031e1c6a329c05720f5178e2b1884e8bbb082c106820f1441176e3cf8dc48b8f45dc8b142b3a0c60c0c12782b28b7f1b3c3598ea703623baa2c1c03d008e3942100c433040114fe10d91af0c8914ae2958f490a2e3cc2295c5190a4a4042287c3bb20650f6e1ed82e5861242b402981d106c651da0afc15f05c9139645d919e825b1a8435486b102590c26184824109ca0e041c1825c89cb37746bb8d150a4a0c2428784e502ce37dc67f44e5875e51dc272450f811a51dc6ee8d771a2a0ebc272c0cd233509c6684827089b31b1c19144978d1a385a249c24f14250fee2388ffe87f33bdc219902c87b33d1c776900e878b068c88643719fa2276475242678d5623b210bc5cd1289056e1fc8217063e056c577846907f2085c18f8267222231e435f89e9016229f45b68d73093e1f9c87683c4862702c422e421782b62ba40588c6918f21b1c53983f908d22db44f48fe5093e1f9c5d090ed06e1056e05883fb22220c4c1fc820b07b2085c2f6860913d2047c1018d211886056c18f82f5258a31cc272862d0a0219946bf84d904fa2db20adc3d9042e0fe41fd91110bda27a41898203188634843008609000e31e40ad824f049a0c441818bad0b5a124c26c8b6d093e125a26cc62d0d9a098c1ea890d0b6626aa24bcfe50fce43b41b88a7c892731a41fc89e922220c4c0b38c89090a125a0adcc7918d20f6410b83f907f644442f689e90626080c6218d210836056c96a8493091e1362249c6a323c2124a26cd11119120fe44f4811f02ce4c6c20384979916098c23744938836322417581f7175a16b42428c8b0cce271c09f44858656126420643138d7e31e210bc16707f20f6416082bd02160a342428c6914fa063c63c8217175a4c444b78312842f195c4b18216890b0fe418f80b10d16123c1fd911118d20bd41fc8a7318f211243c187ef0ef2458463b849312c631d44f486571556116c63943fb87f2099c18f848507f62e82242c3d908bb181422e440d8cc21314206447b8d8e0ca4178861524aa11221fccb5518f20f6423d911107f22d9c23489e9155222dc22d8b6288f7181422e8605057a001c2c4859f0b3225cc2a7861b0aba0a84433848f272e35ec2358b6688bb143444143fb842a0f6430280070b12167c2cc8c7912e616b42a785bf05de310c9b2861a87f344441fc8aa9146a2d4447088e527c61f9c3f6881308c62d8c30983fb0b5a2c821fdc4c30d860ca49cc87690a26154423d43f985ea0f961558a3486371b2c18d43d998022cdc18f8bf0842f085c5b6831b0d961a2c247911109b21fcc3c287e721da0f648a68aa9063e2ba21eccc790d16123c53e83c586e22eb2133cc01000e18141338b6d07b221ec4b48c790b12123c2cf85990a1209dc2a7913b14f9099e600860504ce14346348c0127b6123c30289e90926322c45a845d0789099e6008605000e167c2cc85091316099c22e8c8884cf31a460086050926322c36580070aba143415e8ce70c3e123c4f482a104cd0f6633186651802181400383c78c361a7a1e2cc8904cf099c62143719a0e441c059896e86db0bec6744363830605f44f54347887620a2199c0431a1e13bc8c342bf8a464412100c03b1a65078e6f892d91c6649c49658dbe83bb013c0c2935e81231f440f580910899073e28c885319ed073628c806113b50726311898a82f7202471c4135a5621e72092c7490eee0c92066c0410052049409a80cd279d04b61ea843d18720772066c125019a00a409680b1008205ea0e3d3ff1c6505ee1d7889310be12d433b90cf21e230e42d98dc9087904d605880291fa1049601480411f6e00a44f94095812a336c8ef91ca819b463c05880751152262c23780cd0d4e1a2c014812d008204941c4813508b2210c67a92650f4d04d600381f703de07fc390817a824b0dfc2288fcb1f6e39747e985cd007e10bc67a90c4819b02c403a81250082001c2988a4b049e0332092c075008202c42988135019b25d4003852b06fe0972014c12d016201d40148ac30d9622c4014812d15861b2c05880cd0cca1a2425e8125025a00a456185fd0c06033428086651bca486436580b10d12123c86a918f0082001c48887a92756136c3f690750fce1f5445281c70716437c05982731a0e48d42c384751705) (ReplayFast.packedGroup 6 0xdec6ef843b1aae014c0e8938503ba0d8c680866b075e35e4704941503020afa1bdc1c71a5e0e541af85290f650d6e21784331bbe355c02a83d703a20d461b186e2840b0e540e38d2f1c6a0d446ef82051c3250643dc908f0f821cd41af85291af2389c9528dfb06f633dc6804205872a071c69783511bbe0f5c02a84c9098a131c261850f0f2a13fc1ad8cc11992331420c820486b70d446ef8395038e34bc83683d708b6107a1a8c3951c6a02c4717851b038e34bc2628d7900960d4470c84a506b61e2485084af1c120f443d244a586a2386425283b31c12378c28383af1ad90d4602584c52832442497283af0d9e38241a88d56894b06ac0e88d570fba1c846dc4395816238bc71083950f96377c1de84a509531f843c788551af10e560588e2f1c6a10d46ef8d79072a0e0c68043958702389c01e83771bf64a94a15879c851f15ac4b041c7816238d471783951c4235e41e181c71aae10e40d988630f2d071e1478ddf038e0ddc6fd41c78ece38641478ddf09920e042548e27038e34021cace35016238bc6bc83951092377a1cac7671c32143c1ca8e088ecf1d9c40ccddf0f970e043d9c3831c4e34046bc837719ee362c6fd4767808a1d9a3d2c47d19611d9e1e09108866718ec19944a98786131426181dd035612a230ec7670c3911fe23f88ec877f1e3c0d99420851f1314261828f077e10d49e145f78a4217da3cfcd2f1c420efc6ef4767a1564a923b2c5db1a0119fe022861d8a3a36da2edc4c9098e502a257c3b328290e562648395283a1e920b7c2c502dd107e20f910f095e36422dbc0b104da09ea2dac9111edd09de33f8605103609da038c071049a20922a6cf1907823c8a223c447083d126e1db904c83af075c12344819e8a3454806440d8d561204004439f843237aa123c007010e020443741b99492103455d8213073e091c24d8baf05de2e145cb862317961b1c2a6854f0aba158499e838f0b4a4e842e28bc9103206e43c293d48a9b0e7c2068abb09362ebc5c282ef116a2e5a24dcbaf23662f24233839e881b2f2c2068bc908d60e7a206c39f1492091c9f187ed10262e14365845d0c0a16242cf85991116153c2e0439f873e103455d808d048e28545c2440d979a2f2c5d782f514920aac5e4918f073f2ebc5e58a49073e1034592839f0a9a2f2c5d78a4908921e0c3bf80b104322f342da854f0b6e2eec24d81b912ca116c2f68a871789126e5248baf179a1d7c24d845b178e2f1434185ed150d16de5e681a108b61f2c5e245b597962ebc52484490efe20ac5e686bf27d2116c5e2454d95762f2c1cf8baf149211a4206c2ab17910e7e5d78bcd05ea0bc455d8b85172e02342348dbd1792094c5d1935a84a746345b783cb11d106e68c78ba283430e042d184b70d9a24d434491e1000e1a7c30089230612098c68d86051c0a17b48c781a1073e02cc02a80cb0dae116c1bb8a6907062a5c2a68241072614cc32b8253037229bc4e8885910c2103436385b505ea2acc17885b70ece2b6a2dacaf5240620fc43e8288881b10346298c9515f62ee46418147099216d2206cae10d7e126456b888d05e616ac6208c4b1c3a10320dcc3930b463f340dc861d11ba37146288c9b19421d945db41b99b960e4c32b87b31252258c06486bf037225a42ed41b98372064424c8af1175e1e7c2da8a7e83732d145ac89a303711ece51c87b312d6325a3d9d39d0d8e25a43d98cc292d72ecc64f8765189925a635f8dc5273a4e1c30a87b318b1258e72f8fdb1f8e00f495a48dd99a623745bc439f926a0e7c0d0c4b70d9a168c8f080070d3e1804491830904c6463c13084e304f607c40d092da926b119c49a439f8b460e7a4b0c51f19b9251633291dc8a9b47842a68308926b12dc2d1869f0d9a248c30586a30be524a678d8f1f08e63c82491c59d096e14bc345491b8ad21dc2488ce9707823dca2bac5ed0d150c261848574825b0c24096436386120d8a402c309100904a6184812882230c2408848d986122362412c30910490576184815c921f0c2453a490d861232e2317c3090c5d22e618488b8856b0c2415a49018612273a47ec30913211606184858091e70c244ca48ef86122622471c30911c52226184888890e70c24439485186122142007c309001d10f6184843c8b430c242d0464d86121932352c3090d4917ce18485f2899b0c2426640678612019a1c7c309071d0426184810887ab0c241ea42078612081a476c3091661235615c90848ba3147c2e844f589ea44ca129c54904a5234e94b922f0241233e1469296918708341078a7c917b1804304830290df0c2410f886e914b056c77748999592047c60947738ee61ddc3a18731047208dc273800304d11dd602387748763279c81a83b12091225e8428af325212246719928290fb46b4079487b861223f243cc0070d9622d428689770c3521c604081888ffb0cbc3fe44978a72125a433c081010e068a42cc85918922b741788af090b3280c587485397da0e22427c63b1e0520a661f8d748bbb147c6fb430986120e041c18e1e8727177498583928a1f0f2428746438c2a190a3fcc51723110c266bb83091a5a1fe40588e2c8ff321246ee43278bbe499a184c0b306120c9a213c6770cfa109a3ecc45125a91f4639e83fc8f4f1e9c7788e87036e3c1a3d4c4510f511e2e23e8e428bef))) (q (q (ReplayFast.packedGroup 6 0x86413f812f1475122e9b2861e863309b418c4487890e012c0218eb6890f2fec79844858d3a189472b80391d190e9e29b87f8815b4934056820687370a2c1f2437588c20dd2163c4e9058d0d7e1cd89be8697201413d432d8cea19ea061c04b01850b5e09c8d691dcd0ad60a7817716b50a66450834b065900c66698c9b05ea2c340188469199d00c66698c9b05ea2c348fd8c2b02ae02349b98b7100620a7463f831f26b500c664d8cd305ea2c342b28cd31522326c10c854f006211a48cf8ccf0c1a30ac15e85ed155d00c664d856519a61b0c548854f18be47ec01888310f0a0b5a130c7e511fe0e9c9e48f39040d06ce02392d700fd0696678879681a706cc1f2409f876e415202ac05521120e0c296868b013b0694946805506ee123c844835f20ba41b428884f909fe433c02084bf04e60d4422d846908ce138422380d31b22259404f87d105820ad44218f7704c2121424d809d168230dc6118a6325da1a3204ec6bf0aa216e404e8c1f17ea309c91f8c24813b1c9c6d4823b0e561ccc04e82990bde10cc394902e890b0f9460a8c131822306c60b8bf10b561afc24242999dfe3bec7708ef70a6e213204ecf031cee40b48228061068a03fc2198017206e02747c541a5890e12d40d242619fea3e947c48f0120a20a6481a41a5890e0d7c27f906d00aa4acc06982611b22069404f848b11da50b2245c4e1285a443c2318224890f001c02a871f0e424acc0698d91034a121c245809f0bce443c476846308b60892390cf850e3f010413046f9807a39d2336c66d0c991b767428ef507823c02156d3d11d4a3dec7e88fb701260ab211fc51f047d1b3e3ab81808cf719ec1ea44f788c621da249c00709ee1404249469d808a00fc0258e488c3b052496e45d78cee19f41ea415f849a057a294c83f15664a521f2c61d16aa14a45b383e516d114a65aa852908d22aa2294c5290bae2d8c45b8b608c3b2d5429482f105ea2d1c5548b370c3a11a45b3461d946a2da49ad93e302b61f9c5b790ed04be441c59045db84be0a0a2ebc529146a116c5b38b5508c62aa417a82ab16d114fe37f93e28a532d5429f8b69146a2384472923726b614a40ad453f96ce119c5b545298dfe2c8228dc059083204e2287c0b104f513a68ae8057097a2352078c0f125e1139e26882dd04b91326361839e898f2d7c78c44c5877a3d1a261c0471a6512be1d889f080e301bc03844a99a7a1b42253cfff0e3d1066444887300b107ee22b862e833700f44b040e7a0863d2c7e88f012026230473a40a7819a029c974808d0831029e0cd91e7094e149c06685e1046a087c254810b01ce04bc053886d00ce07ea254c273111d129e20f8d510832129604680cc88f741dc9f1445181b614fa20fc46d019910660038b430199075e891923b03ad001600287fc882f001423d4091800a0242169c00505a5104e00290d2882300148f443d3800a42921dfc00528c50e56002928086f700148f84365800a1fea1adc0050e4907ae00281ea86ab001436e4205800a1c8a0e3c0050d3906060028838820b00143fb40f98c02182423a409580a24222002c00506fa0812002c0051bf60d946bc8e271b960ddc6ef809501f2386421481c681f30ddc6ef8181064e1f646ab80f9086e4ae204ace2706ca0ddc6ef8d790a32372c04a8181020a386419387d91aae03e40b68d1515360ebc0d58d90820b0d6c6ab835519be33ec08243659a0200141bf8dfa86b710c4a098836840b00146fd41c78a2e00fc1ac93fd0f2500160028e19040a377c0e383871c4e4a943cc86d30f461e241b2837b1c4202c471784af06b638221bdc3bd06f50d966e38d7886b706042ef80951cd2378c229867d0b01071e0c080051c32177c1028ddf012a340401f85db0f321b4c3d1878906b602c4717851d12f20d5c70483bd014a388423e81c71cd10d6e04a84c9098a0ebc1ab84e70a3a0e4471783d31c11081604a8055030214bc1ad83851c4e4a9429690891cfe1e6471783af040a3822002c00507060d9468087a1211e176a002c0051bbd0d960c080952536388429784c90a5a39fc71792e31c110016002842908620e541b28104872b355c1aac095030236e471082b924e9001600287890da60d52002c4c5098e0d942098411000a13a41ac43658f72423c1aad2a50eca096c71342c78572178444b416182c2235204acd2f1032025471783c11a2a35e204ac4171ba602547108819069e1e7c69784c5098606dc25484a6812b374c7108d2f036e20642148e19012a355c0c085df24ce37ec1a7879f1af2206469784c9098e14946e386f90f12002c1b240959a5e206402284c509860d5471783c1012a388421b83bf1acd02561aa8e2f012a389c20c8dfb03020e5470c8d2f103214742ef84511cd20b1c70444199a5e2064022861c812b06041ca8e191a5e20641aa8e2f078214742ef80450a4e19dc33e84cd000e374c18181b115ee02546d385851c110d560c086811a5e2064022834f098a130c3cf8e21086e06cc25387e10f1e0d5220bc68103010e566978819030210c4a0787bd0f1e20ec7178681103210c4a0787bb0fbe0d3c69784c509861e7ca088e2086f702c4717435b9a0235e42ed879d0e6a0e0467b8e26820b175c0828416840b1e8ca0a41c788a619f447e4181838e02c471a8e2f1a5e0e54102835b1c32) (ReplayFast.packedGroup 6 0xce634e8adf0cf647ec47588590d3a2b7c04683388d3b1a7404688588d3b228c8fd814d03710ce6451918f0e8e02f410681b901b603cc19c86bf0d8e3272346c6c701b60ce4a4f467ba4822162338d13d21d2450a336c5ab0d8a481a330c56d03bd197e1078b5c8563278c158465588c6108a326c51924d9130e261895e8c93042c3be806f02791906059807701e118ae05886848c4f3d2c68a90128c4b229c4214623918a06e2310c53b237e0a1a0e1c1c303d21c4a2f4c36f0d2e1872104c06f1685046688784230231068e02a8388832b0a74a52936702be014c0d1944b083904c63db8e42825330e48ee406f883e061403a825d041205f4098821f0162143c094806f10a2065461c89528a83141c2a085808bcf4dd456a82b3044e16b469d45c78b2a09ea291c63b1e99130e27d852284a7094c474409d87ae027211fc3bb047d10ae21584c28b83055443843198ce20c622d8c52f0c9104460ff8110804f009401345af91de0c0a0aec7e302b9166e11a864086c7014c1b1411183de04422b8c66d0bd21932291c5070bc2232a070d00f1e8e40fc0708efc89cf04e477e43cba77218ac31383ca84a718ac129439b893e4bd43ae84d683fb07f418dc3e502720e6a121c31b1592288c0668b0709ce056c28182431571139e27380b115fe03341f28263160612640c88a23160e2bbc36391811a0a1dec05990ed04f6097c8838ab88a074d9499e93b90c560f2a273cb05144603345778b07115622bc9ad815b0a7e2ae218dc4e715d2140c18d80b112c9139e23384e68637107c18d44e789ce140c18dc0b10635140e3028ac889cf288c36580b1231e43545828b030436118457f8c2f1601090e2d680db15de08641948b090d8622ac457885d15b2112490b917d073e105c3c1877b012615c401c90ed0a76090c03f86d50dce052c48e81ea89ab0184925439b91323b9a0edc1db07351066291851f20a10726a04805504f2217c6ea412f89aa3dba00fc05300ae05e400c804f025e139c249801f01620f841f382c3075e12c40e4852b07124d1c1fa805700a600dc00e801b08c6261c20c81a905f61c14274c48109d23cc427fcd551f2d13a668a835711ae3c520e4c0b104b2158c8c991311aa222a200fc4e7092605e402b8053003e188ca34914504b207242f0859b0d960f8400f84e889cf013c02b8dcd08da153c0bc805700a64dd415982270b5a02c41f3848f1a76490456a414d81b63efc9f1854f0fce43b40a6825c867316b437d870121da205c38b85c50482142a0bcc179025f04bc014432d981a25fc569417982f2015c029832d02b6316a196c0b104f633a486f42278db630320bcc00904b2153c196805700a605e419c82270a1e09d447b433982720e4c6778a6f0a5221846f080db01e61bec38090ed102e441c2e0824984be16c2113c1790012096419680530266089c8c984930d421aa4358862710f616ba113c54f26ea0acc113825f0a1d089e1138249041a2cd2159cb7f26ee210a124c0db044e2cd405e8c0d10fa441a113c33521461b6a0bcc00904b20cb4029801f02f204e42db8563142624520bcc01f0036006447a8cef10b9002600484690032007c00d8227065a07f447c84e702f2056c027825d049e015c0298037003e006c24591dd1cc6159c4b08e5505363c9a0bcc227065a07f4027825d09ce093c9b293b907964cf2004c22709ce0cb408d801f0036006400481fd13fa23e40bc92f308dd05e61f2815b26b613fa004c22709ce013c12e8241065a015c029801f003a0064099812f1832053c5c080090492123c058827b02f2097c136943b05660b84298867d217a169414287550fde135a124c009044e0cb40bc84630e9d05e6097813302b605e2004c32d044e04cc5c08c1909ce04bc03484bf029e013c12e824f0482015c02980190162143c12f8e4323c2179c3518669268e00241ea80d50d7a171c1414227844e04bc12485030671179e0998053003647742838c391a9622a48cf450389ce089c1248133009e097402b8053003e007400c80b104f6437c42088850b0a2534674946d05c20acc298867d217a0fdc20c433980ae014c00d893c8493015c02980b104f6098c72190de844f013c12e84e7049e015c029801f005204e42458b4d04f600a409c93652252437a107cb7905ea2ab20bcc11b0a06089c0bc8b3f094630a20bcc11b0492083c15487830e3a2cfc0bc913d017a29e2154c33922fe26e2124cc6d16b62ed43308a84844f140c154849d044e44dc59a4227849212742f3818f227236bc11345e794e22e7c8308c6e8553140c15492c90bce188412488c918d5188689b8b568bcf12849ad8b568a070f9460c84ff0a06127c6094503a26e306227fcc871922484463444e7865a139c2f38057009e006412e825500a6140c27f45e7803e006c00c88f511f21446537852910ba21844e883df0e19140e28191a909ea50ec4a6921904ea12fc41e891489ff013c12e801900a6006c27f44e7809e097400c80530036139c27fc2710a1d139e366866905b90cb627385650032013c12e82550c4214049a2805300361b2c4c5832d05ba19a48ee44e789ce09643289469139200a409c82a110f113a62c0865e89cf188c027825d049e1b2c02b838900320dd432a801f09d213f427344e98c461aac4be427f8a7e2e02107c20f043a)) (q (ReplayFast.packedGroup 6 0x83c09f946f0b2a02c41c3837d070219440cc84bf03ee449433593391b2230e44f2803704b20aec07387af058625540b381ff055a399472889d51cdd0ab67b8807e83ff1b9c374907f0e5a04bc66f837883ef02c42e341998b2a06ac25a83a521e230e45088029055904fe0d68381016212bc0d68075070202c4420855f041e001c1be86510a4e0d340ff8303219e177c09f81ed03ee066454c846e83ff0cd41c081ad0162210403a834d041e001c1be86510a4e141c49b81ff03e201d412c8a99112647841758510866b0e040d680b1108201d41a68d91041e194487090f10b2a141c12c91e1171e0aec3d78dd9232611ba107c0b1041e157c00385270d9a0c44344420f8abe02c40d683810a4e083c86f827b225217844a6420f84b206b426f855f016211a422d8007070e0df41c08651231e098c116820f066a150486c885f12ba4d447b8816d03650cd686788bd0d51083e12c80070a4e083c28385e11395083e161845b0162098c54b918f045a19dc0d6827304b2138426f848f08d2001c1c3837d070219442a785e3171e33bc15d820f0afa436442f895d007a08dc395873320fe1bbc0739351025e362447d420f952e364405983d513be161c30682e303520e2c10380d5041e3eb477785771411083e54b85ed066e0cd4018820f195a2be45ae8ca1194a4e6a107c20f063e321417a8aea866b0e4c19a869d147e1afc31f882f0ef20f1c17a8a331506383454043c79452486c50f433581e61bf437d870110561f5440b83c709420b5419a863f17aa205459744a1878e128440a921b169d12865d98465194d125e17082ba88d739940b68ef4889f0fa412c846b04ee113c8158f4b12923dca13bc2772025122e68a8f4b1cb23b6c28e8f7102da15ba235cfb71f823c744a48f6488cb16b422fc6bf0b8906b61c3837d035a117c232851d08d61c9c1ab87930de2345472c8f3d1b123b6a235c46508be06b4328838706fa149c6a8837b8a3a345412c837a88cb117c0d6838706fa0e0432885272006399479880610a3e36cc77a8d5104b209da22fc0b10702189a227c51d1a2a0dee72c8f3d1e163c54413853d058a4fec3c442779cca3cc47b78f97007a0b143cd812e835b0e044fa41098272060c08441518942484a018cc9b006213c40a84031952206b466786c900621e0c3f7923280630544018844f16e22a4400393d5063e31fc615845d0c0a09dc2cc88750c3506b60a8846b00610546615837b19a61b0c0a8877f1056117c66392250bda184c323854f0ec606b42278b710ae61b6c8ff437b835a46cc24541ad86f6334c227800708961b2c30281ad0c550dee19481510efe1e0c3b1837a88bf118466981510efe1d8c3c1845f06520dee5868a91089e2dc4106844b0b1a0dec62f81470b8207aa22fc46508bd122e2358cce88bf334c0a887830fde1b0c22f923315210546227815116e1113e8c78ccf1936113c8d94031806230aa225c13925da3b9a1bdcc9b03720cbc548821901b6112c586849719a60bd46cd8783019a2dc430c837b03d5112e2498c9b152208640038253091631fc22e8cd300621b0c6cd87830e3a112c0dc8b710ab2186418f82591f663c5c8c98a0d23c2123c92746198316063c9608c7e86f7334c17a821503d207940a48cc708364bcc3168241037231fc18f93610ef643b41bd86990511170633d8a908b1b063c0c88c7f199619cca1d88cf18bd117e22f8cce8ae715cc62f427784ee220a018c44f16e2334c01891fb05ea1b0c5868573952206e42acc0db231a124c10c800704a6187c63f831f031e4f543c1877b0e3a43b42ac824105060a2412f869904f60dec05991e1091e2c522acc08d04b91436037911689e3226c58682f519a630ac24bc60526ca21e2227c0070052112e0468208878f1a3c34c85c486b73d2482790410856411a18dcb3f1672124459e43138db201bc329422f845208bc78a41279dde3ab47f48ff1024e3fba116c3631a7d06b63328663078d021e037821f0b821d2c043857282e31b2c28688b0820704e44358ee681771b1c18982ef02061e049ea814904320ca406d835b05fe02ea081c0db0d8e41d43a988130dca1c5c92d82d50b1a125a05dc3130636040c3e486fd0175040e18986c70e221f3405d90750e021e0440b817127a902ee194821901b6052418d8355013243b438b87ad045a0bbc70a86e5017601e40d6920b0e7e1cec83e82691cfa13c48ba80170d4e040c22541ad8c3214f422741718652086406d814906260c6c1aa809921da1c5c17786c724b60b5453d87490e8a1ddc39c83251c2e06b40b8431b8d8e1bec3bd880f1c2a4f5492d80bd024b049493b431381b61b1c2d6821908924ec490b839f22fa00bc3bf877b0b1a1d8c87687170a72125c2ac91ff0ffe0b4c41041738372321c1898a8b043232d49ce8781102616b436385c502e6090c5458313196a16b46438219273a1dec876853b04820234285431382e6090c643831306361e0c3f7846919662a2c9f18cb486372a2c10c917f19690c4e0b98243011a274c104815b18260c4c12988ea82e7321c058817305ea304c22e8cb682e705cc8d98cb282e708540b38467196e0bd46cd845b0efe32bc3888149150e05cc2f6811b0582033418d46db851a0af229ac6370a6a34e2354cac310bd1a765498a2505ea29fa33dc0db0371) (q (ReplayFast.packedGroup 6 0x3cc475b915f0e5e20242c8918709de15a41f382fb011e01ac3c38ef5012e06ac048901511aa0ae409c801f1f6d025e0099013002a40442dc82fb1e62000c7c082731d6e457c39887770e561d642438fdf0a563e5ca1d8d55052a0c8c806841724ba1abc80a408f8026404c79880031f0209cc75b915f0e661bdc24380152022030405f800b011e000c7c082730f0e3bd40d58487002a14ac798804f012240546a688d509fe4032048c01320263cc40018f8104e63adc00a901106663eda047c01320263cc40018f8104e63adc8af87330dde5004732403580063e041398035200a33a417d806b0f0e3bd44a68fb70216000c7c0858504e63adc0099013002a40441198f3102f20ccc0548161202901ae00990131e62000c7c082731d6e457c3988777064a3f7a01ac01320263cc40018f8104e6121c147401584b63cc4732803d0026404c03a9015000608a46ed82591ede017c7db937b24960afc109816b0e560df4369907f200604bc29e926f25ce070416691d101ca1d5404886288027000c13a8f808007000c058901280073cc42b68015006a004c7328fdf00d6025c80a8075202251543b9872b0e8609a4001808f12c20c941d781ab2715025e2b6851f012e1d0c1348003011e08ec398872f0eee20241929103035606fa04bc72b0da101ae00a8f310a3e3adc2438dd080273f7c7988015007a147c7db823b0e561d0c73e900500d615b413285ad04d2025c047801300161cc43bb875920fe1b4c01a80c71d6e014c6ed84d902de3e5c08581df03a613b41258f6f24fe0a2446d90ed1122400a0e9cf31007a147c11d872b20fe014c11487f5046a404403a81d2846b261429b8f6f11b6400a0efc2c30dc2074a0b7c269012e0044005826519ca0a4c0b782c90baa1b3c14441d39e6200f428f823b0e5e20243988777202a440c19283af03560d320dfc3af2335031e798803d002a147c6e8406b9e6200f43304035802a15b4798851f1dea011c01a8e651f6e08ec395874304d2002c6d940359e623bd402380150ada147c7db823b0e561d0c93b82691cfa3adc0058011011e401401a807520223f7c77a806b035606d41af940880d73cc477a804704761cc43bb872b20fe2a6c190839105de26147b74035800e01347988ef5008e08ec395875920fe40540df911b201a3e5c08b803500da01ac09782c3058242ea00acf310a3e0bec17e8015018e06fc80682c1216906fe79890151dea1e5c398880d06f23eda063c015202a3cc47db82fd05f615b428f82291bb6042c063928f056e34342e48fdf06021b440e9872b0e5e20241bd858e818f0bf41248eb700a6005417d856d03be352c0df80c72109077e80a8f310da21cbc4048731101a014c11a858922060ebc0ef81d1201e12bca1380a5201a22fc11641df80a64054798836303be4d7c80794272019077e0e8805306c64eba00acfb71e620bf417d92e91dea01d480885e104923adc14087310e5e1db44048fdf002a06ac18f892d075e077c17b82c31b69077e77a8f3105021cb4400872b20fe0d2200ac2fd05f64ba403a90111e62147c1ce807520223cc417e82fb25d23bd42b6804703be16e42dd851f1fbe0c0414087310eda1cac2f6828d1bb6403494785fb05860e4454d82f9002a18dc2a883650bb235121cecef51e620a0439688010e5641fc4e0834988d6095c7b7837f06920bcc09742fd9f2e0bf47ef437b915a0dea124c0b304910e4612b846a86f718d431c863b07a50de6419821708d6096c0ea435f87a2403a19bd175240a458210ac215028e4e3c469432d93f60cb411082af07be4de219ac47107210b76827904108663bfa156c35b1dfd0a661518669275a067213bc3f92049014616e803500a20972116d1ed08460af2107c1d1057507fe2a68e8883f316b434a41f79d7a40ac1dd902283d707ac3aa8716836702bc13d41998cce165a09fc4fd071d0446568811f167d01d6293813f000e0df403a81110bc20e1c1c080b1075e113a088c35f0bc501d632881f7171e04fc0cc80d103ee01d406780cb02220e0432881bf158604e4477867d036624620ccc1990a1d01d632881f71086153c32881f700ea149c1c08007027e0ebc4fa846308d217b42618be515aa053c55741f784b20e1c1c0837d016204fc1d781f713ea189c15c848b1ede3994798846b0bb907de1c3838106fa02c409f83af04b227d4313837b04ed06660cc855f0702001c09f85270cfa16bc139857a83330e04058813f0a4e06641ee85e1128506ce14c8ee6835b16ac22f4111800e04fc2ef8111070244841ce85e282230e0432885df171e02c4003813f022206b48f083e70196033c25c827310ae0aea0d6c5270bbe02c409f83d10abe0456894827a8223149c03a85df02220df40588007027e26fc1f083dd096212dc54b8463274a089401281150b4106662af8998827f1944293838106fa001c107813f016206640d68075097e19dc33e847d0806133418188bd0bc2253412c89cb091e153c13d866b0bce0cda0d6c37d033204fc10780070a4e26fc1fe85df03f201d443f4199827e02c40d6838706fa0e040cc90d921be06cc05381d112ba09649a8885f1ee205b438482768367066405881ad0702437c1c390d906fa08b49a8885f02da09644ae8f710365066609f80b1041e0e1c1c0865103ee11f40cc84be83ef) (ReplayFast.packedGroup 6 0x2c413242618af20982166c67512890ad6108839a83f707ec1ea41358a3204d2156c0b11109099e2ad826683d70cbc16682cf03d505de23d949c829f05dc0a7838f056908f687993e284571d2c01442179b0a3d1a0f3d01d03ce484a063c6bb10d6031c6b4862309ae1b243f6935b2366114483a81b10e361b92102c35d0bc9064e98a8881058d02fe8eb87eb10561d8c36082f3028e4a5c32181932379026e12d8204805b00b41568205073a0e42016c9a7074a026c7a38f4d1e8a3d2428a8217068a173407f881d1046207c05f870b0f2220042388473108e3cfc0068d0b1e96095c785822b0a7215543fa858b0ace1ab401690ce81370e941ad8519074a269c04d804716ea08f21d2c9a71dce3c0c77f8efb0e1e3b6a102c2051e910e761568519013618ec7e5842b1f99026e822904b013606d47fb4391909e3b9a102c5231e3904fe19780db040904b686790f10a0213e461c812d027d0e3e10c8a3a86f73e948218f4b1f1247d47fa42c5800642341ec4007800e0b12147c007051d0de6003899e827f001c09f4071800e01c20cec00703390dd600388bc86db001c2b8435f800e285a0cac00703290826003820881f3001c07c4359800e23e21a6c0070bc50c2600383088693001c272412d800e04b21a3c00711e90cce00388be8647001c6f34321800e1cf2189c007137d0c460038936860f001c45d40f7800e03da181c0070a110bf600384b885df001c23a4067800e019a16dc007071d0b2e00383108593001c1834153800e054a163c00706050b1627e8974857f014c048410985ae353c08442b7913a0f0c485429991520baa14bc78d1012336a14ac2c500ca2612149c5eb1a910a3e10480cc85030f741d683e684cb4864053868a849301d412e42338bae0f8a118c4570a8d07ce0a38617020a175416d41d78dba10eca2940c3a55e440a03ec06f03ad01ae2c48574809f12f430340499d1e10bc21d8efa805b0f34001401f8a32007a006cea5009e08d47488525069e121c006823b0e5a2004398876d005a3b24443926905f23af416180491b85013e027825b1c99013e748800d1d9a00b426a823280933a44764888703e500360068e911a2a08d2006c00d1d2200b411a834f075e096c76480b11d964374420827b0f16345c4a68ec500923a1426580ff0c99012602788d4801b3a44016823500ea39342928df71d2e3b240e68ebd1d4a4aec16182311a2a0ebc0068e85064e3b140588ecb21ba12a40358e9c801b393411a8e910a4a3aec0068d150e6610ec21b87911d9a3b1c3408048805b01f40618075046a3a44292834f090e00b4752823b0e621ddc395875905ea0bcc12b8e4d02da3a141c483271d8a0a5c74e92e9181e3ab203ec0c300ea08d47488525069e121c0168ea504761cac83f82f31d2e097446f807c818700b47528887046a3a44292834f090e08ec395907f05e6030c46f823386fa3af2016c02d04b63b240168e9103e708d46d6807d86fe3af2016c1671c9a3a940b68e85005a3b2474882351dda36b475e807d1d8e10d421482331d9901f67648235069e39347488ead007e4c3474b8dad1d7a01cc69c853309d63bb468a83af000e149403e8ec50fae1a0486f81f310860ae474e865d1aaa0db474c41f38c96193c1ba858107ea0fcc2ff843d1016103203ec3af000e0c9c69292670f520af428384fb21ba07cc421402d9d223a9411a852500ea3b3415f8731101a00b403e8e9d04923b3411a834f1d8a1f5c1e7424988c2108a03ec0751d9a08d4695837d1d7a01f4061c2591d2d00b603a8ecd1d220afc398880d0e5e2024421802d1d2208d476580c30bea336c76284351d7e511c23e8ec6846b092411a8eb706ee3a948ae83811d923af429b83831c9a02c40d0808f05020994236845d02710a06765844524de1e7439a86d11d2109962378167039a3a4211aceb71d0a092403a83831d9239347488519046a3af40308db31d4909267488eb704923b241bb8ebd0a6e3b2444380c884930e0475b423586ee3ada119c3271d89083e05e897083bf0ae400441d58582029c15d41d380de0b040438477014e083a0c0c0db0302104c3ab82cb0a750516003886705323b7a0a1c0bd044101460038050802f050c0a2801683831a8422988b8837f3c04821842b209105be7488f4b07863d1a0b0c34f130234547a48f1d1e7a18ec1d3413d80063d2c4ae8f0f20e104ee00193d113e50126765834f21be21041d78049023604bc1ac83470996514c3d48075071104be1a790f90a3a145c03a904c822330243488bee821304e477380c7822230a2060c59f169902fe10b87bf082902a623f8424813b015c163409781621a2c02080570122023404e83810162015c34580410122023412e88a90a1e025c324813d02120ddc8cf87691aca1ae204bc3810a1e015c0208091011a097400382bd00e305f40c1880500e211e2048d3af0271023e0378028806b09cc7c1401f8a263d2a00ac22d0625004e8e483d48013478417440039f6e00d400f83af00063e04139801321be21043c5900d19d20bec4a690131e623adc8af87310eee20347ef8015064a06ac047800911a9023e00a852b202a07548d8406b8bc20ae40bc813a806b007c0018f8104e6004c86f8ce905f63cc47ef80150a563bd43c38774803f000c7c08273002600d41f08ce92026))))) (q (q (q (ReplayFast.packedGroup 6 0x2eb4646805f048629f44db89b3191e16b406d832f0436491c11e89c31f7e05dc3f387f300f201ec87691070a7615b40498017123a03743794017877e0d5470b80170e7d037606d818f031a188202fcc8d191e2eb42d68a7d01b6059c10d9247047a270c7df81770fce144c87691070a76017c01c807f02f61baa04cc0f5166a04446058c0d0132295410687ab01de0ebc04c8a55181a03d459a8c050222302c24f83370716083436291630fde16ac06e83f10162251c4a5856b020202cc1f18ce10962039429b85131812210c8548b7f0c1e196400240ef81ea2cd460281111816127c60680990b56295410680dd0d8a0fc41b08337180202f4077800d00ee068c2a7928d0b7a0ecc001411188ce210c6068c05013202c452a814108d2068425b811100060f74563845b08520e2c9658c06828302641f480b104c606ba088c0f5096e49046b484e682031b1490940f5980a29546068099231e302c336838b1f0a03d46038461231e02641f481af097a210c6058c090922026452a8c0d02822b1c36291c10fce1eb467e83610faa1fac41580f5180e04042f6802904ca190c08892fb17bd040604c83e9280a06ba07ad18f01ea302452a8c0d0132302c336838b1f0903d60a08ac7088a29546068947129611c407a8c0b16ee1b148e086ff16fd03d607a884301320fa4238830f035d03d62038141158e0da48c78c0a813303940808c0d10861afc4a38a5503122b1c10982f303b2302c22d8c070c262dfc19780db0b5a091492d84650aa615440f980f500f202640ba87510ea61f340e39231251215a42e986f48133036c19781490c26084c3538e1725121cec3e787d30f9a41f43a9813f06ca0a1c04c8569061609a20f9c6fd03e61bea122c811101e07ce3e690ed03e50766421810103122b1c1798ac323ae1fac3f387cd21da076460381f3a5121a9c0bacc0d02ea29520eccc0d14aa106c12081748313210c60686bf14aa2dfc2d6846918164f8c7df87e70aa61544876818882eb4fbc5bf41019806210c1338297158e302c8eb87ed20ea1f9c87687eb10561d8c52a82130fe6303435f8c05048a301c1b58b7f03b20cbc06d85ad293e14ec143824104be040462e8bde82030efc0ba81f305a60404880429784ce463c16b426794aa050459a820d1086303414b8267059b34dc923869b118d0a5e14b8757181a1afc2a9855108d231f40c4cc0502822cd4605849f181a29541069383147a491c3f587c702ce251c4a58b7f0312036c38b8287096602e405a805f0daa01fc2b7811d0dce5184426843e852f29540a08b35041a30343f9924704cf11a46054141a31e05020d7ca55181230346008c03154a1eb43f38ceb18161ed4381918f041e2cd20c4cc0b14aa2dfc0d78d068283302c23688430d820b4426e87eb0f9a118c6038613180a01bc10f808d03120ffc0a08bdf089a00cc2028dff1811082e3098c1d03d205da0d7c49f180905c642180e5800e02c40b8400780ea119c00340c789461d7a05dc01b0599001e05880c7000e180c365868901ca001c05886cb0d12199c334841f0c0a031c05d863119aa239c36f849f063503962a58248818f180c32580c705b610f412b8266818f001c05886a2800f107c302800708da04e4777848f08ce031a003c46d0bfa180c19882ef0b4a123c302841f0c62001c5518a1b15a62ac4565820d01b6039456886c51a7612cc683938307e2144c40140e5943612dc2568243159e083c89a8e3c800f181420f80e516822c640038467167d001e302841f146223444668677017614fc0038b3481cb181420f81390bfa180c19882ef0b4a1ac4340848f017617b408f820b035e298c52c8a41065e039414b8a6109ae1b143f587e728c20fc43e687c70f5a1f541a7836108820fbc202838b26a2295c2588a5f266a17a40a0845914b90a5e52c84b7095a295c9e4836314bd06be233820b091e181414b8c3b171a135c19780db0fda41d4606864501ea0c5436481af02d61d0214bc6030bfa0cc417786050176107c2d285ed0c62082c08f848f052e1b148b891530386079ca3080bd053613ac67142978416047c2478c2117162f0460586df065e0e3437d877b0f86203c70a80f5273a110c9cc81af0cfe05ac14b8d98871b43b43d687c90faa441c67e825f06c247dc18b84f5186a367c2f48c3086c70e3477c43318cee10f2181c6ff22c502ee05d85fd0c06181420f86cb1672296c6028363063e2fd418182ef0162307c0188689091e0e44702826302e6309c553820e860713441ea833104da0c0a1c8cc2912b2255c52d81b90ec200c21b1c605180a296c05d86cb08ce02c46148e0f091e1a2205dc6050176119c61440bb8c0a301420f8b390cd22fd418f8667184e296c24a8e0e800f181420f821d01621b2c9ad868908c2001c05d8bf716660f9461784b1167902ee14887e721da4d6c302841f0c6211840038363071e2fdc58c93590176441a003c60526b6107c2308bf705221f9c3ea913f000e195c333836f17f1001e20f860526b611845fb838f227e0a443f690750bda02c43658689072206c491a8bf3000e10f21c8d13f093e0e3c14887eb0f8e4d6c364844103ce101c05e8bf90962056a1c7ca31227e294a1b1caa3227e2b1208cd1130231083e106820e83831ac40e0435b80de0d8a1a2c06f111d0b3e05890d484cb) (ReplayFast.packedGroup 6 0x2612183e502e6056c08f8eef05724574004885d15c9011e53281f1096e068402286cd0d3e1804304868923c20c24a1b8280808b02c4131403b8b5a036c19781eb030100d61a781ff098e0ef43358f20805b34540014015806a00b41d7803b1a2a005201dc383000500b6016803581620e0c001800d008a0dfc1c3812f04ae04ec01a9451076a0f0401d898f0b6a370481589ad00ca02246ac8135108a27e43f840359a2a058479e80351e1500eea28898f261a16d2016c3830006005402580b1009a0dfc1c3808d1a2a3bb425294091b221b8c24d9351086226ec0e0938b014600540e4804d0dc60c5c12b85fb1b820b9c15d8d811a71007e00880151cb2000c01f83db0cd609cc09e401586fe3cf400a8075002214ac001802d04ae3c74785803504f2007c7a5403580ea3d2429b87f906ae1e24369907f216e0a5446f84451e2a0b0c17986e11db63abc7a2811725a900b601f8e59010a023412b8f0b1e7a00fc72c934f006e51dc78e80f710da3d143ad8f14803f257400384c4802b005400f8edb1e9a10ec12d8f4901364d3c2fb401f809a061400f8f45021a077493181cb038a019c11684550d49007e13c8f4d0b9a005400f802d06fe3d2c262803504b63d2201acf3d003e005419f853706a61e246a28f10805b0dfc79e81850a420cfc026938507b607d433581d104b63d147a583af1e7e4e547a485cd06a615ac11794a8803f00547a68435134a505c7a34015805a000a008c52d07060154008801f079a0ebc00a8e591cda147c2b588f0802b14b4016838300aa0ddc008801f0e4e01d41e683af07ae00f47a380151e7d007e37c8f4a802300440168377070601d402a83cd075e14b401a4011803e015484d83cd1e7e15ac1bb8f3d070639641eb8f471db60ebc79481b51e3a05b46c4803b0dce004407e80ff21420e5c78a83fb1e89007e0168377070601d402a83cd075e0f5c296803521363d1c79f8e59002b3d2479e801f28363d1c36990a124e2111400a8f4508e64a847884035816600d481a904d1cea40ac7e8801f0a6e018469c8ec30476073431e82130e561cb436988011c66155c1f683eb219100d64b0856b0ada00d2016c055079a0ebc296802d206e41442b583831e9a066c73b402d812e0154016909b07ae01aa016c055079a0ebc1eb852d083200b41c080ad008e40c42b580c2808f011c77c8a0b0e6d011e02381a509de2582056c4191e0240d4824904d08721e5c3958731214220340188e2b0bea17e441686bf0c6613bc2e58fa508223ffc2d58334805b01541eb852d037e01541eb89a7079a0ebc05680af020615ac4b0802d0b05040e77c842b205d02be1c287271a664ad481740ada0623bf42b5804712c100ee01d81230e0e36fa045c0bd185a0e7c06b80d900021b52044c5ab03f1020e421809917ca3712036c07506fe452412e40078d0219f433b802107a2009c03a86010c120f240038389001e0452003c0270c02182401083d10d020454340814900420f440138075079212c4003842700da11bc1b992db04f501b623180890106061c0c2817f015a249449c8196804f01d401083c900da009c1e884b1075e19dc33e8681000e150c2eb85f3121a07ec79b848504f60b0c67482fb04920b84274406d804e01b4010800707a212c433b867d0d02150c2f9827b015e4b6c674836b0c5e022ca38819f124d022e674808b0975009e0138021097a0f4425881490d02001c247827b04be4b6c4bd84a70212210c04687c522ee01dc237899b025205d47aa810282eb210c3609107156221a48db8b7a82533d0c225410984f6097c1c580070bda210c6148c3b186a2cfc5c58a61220e1d443aa882b0ef2383440a8c310d2e266c23186252101009e01083c90711008633e80a7059e01d4013929b28120e2403a86810cfa029c013929b1e6e001c010866b08fa05242a185d7059e0d8422b846f02ce04a408488428253000c65d8eed1d5e3d12084c14f0166282404c827323ee2ff45fb86df04160e3a013c007014e008424181291dbe1784340867d0cee052423e82cf00ea06cc13d8c390752123c013817502f61444084417b800e029c010884b090613dc43983f70bad05d64cd82a7033a11ba013c5e10c1614bc6388853004e07ec1fa851b097504a60038681004206cc094402180ea19f405382cf00425024959929b0cee0e24007854306ea175c1d182308043180430486770cfa1a0413d8595225203e4213800f080203a4010808b0491029e0ba814902f612fc053866b057505ee0038c3919e6433c0a484bf068a03320a4c681095a12dc721814904f505d6721868104f5052625b84ad1c86463c33e8681000e19ac05292b3219e23f42808c39029209eca0482488293125c12a4143845214dc2898cf7039e36ac395411182220adc7ec4141a94a056a088c48f056e22741dc8fc8811f023c115410182864de207ac2b9288619e2077c3831cb903761dd8930813f0edc764809f077240f2049c5b30b0d01e636384f280bf077c3454017802e463c1f2805f1912039403c814901261f4c38a809902ce230c53e8173234221745d6813f0316063c9608c6881270394648805f191201e400b86132462101404991fd191618740b9409382e607b402f8c8900f2039464880170d9a184c30e8c8b095a138a03cc24308d2005a02fc45b002f)) (q (ReplayFast.packedGroup 6 0x210c6cd807d0051001600e800509221274247800b005e026401d80db043a16b4148823d1a6e270c0bb87e70072144c8768af7220d00ee0588a3114ae297c13280d11c0206648ee4005805e002c00e8099043a353c89b8005146203949bc808d0411001626d87e721da1fbc3f985ad22a6350c3628d070966441c29d812505fe0c0409f8005007605ac31b82f90ed6385a005c171009a18c400e802f0422127c26d87ef0fce43b43f68813008e01441d78067013244fc00582af1482240c483805527c22df45bd80b1009216e4032872b28aa3d2a02ac49f00ce17c402a4065805e055c4838903075e18c4058854f0aa616e445684630b92227c5c3811917da10242404049803a026489f802f0422127c26d87ef0fce43b43f68813008e01441d7804d00ce002c5be89071206290419490750faa1eb43628d370b86154c31b81050ad201242c98b89100e069c1cc86d3214201945c1400b8d8a16b416a89c30aa618dc00285690b26201c3a1907f00d609a400580df130a1c5a035c287050a038c12540678aa216a48b84065842219b467e90b9246a0374938804906dd015624f85ef0c7644ec8b885a721510136026809880a3007404c9467003a127c108802f09b61fcc3c2809922f206ac028815b14ae253c4a8827e80a3007424f8631042200bc26d809912fe1fb440987e721da06ac1968051071e29042d682d50a9e023412e824105120a1406a825f221a143c0f688d9224d014600e849f005e1b141ef80bd03c2011448189070003079c06b80d90002047436a404da8ce0072024c5690cb242a2023c01d01320bc4a33402f805e0262022c0bd02a100be072802f15a600743648a63043602c49ad82910fce1fb43f990ed20ea1e1419d822702ae2e3406d8e150dca02cc03b808717fa0114023807504ba09042ed827a808f22a4382919e808b298c5c680db221a097c141824104920a62017c17104fa007600e802f01ca27ea017c0e51086007456a8c3b08c630c43098157011a143459f8c2917160264530802f0a9e18ec06d85ad04321b1c194825d048214ec3a681590ea21d5487687530f8e1c043bd81c71c2a45fc2b48039036206dc8b58442805f30ec5c585ad01321b1c53080b108ca2044407882b21da18fc29d85ed0482009e4549192803b30ec5308015171616b404c8219089200bc3bd854f21da384c29d400f802a3972004c0e5001e490425b8009231e009c2d191db013204e47778ee7044225fc00e4027801e1a7c0078e050d9a002400781a1096e0394920918f1ad221ac9768a6503de0e4c013859d07ba098c34491e10716195c022927b05d6090431186c7072616b429d875521da1de43bd833b27aa08844bf81b5102a2b3a022c5ed05d22b0c22d8082804f039442582cb2479007618f8ac4801f00248c7846902720074072800f01621b340228003008e012435a8c39001a26bc01384e3076207b48fe90ce804f02c400480270095011e022800f0162011c02690df00422102026c075002a463c6c887d90345011e0228009231e11a409c801d001e02c434180471b22116c210404783ae000a022c0e501620114023845b088d011e008800d0012463c2348139002a391c1c08377003a003c05880470a5e36a416e827700a201343378e50809b0d04030804d19ee050c395840f016e42ca028c3411b3a410c73790450bde050a023c011001a00248c7846902720054723838106ee007400780b10f2a011c6d482dd04ee2cec1a1834100c201341dd8cf702861cac399872d21661b4c3778801016e103c0f1404d9e0241441009042808f1e5400d80b101ca0114008800d001211a40078c39075602c4004918f02020dc2022c0090d9a12b434184e3109614bc2d881ed06f1007600e800f0012463c0068c6714b500768c780091b22393c008800f0162011413193a5025a0072022d18f0012003c0088d911c9e02c436686830d0a116c3329221219e0076025895c801f11a42338009231e07f2004c0b108d2002400e8677008e003c0b9918f07ca039424780450d9a090c9f9804d00a201541e591ba80ab005c65f86c702e6090c08f885d18ae051c4144051802e047c30486010bda0bd46cd86c31b8a1e0c3bd82031052183434d871d21da07a40f283d503760bbc059827b04be151414392bf172901361f2811f002e056c3088cbf151a320c03c401d88d2463c00480470d9a1a1432b8965001e05cc1f280e5091e090c00e827b04be005c0ad8611197e1dc463d401d87ca05cc121811f03ea2292007c009008e003c00e800f00a201348c786cd0d0a198c3328965008a09ec837890913c60af411180aa80a31b343428665008e011472190cf04f501360078009008e437c00ec2c108d207d2007c009008e01143008609014e0074007404b80064d449e389ba801f01d486f86770d9a00541c4845b001e01b41638273012500760048677008e011405386090c021b348c7928b2112457404a846904f6006400e804d0d66059402582e30575013630080450012011c844801d231e006c304928b04f61b3404a8677014e012c02681a909c20ddc10383132691013603a9089003a006c00c83cb00a1012e03a83d50afe0bbc487825c8013011c02286cd231e1b5c27181ef03e203948ed868b0d12478430482cb08b650dc54b88f3001212bc844928b0175) (ReplayFast.packedGroup 6 0xe414690bf0052008a01bc00501ca00240008017001600cc526804f165606e410c82a90f06031c5de80b100aa008c258819900de29dc8f082f10c122e640ab82fd05da017c01b80cf0ace1e9c4b08be280df3c5c7d986d10a3e1cbc40480c51236164a02ac009000a039400080170016293410c82a90efe1d8c058804d04a60514a1d8b991cc20a3417882d91e2e17747d9404f800a074c00bc009009a039400b8abc809b00240728167002e01340668b2a809b03940b38017149a00cc0268bbd00022b8c3bf871105ea02f426481e9234206e2026c0e502ce005c526803300022b8c3bd876f0efe20ac3b18711000a0bd405883af037222dc10a8bcf17324bcc0669087001e008c4ee8b2b051a01ec7d98f170ba20c32000c00117b101160589042806700245eb801b800a02c422e801b0016005a011c0e5175600245d380170016001200dc0e50001006600d802304d60f12000c01702ce02145ed893b127e1b145dc81b900322cbc24f8e0f063e00145d58669028a4eb40008bbf0052046c1a381e70166143c2db80330492097443a834c80670554058825904a20dd434584b100f900a633493ad028a0b041028039224e182412482a3032609444924001893e1b1405e81e10002011200cc1b9177202145ed801700de074c0278bbf037a01dc1594017800a005c5dc8019002e021410d800901622edc55b80bf1726033458f81b908de047c15a8163059a3b9c059854f00be019c2874019802e2ee40dc8029002e02143608bb7163e2adc294849f023e140c0e181e7173e05ac076832b2339005e00b8ac100322cbc00291b30a52140c5d591410371005e00b8019805246ca00bc27d15420014042827d157e4d6c155831f1566140c55a400b802e021410d80b100161a2c01d82c10266006400f818504f601c428582cc8033002c16080b100321a2a005cbb703a62cb405882c10d16046c24786711752094c0058b9a802f074c2f681b9002e2cb45db892b0fd620ac0908b9b04a644fc5d44017837217b404293e301061fac3f3849f0f9a015400b8e0f122e244c2318bb1011a39840268b9f04a6021c3708b93287600cc5d9404d893e086c195818f26d244e405a80b9009901569f187f30f0a086c22484c108c62ec200bc0b1002e1a2c16080198032060c0be801f069500660dc82c1025604cc01d80b111521a2c04293e30fda204c1a382fd02a6067400c863b026602140e980b10306007c13d81ad00e2209412e80e900f20ab4591891f1242015200cc2c10256067409980b10d1600ec042801f04f64f842a7807104b9005e04286010c12020c00b8039010e02540448019004a02042cd8248812b00e40e984d3016200ac028849305da0b2c137827b0196277c05280a10caa21fc88e4089811a02140418017010e00e40dc86010bda4f8c3f6907503a6059c360821b04924f8431b865508c6022412a82c3053e166c01b820502b6083c0f0804503d2036403f86e70dda1b4c3b68e3305ee307418f8ba4811317b49f08553093e1b040588501084e4774059801102ee03c40f38ed901b236ca043c6090cd205141249127063a064c13984270515005e15c80171abe051418c8347049209441ba40178d82086c0dc85ed0106127c08d9461069e0ae430480b1002e2e7c00581e7172202cc176815f04f609bc1a34017a7c61fa438c86c101620c7c0c7901d138a02cc00b894104f5020e30481d3043602c458f800b1636124c0ab825305da02341658b1d04920934041834700be0ae413780070691020e04681b903a6449c01c84630caa2c9c6178b2928f650b4010848880ef01dc0414085800a293c5238085145e002c5218503148a44fc0dc408583a60332005c21d016218541788dc50016353a041c06f043e055c12383fe80ef035442d8077047901e603a8097005d019e3f1801504ba00140338255084e24246e6406780da4cdc1398275000a4bcc0b180f5066633a4484807900ce12c412181791d4101e619e84be80cf059c036801504ba1f8c99b848f04e609d4002811b00f21af433e84b1012224240bc8dcd25e633a4750806680f3004c12a934504e2152485e4013a5e618b4009406d802a097499b8005045a11bc03684ab00f23734205867312ce4724674848c80f34574484406d80f201b403ec015000a09740358183026604ac0388805124a00ec128890106320dd203cc17d00db0024237406b80de0332033c15b07ca090c9068016803f0b941d78011005a007a032c28323a20a1406d85ad151d004e9a9801280bb3974343833880a300bc54a8038809b03b41aa816901f60172024c0b11ce9011e03a802e80770af4002403985760012017c2c1000900760728005145a288400e8a29019a28640048a2b144a24ac3f587cd227e00bc50f8a270066140c50e402f801228ac0668a1912561fcc3c2913f143e25b49798a1c803b00245158a2501ca28840668a1928ce44fc0028a6f0ce6287a002c009000a296c00280e5108633d4046801d051e2ce200ec00501ca210c67a802f0372007410d895712b20264362935b063e2fd401c81b7060500e6046868c8017123c2ba400580720014017801d0132087426d87f30f0a002c01d88431482112415782090c82021a01dc41f0017002c0028b18807300140058b19003a026414887f30f0a08742478099083e))) (q (q (ReplayFast.packedGroup 6 0x40048029032a4c5c00e400d800224240068057026e041c00480f500510036484852f0022143c00080390bc2002411280291b7a529416f82e122521adc006401d8726007406d80f30df643b429d87170d26197c57c8aeb063e3f7200dc005002a097400d817d030604cc095802100621a940124031825604cc0c1817d002a09742878805004b236c1c440218266060c0be80150022143c038880500760d1c297915d04a209343008375225213dc2bf82328037000c000801504ba0824234802d058200e42f08655000e008400d94a51b7a09341708b4d0596009476c85d70cfa0bbc4714025806228dc0a689bc804300e432a82c10bc20054893885b041200441bb852f0a1e0c442a28021294a0b84674800d8bae0032010c2c100420ce42138024805b000c78e400d87c6000c7a3800d1db605bc069402b807e0ef43d884ef053500960018edb1e8a10b47a3401787ce085c1f240079e52000e00a8017005609240028003000e013401c4017802e0044001c00300ea00aa001c0b1004a000c00a90cb00590096015803322ba0092019c3af069e143c000825f002a097412080031cba01247398235141a461c2dd80430ad214d41ca40038162001c020804b004a00dc1d78005002a0974039800300a60d6c00c4003807a00cc79b804b004a00dc1d78003000e011419390df129a0dea022c033009600dc1d78003009e3bb486f945310821ea42178044809f001c7de8f99203e40842e784ce8097001c020804a809b014c1ad89e10dc5012e01980150711010603a803a806f00cc0018626806700f400a807904ba08dc39688010482000c0008377209a40ac459851925b2324c90e402b800e00ea001c015000e00ec1248025000a00ac02989e100060ebc1a8402b800e00ac13d8003075e253486f40039a2a000c015c025000e00ac01d915d075e0ddc03c801504ba090401e8fe30e561b4c000902912c20184275856b24fe0d9a015c025000e00ac1d7915d007500ae00a807904ba00f47f182410e5e202439586d306ee24b42c889610b7613ac2b58569019200041ca93d70c6e38cc7e040258072001e00280b1000e01e400a825d002209ec0128057057201c40208908804b001c008827b04be0094077803d046e1cc43bb872b0da601e400a825d00020b04297802b2576044c0108501084e16fc01982fb064a3fcc74f8fa91fea38cc11f93d68067347c028402b800e0b0429780ef007a08dc39986f700f2005412e829d05c20b7c1918ce90ace15fc2eb85bf02222584754929f1f910096012800700f2004404e801504ba09ec02b807100d60242012c007002209ec0728079002a09741608e470a5e08dc3988009011e1ddc01282fb294a0a8c382826b00420944213892506ba14441458655064a04c40934025800e004413d8079002a09740198051005600941384033800e004413d8ce9002a0b04297808f0012053c72382370e5a2004395825f00f2097412080010452093417082df049e0c8c16585670afe09bc1ea85d7083a1af41bb835d12f601940ed828b0eaa07dc04f87ef068214dc28c92d90a6a13743fa83950cb62d4a003c007000900a6537870d029a2182003c00700d6075400340238226064c4ad4007800a02c4003803302fa04cc01186e10306059c01482590216005487c82390e661bbc01b8273003e1a9442b834700b6012c02e803d00fd012e00a836d0d560df4182835f05620c84993403782fa060c085827b100a256c152826d069900ce058800700461b8415f8009004600a413d81130066157c2b1890521be064c1f08d1502b614447d340338162008c00386e1057e00a42b0855d000e008c085827b0226064c0194029800a02c401180070dc200a400f868a8053005412e800704f600a40998070805300240144033a66e256a014c02304f6001c37080e500ce1a2a011c023001201d412c80b1004e37643ed40238046001c15c80048047001c00282a1002a097416f8009000a005412e824d049e02c429882c700460d1c0c186a51305008e058800501ca017c03382bf0a1d008612a8193004a0142003c02f00ea0014003801b802a3732003c02f002a0924127802101620dd40038059004609ea003c02f002a0924893885b049e0dd400d807501820b2c058824d04e6001c0499346800f00bc00a8249224e29440b3824f000e19541bc806901c1006e00a85e5003609bc06583a0804300bc00a8249049e00841398059003609bc1ba4021805e005412482df0042006c004886504f60894352402181ca00bc00a824905c2093414f80750bc201642f282790012089401089a1005a039c00183bd058900862eb802101f203ac054804b0059008e137801b85c20bf200cc6e328ee0d6200bc3af0059002e1838d7e8003002400d8bb501ca00240028001002e002c0278b2b125e24cc526804d00661b1c0dc802313ba094c5cc82f108921e0c38e870100322ef4251808b031a04744e24019801200140728001002e002c01981b9009e008c4ee82531732293417884490f061c743bd81451cba00645958219125e24cc02683290052046c099834700b600dc5e9943b0962235453b4037832212640dd80b5017203b436a814b06a9008e0dc80050012039400080170016013c5958a4d04320aa43c1877b0e3a1dbc0638bbd006e2f4c24c89cd0236) (ReplayFast.packedGroup 3 0x159403c80b1067200a400f827b100a008a002c00100f202c4007801713ee01d4001c00d001200ec017802b000641c400984ef0ad6043c003842f05260042000c0e50162005400080048047008c002401980320012001c003006900a60018c44804b2414002402185fa001200ec2a10009006e0958004802f000c78c401380063c82008c0031e3d00360018f228013000c792400780063c6a000c01b005a0a3c001825d001a00041398007131e373400b933700ce01b426f8012800f000c000827304ba00344c78dcd294a33a41f08141000d000612e800d0a1e00040298009044a45b40ae40018006143c059825d0482)) (q (ReplayFast.packedGroup 2 0x15ec0bc88a900410036000856500ea00240588079000600ec003800d04e6007c41a8029067100360008565000a01d405880790006158c2af803b04f6044c01290df1401002612c80008007003c00b89f70005001e0238000800b0004023801b000a02c403a803b04b2060c0be8655004e00042b1855f0076) (q (ReplayFast.packedGroup 1 0x9cc02980010ac6157c05882bf112a51dc0fa8019038a072c28282c92412018c130800a8007000403a80b100f2000c01d800d003a0d34003827b04de) (ReplayFast.packedGroup 0 0x540048007000201d4002803b0216003400e834d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30315 : (runProg 6 (evenMask 217) (s30315,get4 s30315 0) p30315).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4339 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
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
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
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
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h26 h40 h82 h84 h86 h88 h92 h94 h100 h104 h106 h108 h126
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30315 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3794,Z7733,(R u1 Z3 1)⟩,⟨(R u79 Z752 79),(R Z4682 u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2028 u104 104),(R (R Z5533 u26 26) u96 96),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u126 Z2998 126),Z6596,(R u126 Z2998 126),(R u126 Z2998 126)⟩⟩,⟨⟨(R u84 Z175 84),(R Z4016 u72 72),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1145,(R (R Z4853 u72 72) u96 96),Z1145,Z1145⟩,⟨Z2329,(R Z5691 u106 106),Z2329,Z2329⟩,⟨(R u126 Z3220 126),(R Z6889 u92 92),(R u126 Z3220 126),(R u126 Z3220 126)⟩⟩,⟨⟨(R u1 Z423 1),Z4184,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1456,Z5023,Z1456,Z1456⟩,⟨(R u113 Z2530 113),(R (R Z6003 u40 40) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3397,(R (R Z7156 u40 40) u104 104),Z3397,Z3397⟩⟩,⟨⟨Z602,(R Z4444 u106 106),Z602,Z602⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R Z5422 u26 26) u87 87),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u113 Z2743 113),(R Z6222 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3617,(R (R Z7446 u40 40) u104 104),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3847,Z7768,(R u65 Z23 65)⟩,⟨(R u79 Z788 79),(R (R Z4740 u72 72) u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2131 u106 106),(R Z5562 u26 26),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3049 127),(R (R Z6639 u40 40) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z225 65),Z4072,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1265,(R Z4906 u87 87),Z1265,Z1265⟩,⟨Z2363,(R (R Z5740 u96 96) u120 120),Z2363,Z2363⟩,⟨(R u127 Z3249 127),(R Z6972 u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z474,(R Z4339 u87 87),Z474,Z474⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5093 u87 87),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u49 Z2549 49),Z6062,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3460,(R (R Z7234 u82 82) u92 92),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z657 79),(R Z4488 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1907,(R Z5445 u87 87),Z1907,Z1907⟩,⟨(R u86 Z2798 86),Z6312,(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3663,(R (R Z7614 u40 40) u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3884,(R (R Z7820 u40 40) u104 104),(R u1 Z40 1)⟩,⟨Z917,(R (R (R Z4799 u26 26) u72 72) u87 87),Z917,Z917⟩,⟨(R Z2159 u44 44),(R Z5587 u96 96),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3093,Z6698,Z3093,Z3093⟩⟩,⟨⟨(R Z271 u22 22),(R Z4110 u120 120),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R (R (R Z1340 u82 82) u92 92) u94 94),(R Z4964 u87 87),(R (R (R Z1340 u82 82) u92 92) u94 94),(R (R (R Z1340 u82 82) u92 92) u94 94)⟩,⟨Z2401,(R Z5819 u106 106),Z2401,Z2401⟩,⟨(R u63 Z3270 63),Z7012,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z512,(R Z4364 u87 87),Z512,Z512⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5112 u26 26) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2622 113),Z6098,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3506,(R Z7268 u82 82),Z3506,Z3506⟩⟩,⟨⟨Z696,(R Z4532 u96 96),Z696,Z696⟩,⟨Z1943,(R Z5484 u87 87),Z1943,Z1943⟩,⟨(R (R Z2882 u24 24) u40 40),Z6442,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3706,(R (R (R Z7653 u40 40) u92 92) u104 104),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3954,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1037,(R (R Z4822 u26 26) u72 72),Z1037,Z1037⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z5636 u106 106),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u63 Z3140 63),(R (R (R Z6832 u40 40) u94 94) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z315 15),Z4153,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1382,Z4986,Z1382,Z1382⟩,⟨(R u108 Z2493 108),(R (R Z5926 u40 40) u104 104),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3328,(R (R Z7075 u40 40) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z556 79),(R Z4404 u26 26),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1765,(R Z5158 u106 106),Z1765,Z1765⟩,⟨(R u84 Z2688 84),Z6164,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3572,(R Z7321 u94 94),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z727 15),(R Z4612 u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1973 u104 104),(R Z5512 u26 26),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2947 113),(R (R Z6544 u40 40) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3746,(R Z7693 u94 94),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3813,Z7744,(R u1 Z7 1)⟩,⟨Z758,(R Z4700 u120 120),Z758,Z758⟩,⟨Z2086,(R (R Z5537 u26 26) u96 96),Z2086,Z2086⟩,⟨(R u126 Z3009 126),(R (R Z6603 u40 40) u104 104),(R u126 Z3009 126),(R u126 Z3009 126)⟩⟩,⟨⟨(R u100 Z182 100),(R Z4028 u72 72),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R Z1154 u24 24),(R (R Z4857 u72 72) u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2344,(R Z5719 u96 96),Z2344,Z2344⟩,⟨(R u126 (R Z3227 u94 94) 126),(R (R Z6905 u82 82) u92 92),(R u126 (R Z3227 u94 94) 126),(R u126 (R Z3227 u94 94) 126)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4316 u26 26) u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1466,Z5027,Z1466,Z1466⟩,⟨(R u113 Z2535 113),Z6018,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3417,(R (R Z7177 u82 82) u94 94),Z3417,Z3417⟩⟩,⟨⟨(R Z612 u92 92),Z4456,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R Z5426 u26 26) u87 87),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2753,Z6244,Z2753,Z2753⟩,⟨Z3632,(R (R Z7472 u40 40) u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3858,(R (R Z7779 u40 40) u104 104),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4746 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2141,(R (R Z5568 u26 26) u106 106),Z2141,Z2141⟩,⟨(R u127 Z3061 127),(R (R Z6644 u40 40) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4080 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1274,Z4912,Z1274,Z1274⟩,⟨(R Z2372 u62 62),(R (R Z5747 u96 96) u120 120),(R Z2372 u62 62),(R Z2372 u62 62)⟩,⟨(R u127 Z3253 127),(R Z6980 u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z486,(R Z4346 u87 87),Z486,Z486⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5097 u87 87),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2570 113),Z6070,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3467,(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),Z3467,Z3467⟩⟩,⟨⟨Z669,Z4498,Z669,Z669⟩,⟨Z1920,(R (R Z5451 u87 87) u120 120),Z1920,Z1920⟩,⟨(R u63 Z2811 63),(R (R Z6324 u40 40) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3672,(R (R Z7634 u92 92) u94 94),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3899,(R (R Z7828 u40 40) u104 104),(R u1 Z44 1)⟩,⟨(R Z940 u20 20),(R (R (R Z4806 u72 72) u87 87) u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2210 u44 44),(R (R Z5601 u96 96) u106 106),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3097 u44 44),(R Z6714 u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z282,(R Z4130 u87 87),Z282,Z282⟩,⟨Z1345,(R Z4970 u26 26),Z1345,Z1345⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5843 u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3274 63),(R (R Z7019 u40 40) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4378 u26 26) u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5120 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2635 113),Z6110,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3522,(R (R (R Z7275 u40 40) u82 82) u104 104),Z3522,Z3522⟩⟩,⟨⟨Z706,(R Z4540 u96 96),Z706,Z706⟩,⟨Z1955,(R (R Z5490 u87 87) u106 106),Z1955,Z1955⟩,⟨Z2912,(R (R (R Z6466 u40 40) u92 92) u104 104),Z2912,Z2912⟩,⟨Z3716,(R Z7665 u92 92),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3980 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1048 u22 22),(R (R Z4831 u72 72) u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z5654 u96 96),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u127 (R u126 Z3154 126) 127),Z6844,(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4158,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1390 u92 92),Z4993,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u49 Z2511 49),(R Z5962 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3352,(R Z7112 u92 92),Z3352,Z3352⟩⟩,⟨⟨Z567,(R (R Z4412 u26 26) u120 120),Z567,Z567⟩,⟨(R Z1789 u36 36),(R Z5162 u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2705 49),(R Z6184 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3579,(R Z7345 u94 94),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z735 15),Z4632,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1977,(R Z5517 u26 26),Z1977,Z1977⟩,⟨(R u113 Z2956 113),Z6556,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3759,(R (R (R Z7705 u40 40) u94 94) u104 104),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3828,(R (R Z7751 u40 40) u104 104),(R u1 Z12 1)⟩,⟨(R u15 Z762 15),Z4714,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2104,(R Z5551 u26 26),Z2104,Z2104⟩,⟨(R u63 Z3023 63),Z6622,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4036 u72 72),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1248,(R (R (R Z4886 u72 72) u106 106) u120 120),Z1248,Z1248⟩,⟨Z2349,(R Z5723 u96 96),Z2349,Z2349⟩,⟨(R u63 Z3233 63),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4324 u87 87),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1471,Z5049,Z1471,Z1471⟩,⟨Z2541,Z6030,Z2541,Z2541⟩,⟨Z3434,(R (R (R Z7195 u40 40) u82 82) u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z622 15),Z4464,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1892,(R Z5431 u87 87),Z1892,Z1892⟩,⟨(R (R Z2777 u22 22) u62 62),(R (R Z6266 u40 40) u104 104),(R (R Z2777 u22 22) u62 62),(R (R Z2777 u22 22) u62 62)⟩,⟨Z3639,(R (R (R Z7581 u40 40) u94 94) u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3864,(R (R Z7799 u40 40) u104 104),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4754 u26 26) u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2145,(R Z5573 u26 26),Z2145,Z2145⟩,⟨Z3071,(R (R Z6648 u40 40) u104 104),Z3071,Z3071⟩⟩,⟨⟨Z244,Z4088,Z244,Z244⟩,⟨Z1283,(R (R Z4952 u26 26) u87 87),Z1283,Z1283⟩,⟨(R u126 Z2382 126),(R Z5797 u106 106),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u127 Z3257 127),(R Z6988 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z497,(R Z4354 u87 87),Z497,Z497⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5102 u26 26),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2593 u82 82),(R (R Z6076 u40 40) u104 104),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3493,(R (R (R Z7250 u40 40) u82 82) u104 104),Z3493,Z3493⟩⟩,⟨⟨Z688,Z4506,Z688,Z688⟩,⟨Z1929,(R (R Z5458 u87 87) u96 96),Z1929,Z1929⟩,⟨(R u63 Z2826 63),Z6412,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3684,(R (R Z7639 u92 92) u94 94),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3915 u87 87),(R (R Z7832 u40 40) u104 104),(R u65 Z65 65)⟩,⟨(R u84 Z953 84),(R (R Z4813 u26 26) u72 72),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R u108 Z2217 108),(R (R Z5605 u96 96) u120 120),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3111 108),(R (R Z6741 u40 40) u104 104),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u86 Z293 86),(R Z4135 u26 26),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1355,(R Z4975 u26 26),Z1355,Z1355⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5848 u106 106),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3317,Z7032,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z531 15),(R Z4387 u26 26),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1729,Z5129,Z1729,Z1729⟩,⟨Z2652,Z6138,Z2652,Z2652⟩,⟨Z3539,(R Z7281 u82 82),Z3539,Z3539⟩⟩,⟨⟨Z715,(R Z4548 u96 96),Z715,Z715⟩,⟨Z1959,(R Z5497 u87 87),Z1959,Z1959⟩,⟨(R u49 Z2927 49),(R (R (R Z6506 u40 40) u94 94) u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3722,(R (R (R Z7671 u40 40) u92 92) u104 104),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3996 u26 26) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1075 u87 87),(R (R Z4838 u72 72) u96 96),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2295,(R Z5673 u106 106),Z2295,Z2295⟩,⟨(R u127 Z3165 127),(R (R Z6865 u40 40) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4168,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1401,(R (R Z5005 u96 96) u106 106),Z1401,Z1401⟩,⟨(R u49 Z2519 49),Z5978,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3359,(R Z7126 u94 94),Z3359,Z3359⟩⟩,⟨⟨(R Z587 u44 44),(R Z4416 u26 26),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u100 Z1800 100),(R (R Z5175 u106 106) u120 120),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2718 49),(R Z6200 u82 82),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3591,(R (R Z7363 u40 40) u104 104),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z744 79),(R Z4656 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z2002 u40 40),(R Z5523 u26 26),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2979,Z6566,Z2979,Z2979⟩,⟨Z3763,(R (R (R Z7714 u40 40) u94 94) u104 104),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3832,Z7757,(R u65 Z19 65)⟩,⟨(R u15 Z766 15),(R Z4733 u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2122,(R Z5555 u26 26),Z2122,Z2122⟩,⟨(R u63 Z3035 63),(R (R Z6631 u40 40) u104 104),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4044 u72 72),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1260 u26 26),(R (R Z4895 u72 72) u120 120),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2355,(R (R Z5734 u96 96) u106 106),Z2355,Z2355⟩,⟨(R u63 Z3238 63),(R (R Z6939 u40 40) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z455,(R (R Z4328 u87 87) u96 96),Z455,Z455⟩,⟨(R Z1495 u94 94),(R (R Z5088 u26 26) u87 87),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2545 49),Z6040,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3452,(R (R Z7228 u82 82) u92 92),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z646 79),Z4480,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1899,(R Z5439 u87 87),Z1899,Z1899⟩,⟨(R u126 (R u86 Z2788 86) 126),Z6292,(R u126 (R u86 Z2788 86) 126),(R u126 (R u86 Z2788 86) 126)⟩,⟨Z3645,Z7595,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,Z7804,(R u1 Z36 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z4763 u72 72),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z2155,(R Z5579 u26 26),Z2155,Z2155⟩,⟨Z3084,Z6658,Z3084,Z3084⟩⟩,⟨⟨Z258,Z4100,Z258,Z258⟩,⟨Z1324,(R Z4957 u87 87),Z1324,Z1324⟩,⟨Z2389,Z5807,Z2389,Z2389⟩,⟨(R u127 Z3261 127),Z6997,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z508 u106 106),(R (R Z4360 u87 87) u120 120),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R Z1630 u24 24),(R (R Z5108 u26 26) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2598 49),Z6090,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3500,(R Z7255 u82 82),Z3500,Z3500⟩⟩,⟨⟨Z692,(R Z4520 u96 96),Z692,Z692⟩,⟨Z1933,(R (R Z5462 u87 87) u96 96),Z1933,Z1933⟩,⟨Z2860,(R (R Z6423 u40 40) u104 104),Z2860,Z2860⟩,⟨Z3699,(R Z7646 u92 92),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3938,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z4818 u26 26) u72 72),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2241,Z5626,Z2241,Z2241⟩,⟨(R u63 Z3136 63),(R (R (R Z6757 u40 40) u82 82) u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z305 15),Z4142,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1363,Z4982,Z1363,Z1363⟩,⟨(R Z2477 u44 44),(R Z5869 u120 120),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3321,(R Z7043 u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4395 u26 26) u106 106),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1736 u36 36),(R Z5142 u96 96),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2671 u20 20) u36 36),(R (R Z6144 u40 40) u104 104),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3553,(R Z7290 u82 82),Z3553,Z3553⟩⟩,⟨⟨(R Z721 u94 94),Z4604,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1969,(R Z5504 u87 87),Z1969,Z1969⟩,⟨Z2935,Z6540,Z2935,Z2935⟩,⟨Z3737,(R Z7683 u92 92),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z146,(R Z4004 u72 72),Z146,Z146⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4845 u72 72),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2318,(R Z5677 u120 120),Z2318,Z2318⟩,⟨(R u126 Z3211 126),Z6870,(R u126 Z3211 126),(R u126 Z3211 126)⟩⟩,⟨⟨Z406,Z4176,Z406,Z406⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z5009 u96 96) u120 120),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u113 Z2526 113),Z5996,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3380,(R (R Z7145 u40 40) u104 104),Z3380,Z3380⟩⟩,⟨⟨(R Z591 u44 44),(R Z4428 u96 96),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u100 Z1847 100),(R Z5190 u120 120),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2732 113),(R (R (R Z6207 u40 40) u82 82) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3613,(R (R Z7423 u92 92) u94 94),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z748 79),(R Z4668 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2022,(R Z5527 u26 26),Z2022,Z2022⟩,⟨(R (R Z2990 u26 26) u62 62),(R (R Z6574 u40 40) u104 104),(R (R Z2990 u26 26) u62 62),(R (R Z2990 u26 26) u62 62)⟩,⟨Z3769,(R Z7719 u94 94),Z3769,Z3769⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3799,(R (R Z7734 u40 40) u104 104),(R u1 Z4 1)⟩,⟨(R u79 Z753 79),(R Z4684 u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2029,(R (R Z5534 u26 26) u96 96),Z2029,Z2029⟩,⟨(R u126 Z3002 126),Z6598,(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨(R u100 Z176 100),(R (R Z4022 u72 72) u106 106),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R Z1150 u24 24),(R (R Z4854 u72 72) u96 96),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2330,Z5700,Z2330,Z2330⟩,⟨(R u126 Z3224 126),(R Z6890 u94 94),(R u126 Z3224 126),(R u126 Z3224 126)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4313 u26 26) u87 87),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1457,Z5024,Z1457,Z1457⟩,⟨(R u113 Z2531 113),(R (R Z6004 u40 40) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3399,(R (R Z7157 u40 40) u104 104),Z3399,Z3399⟩⟩,⟨⟨(R u108 Z604 108),Z4446,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R Z5423 u26 26) u87 87),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u113 Z2744 113),(R Z6228 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3618,(R (R Z7461 u40 40) u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3848,(R (R Z7769 u40 40) u104 104),(R u65 Z24 65)⟩,⟨(R u79 Z791 79),(R Z4742 u72 72),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z2133 u106 106),(R (R Z5563 u26 26) u120 120),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3051 127),(R (R Z6640 u40 40) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z226 65),Z4074,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1267,(R Z4907 u26 26),Z1267,Z1267⟩,⟨Z2366,(R Z5743 u96 96),Z2366,Z2366⟩,⟨(R u127 Z3250 127),(R Z6974 u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4340 u87 87),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R (R (R Z1522 u22 22) u26 26) u62 62),(R Z5094 u87 87),(R (R (R Z1522 u22 22) u26 26) u62 62),(R (R (R Z1522 u22 22) u26 26) u62 62)⟩,⟨(R u49 Z2550 49),Z6064,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3463,(R (R Z7236 u82 82) u92 92),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z658 79),Z4492,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1911,(R (R Z5447 u87 87) u106 106),Z1911,Z1911⟩,⟨(R u126 (R u86 Z2799 86) 126),Z6318,(R u126 (R u86 Z2799 86) 126),(R u126 (R u86 Z2799 86) 126)⟩,⟨Z3665,(R (R Z7615 u40 40) u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3885,(R (R Z7821 u40 40) u104 104),(R u1 Z41 1)⟩,⟨Z934,(R (R Z4800 u72 72) u87 87),Z934,Z934⟩,⟨(R Z2162 u44 44),Z5589,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z3094 u44 44),Z6706,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4112 u120 120),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1341,(R Z4966 u26 26),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5830,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3271 63),Z7014,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4374 u26 26),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5113 u26 26),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2632 113),Z6100,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3517,(R Z7270 u82 82),Z3517,Z3517⟩⟩,⟨⟨Z697,(R Z4534 u96 96),Z697,Z697⟩,⟨Z1944,(R Z5486 u87 87),Z1944,Z1944⟩,⟨(R (R Z2883 u24 24) u40 40),Z6446,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3707,(R (R (R Z7660 u40 40) u92 92) u104 104),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3974 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1038,(R (R (R Z4823 u26 26) u72 72) u120 120),Z1038,Z1038⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z5640 u120 120),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u127 (R u126 Z3151 126) 127),(R Z6837 u94 94),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R u15 Z317 15),Z4154,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1383,Z4987,Z1383,Z1383⟩,⟨(R Z2504 u104 104),(R (R Z5927 u40 40) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3335,(R (R Z7107 u92 92) u94 94),Z3335,Z3335⟩⟩,⟨⟨(R u79 Z557 79),(R Z4406 u26 26),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1786 u36 36),Z5159,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u100 (R u84 Z2689 84) 100),(R Z6172 u82 82),(R u100 (R u84 Z2689 84) 100),(R u100 (R u84 Z2689 84) 100)⟩,⟨Z3575,(R (R Z7332 u92 92) u94 94),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z728 15),Z4616,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1974 u104 104),(R (R Z5514 u26 26) u106 106),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2952 113),Z6546,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3749,(R Z7695 u94 94),Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3817,Z7746,(R u1 Z8 1)⟩,⟨(R u15 Z759 15),Z4704,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2087,(R (R Z5538 u26 26) u96 96),Z2087,Z2087⟩,⟨(R Z3015 u106 106),(R (R Z6604 u40 40) u104 104),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),(R Z4030 u72 72),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1155,(R (R Z4869 u72 72) u106 106),Z1155,Z1155⟩,⟨Z2345,(R Z5720 u96 96),Z2345,Z2345⟩,⟨(R u126 (R Z3228 u94 94) 126),(R (R Z6906 u82 82) u94 94),(R u126 (R Z3228 u94 94) 126),(R u126 (R Z3228 u94 94) 126)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4318 u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1467,(R Z5038 u106 106),Z1467,Z1467⟩,⟨(R u113 Z2537 113),Z6022,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3418,(R (R (R Z7181 u40 40) u82 82) u104 104),Z3418,Z3418⟩⟩,⟨⟨Z618,(R Z4458 u120 120),Z618,Z618⟩,⟨Z1871,(R (R Z5427 u26 26) u87 87),Z1871,Z1871⟩,⟨Z2756,(R Z6248 u92 92),Z2756,Z2756⟩,⟨Z3633,(R (R Z7473 u40 40) u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3860,(R (R Z7780 u40 40) u104 104),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4747 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2142,(R (R (R Z5569 u26 26) u106 106) u120 120),Z2142,Z2142⟩,⟨(R u127 Z3062 127),(R (R Z6645 u40 40) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4085,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1277,Z4917,Z1277,Z1277⟩,⟨Z2376,(R Z5748 u96 96),Z2376,Z2376⟩,⟨(R u127 Z3254 127),(R Z6982 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z488,(R Z4348 u87 87),Z488,Z488⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5098 u87 87),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2572 113),(R (R Z6073 u40 40) u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3488,(R (R Z7244 u82 82) u94 94),Z3488,Z3488⟩⟩,⟨⟨Z671,Z4500,Z671,Z671⟩,⟨Z1922,(R Z5452 u87 87),Z1922,Z1922⟩,⟨(R u63 Z2814 63),Z6342,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3675,(R (R Z7635 u92 92) u94 94),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3902,(R (R Z7829 u40 40) u104 104),(R u1 Z45 1)⟩,⟨(R Z941 u20 20),(R (R Z4808 u72 72) u87 87),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2211 u44 44),(R Z5602 u96 96),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u108 Z3100 108),Z6721,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u86 Z283 86),(R Z4132 u87 87),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1349,(R Z4971 u26 26),Z1349,Z1349⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5844 u106 106) u120 120),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R (R Z7020 u40 40) u104 104),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4379 u26 26) u96 96),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5123,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2636 113),(R Z6128 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3524,(R (R (R Z7276 u40 40) u82 82) u104 104),Z3524,Z3524⟩⟩,⟨⟨Z708,(R (R Z4542 u96 96) u120 120),Z708,Z708⟩,⟨Z1956,(R (R (R Z5491 u87 87) u106 106) u120 120),Z1956,Z1956⟩,⟨(R u49 Z2917 49),(R (R (R Z6467 u40 40) u92 92) u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3718,(R (R (R Z7667 u40 40) u92 92) u104 104),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3990 u72 72) u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1057 86),(R Z4832 u72 72),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u108 Z2287 108),(R (R Z5656 u96 96) u106 106),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u127 Z3162 127),Z6847,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4160,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R Z1392 u92 92),(R Z4999 u120 120),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u49 Z2514 49),(R Z5964 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3353,(R Z7114 u92 92),Z3353,Z3353⟩⟩,⟨⟨Z573,(R Z4413 u26 26),Z573,Z573⟩,⟨(R u100 Z1796 100),Z5163,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2706 49),(R (R Z6192 u82 82) u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3581,(R (R (R Z7346 u40 40) u94 94) u104 104),Z3581,Z3581⟩⟩,⟨⟨(R u15 Z741 15),Z4636,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1989,(R (R Z5518 u26 26) u120 120),Z1989,Z1989⟩,⟨(R u113 Z2958 113),Z6558,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3760,(R Z7708 u94 94),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3829,(R (R Z7752 u40 40) u104 104),(R u1 Z14 1)⟩,⟨(R u15 Z763 15),Z4716,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2105,(R (R Z5552 u26 26) u106 106),Z2105,Z2105⟩,⟨(R u63 Z3024 63),Z6626,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4038 u72 72) u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1256 u26 26),(R (R Z4887 u72 72) u106 106),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2350,(R Z5727 u96 96),Z2350,Z2350⟩,⟨(R u63 Z3234 63),(R Z6913 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4325 u87 87) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1473,(R Z5051 u120 120),Z1473,Z1473⟩,⟨(R u49 Z2542 49),Z6032,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3437,(R (R Z7216 u82 82) u94 94),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z630 15),(R Z4470 u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1893,(R (R Z5432 u87 87) u96 96),Z1893,Z1893⟩,⟨(R (R Z2778 u22 22) u62 62),(R (R Z6268 u40 40) u104 104),(R (R Z2778 u22 22) u62 62),(R (R Z2778 u22 22) u62 62)⟩,⟨Z3641,(R Z7584 u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R (R Z7800 u40 40) u104 104),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4757 u72 72) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2146,(R (R Z5574 u26 26) u120 120),Z2146,Z2146⟩,⟨Z3073,(R (R Z6650 u40 40) u104 104),Z3073,Z3073⟩⟩,⟨⟨Z247,Z4092,Z247,Z247⟩,⟨Z1285,(R Z4953 u87 87),Z1285,Z1285⟩,⟨Z2383,(R Z5798 u106 106),Z2383,Z2383⟩,⟨(R u127 Z3258 127),(R Z6990 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z499,(R Z4355 u87 87),Z499,Z499⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5103 u26 26),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2594,Z6078,Z2594,Z2594⟩,⟨Z3495,(R Z7251 u82 82),Z3495,Z3495⟩⟩,⟨⟨Z689,(R Z4517 u96 96),Z689,Z689⟩,⟨Z1930,(R (R Z5459 u87 87) u96 96),Z1930,Z1930⟩,⟨(R u127 Z2846 127),Z6414,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3686,(R (R Z7641 u92 92) u94 94),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3926,Z7838,(R u65 Z66 65)⟩,⟨Z963,(R (R Z4814 u26 26) u72 72),Z963,Z963⟩,⟨(R u108 Z2218 108),(R Z5606 u96 96),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3114 108),(R (R Z6752 u82 82) u92 92),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4136 u26 26),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1356,(R (R Z4976 u26 26) u120 120),Z1356,Z1356⟩,⟨Z2454,(R (R Z5850 u106 106) u120 120),Z2454,Z2454⟩,⟨Z3318,Z7033,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z539 79),(R Z4388 u26 26),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1733 u36 36),Z5134,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2658,Z6140,Z2658,Z2658⟩,⟨Z3540,(R Z7282 u82 82),Z3540,Z3540⟩⟩,⟨⟨(R Z718 u94 94),(R Z4594 u106 106),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1960,(R Z5499 u87 87),Z1960,Z1960⟩,⟨(R u49 Z2929 49),(R (R (R Z6507 u40 40) u94 94) u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3724,(R (R (R Z7672 u40 40) u92 92) u104 104),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3998 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4840 u72 72),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2300,Z5674,Z2300,Z2300⟩,⟨(R u127 Z3166 127),(R (R Z6866 u40 40) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4170,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1404,(R Z5006 u96 96),Z1404,Z1404⟩,⟨(R u49 Z2522 49),Z5980,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3372,(R Z7127 u94 94),Z3372,Z3372⟩⟩,⟨⟨(R Z588 u44 44),Z4422,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1808,(R Z5176 u106 106),Z1808,Z1808⟩,⟨(R u49 Z2719 49),(R Z6202 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3598,(R (R Z7381 u40 40) u104 104),Z3598,Z3598⟩⟩,⟨⟨(R u79 Z745 79),(R Z4660 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2015,(R Z5524 u26 26),Z2015,Z2015⟩,⟨(R (R Z2987 u26 26) u62 62),Z6568,(R (R Z2987 u26 26) u62 62),(R (R Z2987 u26 26) u62 62)⟩,⟨Z3764,(R (R (R Z7715 u40 40) u94 94) u104 104),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3837,Z7758,(R u65 Z20 65)⟩,⟨(R u15 Z767 15),(R (R Z4737 u26 26) u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2125,(R (R Z5556 u26 26) u120 120),Z2125,Z2125⟩,⟨(R u63 Z3036 63),(R (R Z6632 u40 40) u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z212 1),Z4052,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1261,(R Z4896 u72 72),Z1261,Z1261⟩,⟨Z2357,(R (R (R Z5735 u96 96) u106 106) u120 120),Z2357,Z2357⟩,⟨(R u63 Z3241 63),(R Z6960 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z459,(R Z4334 u87 87),Z459,Z459⟩,⟨(R Z1496 u94 94),(R Z5089 u87 87),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2546 49),Z6042,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3455,(R (R Z7230 u82 82) u92 92),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z647 79),Z4482,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1900,(R (R Z5440 u87 87) u120 120),Z1900,Z1900⟩,⟨(R u86 Z2789 86),Z6298,(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3649,(R (R Z7598 u40 40) u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,Z7813,(R u1 Z37 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z4764 u72 72),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2156,(R (R Z5581 u26 26) u120 120),Z2156,Z2156⟩,⟨Z3086,Z6660,Z3086,Z3086⟩⟩,⟨⟨Z260,Z4104,Z260,Z260⟩,⟨(R (R (R Z1335 u82 82) u92 92) u94 94),(R (R Z4959 u87 87) u106 106),(R (R (R Z1335 u82 82) u92 92) u94 94),(R (R (R Z1335 u82 82) u92 92) u94 94)⟩,⟨(R u126 Z2390 126),(R Z5811 u120 120),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u127 Z3263 127),Z6999,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z509 u106 106),(R Z4361 u87 87),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R Z1631 u24 24),(R Z5109 u26 26),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2609 49),Z6092,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3501,(R Z7256 u82 82),Z3501,Z3501⟩⟩,⟨⟨Z693,(R (R Z4526 u96 96) u106 106),Z693,Z693⟩,⟨Z1934,(R (R Z5474 u87 87) u106 106),Z1934,Z1934⟩,⟨Z2870,(R (R Z6424 u40 40) u104 104),Z2870,Z2870⟩,⟨Z3701,(R Z7648 u92 92),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z88,Z3939,Z88,Z88⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R (R Z4819 u26 26) u72 72) u106 106),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z5632 u106 106),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u63 Z3137 63),(R (R Z6811 u40 40) u104 104),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4144,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1364,Z4983,Z1364,Z1364⟩,⟨(R Z2478 u40 40),Z5883,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3324,(R (R (R Z7046 u40 40) u82 82) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4396 u26 26) u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1737,(R Z5144 u96 96),Z1737,Z1737⟩,⟨(R u100 Z2681 100),Z6148,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3555,(R Z7291 u82 82),Z3555,Z3555⟩⟩,⟨⟨(R Z722 u94 94),Z4606,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1970,(R (R Z5506 u87 87) u120 120),Z1970,Z1970⟩,⟨(R u113 Z2940 113),(R (R Z6541 u40 40) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3738,(R Z7685 u92 92),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z152,(R (R Z4006 u72 72) u96 96),Z152,Z152⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R Z4847 u72 72),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2319,Z5678,Z2319,Z2319⟩,⟨(R u126 Z3214 126),Z6873,(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4178 u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1447,(R Z5010 u96 96),Z1447,Z1447⟩,⟨(R u113 Z2527 113),Z5998,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3392,(R (R Z7152 u40 40) u104 104),Z3392,Z3392⟩⟩,⟨⟨Z593,Z4434,Z593,Z593⟩,⟨(R u100 Z1848 100),(R (R Z5418 u26 26) u87 87),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2733 113),(R (R (R Z6208 u40 40) u82 82) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3614,(R (R (R Z7427 u40 40) u92 92) u104 104),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z749 79),Z4676,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2024 u104 104),(R Z5528 u26 26),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2991 u26 26) u62 62),(R (R Z6575 u40 40) u104 104),(R (R Z2991 u26 26) u62 62),(R (R Z2991 u26 26) u62 62)⟩,⟨Z3773,(R Z7722 u94 94),Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3800,(R (R Z7741 u40 40) u104 104),(R u1 Z5 1)⟩,⟨(R u79 Z754 79),Z4696,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2083,(R (R (R Z5535 u26 26) u96 96) u106 106),Z2083,Z2083⟩,⟨(R u126 Z3004 126),Z6600,(R u126 Z3004 126),(R u126 Z3004 126)⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),(R (R Z4024 u72 72) u106 106),(R u100 (R u84 Z177 84) 100),(R u100 (R u84 Z177 84) 100)⟩,⟨(R Z1151 u24 24),(R (R Z4855 u72 72) u96 96),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2342,(R Z5705 u120 120),Z2342,Z2342⟩,⟨(R u126 (R Z3225 u94 94) 126),(R (R Z6894 u40 40) u104 104),(R u126 (R Z3225 u94 94) 126),(R u126 (R Z3225 u94 94) 126)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4314 u26 26) u87 87),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1464,Z5025,Z1464,Z1464⟩,⟨(R u113 Z2532 113),Z6006,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3412,Z7160,Z3412,Z3412⟩⟩,⟨⟨(R u108 Z606 108),Z4448,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u100 Z1860 100),(R (R (R Z5424 u26 26) u87 87) u106 106),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2745 113),(R Z6230 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3619,(R (R Z7468 u40 40) u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3849,(R (R Z7776 u40 40) u104 104),(R u65 Z25 65)⟩,⟨(R (R Z810 u72 72) u96 96),(R (R Z4744 u72 72) u106 106),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R Z2134 u106 106),(R (R Z5566 u26 26) u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3056 127),(R (R Z6642 u40 40) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4076,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1268,Z4908,Z1268,Z1268⟩,⟨(R Z2369 u62 62),(R (R Z5744 u96 96) u120 120),(R Z2369 u62 62),(R Z2369 u62 62)⟩,⟨(R u127 Z3251 127),(R (R (R Z6975 u40 40) u92 92) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4342 u87 87) u106 106),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R (R Z1525 u22 22) u26 26) u62 62),(R (R Z5095 u87 87) u106 106),(R (R (R Z1525 u22 22) u26 26) u62 62),(R (R (R Z1525 u22 22) u26 26) u62 62)⟩,⟨(R u49 Z2551 49),Z6066,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3464,(R (R Z7237 u82 82) u92 92),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z659 79),Z4494,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1918,(R Z5448 u87 87),Z1918,Z1918⟩,⟨Z2806,(R (R Z6322 u40 40) u104 104),Z2806,Z2806⟩,⟨Z3670,(R (R Z7616 u40 40) u104 104),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3886,(R (R Z7822 u40 40) u104 104),(R u1 Z42 1)⟩,⟨Z935,(R (R Z4801 u72 72) u87 87),Z935,Z935⟩,⟨Z2189,(R Z5599 u96 96),Z2189,Z2189⟩,⟨(R Z3095 u44 44),Z6710,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z273 u22 22),Z4114,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1343,(R Z4967 u26 26),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5839 u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3272 63),(R (R Z7016 u40 40) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4375 u26 26),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5116 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2633 113),(R Z6104 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3519,(R (R (R Z7272 u40 40) u82 82) u104 104),Z3519,Z3519⟩⟩,⟨⟨Z702,(R Z4536 u96 96),Z702,Z702⟩,⟨(R Z1945 u40 40),(R (R Z5488 u87 87) u106 106),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6454 u92 92),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3708,(R Z7663 u92 92),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3976 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1045 u22 22),(R (R Z4824 u26 26) u72 72),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u108 Z2278 108),Z5648,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 (R u126 Z3152 126) 127),(R (R Z6841 u40 40) u104 104),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4155,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1388 u92 92),(R Z4988 u120 120),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u49 Z2509 49),Z5954,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3341,(R Z7108 u92 92),Z3341,Z3341⟩⟩,⟨⟨Z562,(R Z4408 u26 26),Z562,Z562⟩,⟨(R Z1787 u36 36),Z5160,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u100 (R u84 Z2693 84) 100),(R Z6176 u82 82),(R u100 (R u84 Z2693 84) 100),(R u100 (R u84 Z2693 84) 100)⟩,⟨Z3577,(R (R (R Z7336 u40 40) u92 92) u104 104),Z3577,Z3577⟩⟩,⟨⟨(R u15 Z731 15),(R Z4624 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1975,(R Z5515 u26 26),Z1975,Z1975⟩,⟨(R u113 Z2953 113),Z6548,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3756,(R Z7696 u94 94),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3823,(R (R Z7748 u40 40) u104 104),(R u1 Z9 1)⟩,⟨(R u15 Z760 15),(R Z4710 u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2089,(R (R (R Z5539 u26 26) u96 96) u120 120),Z2089,Z2089⟩,⟨Z3018,Z6608,Z3018,Z3018⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),(R Z4032 u72 72),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1235,(R Z4874 u72 72),Z1235,Z1235⟩,⟨Z2347,(R Z5721 u96 96),Z2347,Z2347⟩,⟨(R u126 (R Z3229 u94 94) 126),(R Z6907 u82 82),(R u126 (R Z3229 u94 94) 126),(R u126 (R Z3229 u94 94) 126)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4320 u87 87),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1468,(R (R Z5039 u106 106) u120 120),Z1468,Z1468⟩,⟨(R u113 Z2538 113),Z6024,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3420,(R (R Z7191 u82 82) u94 94),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z619 15),(R Z4460 u120 120),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1873,(R (R (R Z5428 u26 26) u87 87) u120 120),Z1873,Z1873⟩,⟨Z2765,Z6256,Z2765,Z2765⟩,⟨Z3635,(R (R Z7567 u92 92) u94 94),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3861,(R (R Z7781 u40 40) u104 104),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4749 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2143,(R (R Z5570 u26 26) u106 106),Z2143,Z2143⟩,⟨(R u127 Z3063 127),(R (R Z6646 u40 40) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4086,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1280,(R Z4918 u120 120),Z1280,Z1280⟩,⟨(R u126 Z2377 126),(R (R Z5750 u96 96) u120 120),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u127 Z3255 127),(R (R (R Z6985 u40 40) u94 94) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z491,(R Z4352 u87 87),Z491,Z491⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5099 u87 87) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2573 113),(R (R Z6074 u40 40) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3489,(R (R Z7246 u82 82) u94 94),Z3489,Z3489⟩⟩,⟨⟨Z677,(R Z4502 u120 120),Z677,Z677⟩,⟨Z1923,(R (R Z5455 u87 87) u96 96),Z1923,Z1923⟩,⟨(R u63 Z2815 63),Z6346,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3680,(R (R (R (R Z7636 u40 40) u92 92) u94 94) u104 104),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3903,(R (R Z7830 u40 40) u104 104),(R u65 Z62 65)⟩,⟨(R u84 Z951 84),(R (R Z4809 u72 72) u87 87),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z2212 u44 44),(R Z5603 u96 96),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3105 108),(R (R Z6724 u40 40) u104 104),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4133 u26 26),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1350,(R (R Z4972 u26 26) u106 106),Z1350,Z1350⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5845 u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R (R Z7021 u40 40) u104 104),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4380 u26 26) u96 96),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5125,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2645,Z6130,Z2645,Z2645⟩,⟨Z3536,(R (R (R Z7277 u40 40) u82 82) u104 104),Z3536,Z3536⟩⟩,⟨⟨Z710,(R (R Z4544 u96 96) u120 120),Z710,Z710⟩,⟨Z1957,(R (R Z5492 u87 87) u106 106),Z1957,Z1957⟩,⟨(R u49 Z2920 49),(R (R (R Z6468 u40 40) u92 92) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3719,(R (R (R Z7669 u40 40) u92 92) u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3992 u72 72) u87 87),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 Z1058 86),(R Z4833 u72 72),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z5659 u96 96),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u127 Z3163 127),(R (R Z6856 u40 40) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z354,(R Z4164 u106 106),Z354,Z354⟩,⟨Z1393,Z5000,Z1393,Z1393⟩,⟨(R u49 Z2515 49),Z5968,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3355,(R Z7117 u92 92),Z3355,Z3355⟩⟩,⟨⟨Z579,(R Z4414 u26 26),Z579,Z579⟩,⟨(R u100 Z1797 100),(R Z5173 u106 106),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2707 49),(R Z6194 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3585,(R Z7351 u94 94),Z3585,Z3585⟩⟩,⟨⟨(R u79 Z742 79),(R Z4640 u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1990,(R Z5519 u26 26),Z1990,Z1990⟩,⟨Z2965,Z6562,Z2965,Z2965⟩,⟨Z3761,(R Z7710 u94 94),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3830,(R (R Z7753 u40 40) u104 104),(R u1 Z16 1)⟩,⟨(R u15 Z764 15),(R Z4722 u120 120),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2108,(R Z5553 u26 26),Z2108,Z2108⟩,⟨(R u63 Z3025 63),Z6628,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4040 u72 72) u120 120),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1257 u26 26),(R Z4889 u72 72),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2352,(R Z5730 u96 96),Z2352,Z2352⟩,⟨(R u63 Z3235 63),(R Z6921 u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4326 u87 87) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1490,Z5052,Z1490,Z1490⟩,⟨(R u49 Z2543 49),(R Z6034 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3439,(R (R (R Z7220 u40 40) u82 82) u104 104),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z634 15),(R Z4472 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1894,(R Z5434 u87 87),Z1894,Z1894⟩,⟨(R (R Z2779 u22 22) u62 62),Z6272,(R (R Z2779 u22 22) u62 62),(R (R Z2779 u22 22) u62 62)⟩,⟨Z3642,(R Z7586 u94 94),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R (R Z7801 u40 40) u104 104),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4759 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2153,(R Z5577 u26 26),Z2153,Z2153⟩,⟨Z3075,(R (R Z6651 u40 40) u104 104),Z3075,Z3075⟩⟩,⟨⟨Z249,(R Z4096 u106 106),Z249,Z249⟩,⟨Z1286,(R Z4954 u87 87),Z1286,Z1286⟩,⟨(R u126 Z2384 126),(R (R Z5799 u106 106) u120 120),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u127 Z3259 127),Z6993,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z502,(R Z4356 u87 87),Z502,Z502⟩,⟨Z1619,(R (R Z5104 u26 26) u96 96),Z1619,Z1619⟩,⟨(R u49 Z2596 49),Z6080,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3496,(R Z7253 u82 82),Z3496,Z3496⟩⟩,⟨⟨Z690,(R Z4518 u96 96),Z690,Z690⟩,⟨Z1931,(R (R Z5460 u87 87) u96 96),Z1931,Z1931⟩,⟨(R u127 Z2849 127),Z6418,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3688,(R Z7644 u92 92),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3930 u96 96),Z7849,(R u65 Z68 65)⟩,⟨(R Z969 u87 87),(R (R (R Z4815 u26 26) u72 72) u96 96),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u108 Z2219 108),(R Z5618 u106 106),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3119 u92 92),(R (R Z6753 u82 82) u94 94),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z300,Z4138,Z300,Z300⟩,⟨Z1357,(R Z4977 u26 26),Z1357,Z1357⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z5860 u120 120),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3319,(R (R Z7041 u82 82) u92 92),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z543 79),(R Z4392 u26 26),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1734 u36 36),(R Z5139 u96 96),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2669 u20 20),(R (R Z6142 u40 40) u104 104),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3542,(R Z7288 u82 82),Z3542,Z3542⟩⟩,⟨⟨Z719,(R Z4596 u106 106),Z719,Z719⟩,⟨Z1967,(R Z5501 u87 87),Z1967,Z1967⟩,⟨(R u49 Z2930 49),(R Z6527 u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3733,(R Z7674 u92 92),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z139,(R Z4000 u72 72),Z139,Z139⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z4842 u72 72) u106 106),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2316,Z5675,Z2316,Z2316⟩,⟨(R u126 Z3208 126),(R (R Z6867 u40 40) u104 104),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4172,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1413,(R Z5007 u96 96),Z1413,Z1413⟩,⟨(R u49 Z2524 49),Z5990,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3375,(R (R Z7130 u40 40) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R Z589 u44 44),Z4424,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1817,Z5183,Z1817,Z1817⟩,⟨(R u113 Z2727 113),(R Z6204 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3601,(R Z7412 u94 94),Z3601,Z3601⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4662 u106 106) u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2016,(R (R Z5525 u26 26) u106 106),Z2016,Z2016⟩,⟨(R (R Z2988 u26 26) u62 62),Z6570,(R (R Z2988 u26 26) u62 62),(R (R Z2988 u26 26) u62 62)⟩,⟨Z3765,(R (R (R Z7716 u40 40) u94 94) u104 104),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3842,Z7764,(R u65 Z21 65)⟩,⟨(R u15 Z768 15),(R Z4738 u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2128,(R Z5557 u26 26),Z2128,Z2128⟩,⟨(R u63 Z3037 63),(R (R Z6637 u40 40) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4062 u87 87),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1262,(R Z4899 u72 72),Z1262,Z1262⟩,⟨Z2359,(R (R Z5736 u96 96) u106 106),Z2359,Z2359⟩,⟨(R u63 Z3247 63),(R (R Z6964 u40 40) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z466,(R Z4336 u87 87),Z466,Z466⟩,⟨(R Z1497 u94 94),(R Z5090 u87 87),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2547 49),Z6050,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3456,(R (R (R (R Z7231 u40 40) u82 82) u92 92) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z648 79),Z4484,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1905,(R Z5441 u87 87),Z1905,Z1905⟩,⟨(R u126 Z2796 126),(R Z6302 u92 92),(R u126 Z2796 126),(R u126 Z2796 126)⟩,⟨Z3651,Z7599,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3882,Z7815,(R u1 Z38 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R Z4765 u72 72) u120 120),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R Z2157 u44 44),(R Z5582 u26 26),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3089,Z6668,Z3089,Z3089⟩⟩,⟨⟨Z262,Z4106,Z262,Z262⟩,⟨(R (R (R Z1336 u82 82) u92 92) u94 94),(R Z4962 u87 87),(R (R (R Z1336 u82 82) u92 92) u94 94),(R (R (R Z1336 u82 82) u92 92) u94 94)⟩,⟨(R u126 Z2394 126),Z5812,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3264,(R (R Z7002 u40 40) u104 104),Z3264,Z3264⟩⟩,⟨⟨(R Z510 u106 106),(R Z4362 u87 87),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1659,(R Z5110 u26 26),Z1659,Z1659⟩,⟨(R u49 Z2610 49),Z6094,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3503,(R (R (R Z7258 u40 40) u82 82) u104 104),Z3503,Z3503⟩⟩,⟨⟨Z694,(R (R Z4528 u96 96) u106 106),Z694,Z694⟩,⟨Z1941,(R Z5477 u87 87),Z1941,Z1941⟩,⟨(R Z2880 u40 40),Z6426,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3703,(R Z7650 u92 92),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3946 u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R Z4820 u26 26) u72 72),(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨(R u108 Z2274 108),(R Z5634 u106 106),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3138 63),(R (R (R Z6822 u40 40) u92 92) u104 104),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4146 u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1366,(R Z4984 u106 106),Z1366,Z1366⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z5907 u92 92),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3325,(R Z7047 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z551 79),(R Z4400 u26 26),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u100 Z1751 100),(R (R Z5145 u96 96) u120 120),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u84 Z2682 84),Z6156,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3557,(R Z7292 u82 82),Z3557,Z3557⟩⟩,⟨⟨(R Z723 u94 94),Z4608,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1971 u104 104),(R Z5509 u26 26),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2943 113),(R (R Z6542 u40 40) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3739,(R Z7689 u94 94),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4008 u72 72) u96 96),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1141,(R (R Z4850 u72 72) u96 96),Z1141,Z1141⟩,⟨Z2326,(R Z5689 u106 106),Z2326,Z2326⟩,⟨(R u126 Z3215 126),Z6880,(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4180 u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1452,Z5021,Z1452,Z1452⟩,⟨(R u113 Z2528 113),Z6000,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3394,(R (R Z7154 u40 40) u104 104),Z3394,Z3394⟩⟩,⟨⟨(R u108 Z595 108),Z4436,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R Z5419 u26 26) u87 87),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u113 Z2738 113),(R Z6212 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3615,(R (R (R Z7437 u40 40) u94 94) u104 104),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z750 79),Z4678,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2025 u104 104),(R (R Z5529 u26 26) u120 120),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u126 Z2992 126),(R (R Z6576 u40 40) u104 104),(R u126 Z2992 126),(R u126 Z2992 126)⟩,⟨Z3774,(R Z7728 u94 94),Z3774,Z3774⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3810,Z7742,(R u1 Z6 1)⟩,⟨(R u79 Z757 79),(R Z4698 u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2084,(R (R Z5536 u26 26) u96 96),Z2084,Z2084⟩,⟨Z3006,(R (R Z6602 u40 40) u104 104),Z3006,Z3006⟩⟩,⟨⟨(R u84 Z181 84),(R Z4026 u72 72),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1153 u24 24),(R (R (R Z4856 u72 72) u96 96) u120 120),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2343,(R (R Z5718 u96 96) u106 106),Z2343,Z2343⟩,⟨(R u126 (R Z3226 u94 94) 126),Z6899,(R u126 (R Z3226 u94 94) 126),(R u126 (R Z3226 u94 94) 126)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4315 u26 26) u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1465,(R Z5026 u120 120),Z1465,Z1465⟩,⟨(R u113 Z2534 113),Z6008,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3413,Z7168,Z3413,Z3413⟩⟩,⟨⟨(R u108 Z609 108),Z4452,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R (R Z5425 u26 26) u87 87),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2750,(R Z6232 u82 82),Z2750,Z2750⟩,⟨Z3620,(R (R Z7470 u40 40) u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3854,(R (R Z7778 u40 40) u104 104),(R u65 Z26 65)⟩,⟨Z811,(R Z4745 u72 72),Z811,Z811⟩,⟨Z2135,(R (R Z5567 u26 26) u106 106),Z2135,Z2135⟩,⟨(R u127 Z3057 127),(R (R Z6643 u40 40) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4078 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1273,(R Z4910 u96 96),Z1273,Z1273⟩,⟨Z2370,(R Z5745 u96 96),Z2370,Z2370⟩,⟨(R u127 Z3252 127),(R Z6978 u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4344 u87 87) u106 106),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1553,(R Z5096 u87 87),Z1553,Z1553⟩,⟨(R u113 Z2569 113),Z6068,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3465,(R (R Z7238 u82 82) u94 94),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z660 79),Z4496,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1919,(R Z5450 u87 87),Z1919,Z1919⟩,⟨(R u63 Z2808 63),(R (R Z6323 u40 40) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3671,(R (R Z7633 u92 92) u94 94),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3895 u72 72),(R (R Z7827 u40 40) u104 104),(R u1 Z43 1)⟩,⟨(R Z938 u20 20),(R (R (R Z4802 u72 72) u87 87) u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2204,(R Z5600 u96 96),Z2204,Z2204⟩,⟨(R Z3096 u44 44),Z6713,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u86 Z281 86),Z4116,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1344,(R (R Z4968 u26 26) u96 96),Z1344,Z1344⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5840 u106 106) u120 120),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3273 63),(R (R Z7018 u40 40) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4377 u26 26) u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5118,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2634 113),Z6108,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3521,(R (R (R Z7274 u40 40) u82 82) u104 104),Z3521,Z3521⟩⟩,⟨⟨Z704,(R Z4538 u96 96),Z704,Z704⟩,⟨(R Z1946 u40 40),(R (R Z5489 u87 87) u106 106),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6460 u92 92),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3710,(R Z7664 u92 92),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3978 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1046 u22 22),(R (R Z4827 u72 72) u96 96),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z5650 u120 120),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u127 (R u126 Z3153 126) 127),Z6842,(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4156,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1389 u92 92),(R Z4991 u96 96),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u49 Z2510 49),Z5956,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3351,(R (R (R Z7111 u40 40) u92 92) u104 104),Z3351,Z3351⟩⟩,⟨⟨Z565,(R (R Z4410 u26 26) u120 120),Z565,Z565⟩,⟨(R Z1788 u36 36),Z5161,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2700,(R Z6182 u82 82),Z2700,Z2700⟩,⟨Z3578,(R Z7343 u94 94),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z732 15),Z4628,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1976 u104 104),(R Z5516 u26 26),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u113 Z2955 113),Z6554,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3758,(R (R (R Z7698 u40 40) u94 94) u104 104),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3826,(R (R Z7750 u40 40) u104 104),(R u1 Z10 1)⟩,⟨(R u15 Z761 15),(R Z4712 u120 120),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2099,(R (R Z5540 u26 26) u96 96),Z2099,Z2099⟩,⟨(R u63 Z3019 63),Z6616,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z194,(R Z4034 u72 72),Z194,Z194⟩,⟨Z1247,(R (R Z4880 u72 72) u120 120),Z1247,Z1247⟩,⟨Z2348,(R (R Z5722 u96 96) u120 120),Z2348,Z2348⟩,⟨(R u63 Z3232 63),(R Z6909 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4322 u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1470,(R Z5040 u106 106),Z1470,Z1470⟩,⟨(R u113 Z2540 113),Z6026,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3432,(R Z7194 u82 82),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z621 15),Z4462,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1874,(R (R Z5429 u26 26) u87 87),Z1874,Z1874⟩,⟨(R (R Z2775 u22 22) u62 62),Z6264,(R (R Z2775 u22 22) u62 62),(R (R Z2775 u22 22) u62 62)⟩,⟨Z3637,(R (R (R Z7571 u40 40) u92 92) u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3863,(R (R Z7797 u40 40) u104 104),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4753 u72 72) u87 87),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2144,(R Z5572 u26 26),Z2144,Z2144⟩,⟨Z3068,(R (R Z6647 u40 40) u104 104),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z239 65),Z4087,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1282,Z4919,Z1282,Z1282⟩,⟨Z2378,(R Z5796 u106 106),Z2378,Z2378⟩,⟨(R u127 Z3256 127),(R Z6986 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z496,(R Z4353 u87 87),Z496,Z496⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5100 u87 87),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2575 113),(R (R Z6075 u40 40) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3491,(R Z7249 u82 82),Z3491,Z3491⟩⟩,⟨⟨Z679,(R Z4504 u120 120),Z679,Z679⟩,⟨Z1924,(R (R (R Z5457 u87 87) u96 96) u106 106),Z1924,Z1924⟩,⟨(R u63 Z2820 63),Z6410,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3682,(R (R Z7637 u92 92) u94 94),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3914 u87 87),(R (R Z7831 u40 40) u104 104),(R u65 Z63 65)⟩,⟨(R u84 Z952 84),(R (R Z4811 u72 72) u87 87),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2214 u44 44),(R Z5604 u96 96),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3109 108),(R Z6731 u82 82),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u86 Z292 86),(R Z4134 u26 26),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1351,(R Z4974 u26 26),Z1351,Z1351⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5847 u106 106) u120 120),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3296 127),Z7023,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4385 u26 26),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1712,(R Z5127 u96 96),Z1712,Z1712⟩,⟨Z2647,Z6136,Z2647,Z2647⟩,⟨Z3538,(R Z7279 u82 82),Z3538,Z3538⟩⟩,⟨⟨Z712,(R Z4546 u96 96),Z712,Z712⟩,⟨Z1958,(R Z5495 u87 87),Z1958,Z1958⟩,⟨(R u49 Z2921 49),(R Z6496 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3721,(R (R (R Z7670 u40 40) u92 92) u104 104),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3994 u26 26) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1059 86),(R Z4836 u72 72),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u108 (R Z2291 u106 106) 108),(R (R Z5660 u96 96) u120 120),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R u127 Z3164 127),(R (R Z6863 u40 40) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z375 u40 40),Z4166,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1400,(R Z5003 u96 96),Z1400,Z1400⟩,⟨(R u49 Z2518 49),Z5970,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3357,(R (R (R Z7121 u40 40) u94 94) u104 104),Z3357,Z3357⟩⟩,⟨⟨Z582,(R Z4415 u26 26),Z582,Z582⟩,⟨(R u100 Z1798 100),(R Z5174 u106 106),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2717 49),(R Z6196 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3589,(R (R Z7355 u40 40) u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z743 79),(R Z4652 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2001 u40 40),(R (R Z5521 u26 26) u96 96),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2968,Z6564,Z2968,Z2968⟩,⟨Z3762,(R (R (R Z7712 u40 40) u94 94) u104 104),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3831,Z7755,(R u1 Z18 1)⟩,⟨(R u15 Z765 15),(R Z4724 u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2109,(R Z5554 u26 26),Z2109,Z2109⟩,⟨(R u63 Z3031 63),(R (R Z6630 u40 40) u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4042 u72 72),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1259 u26 26),(R Z4894 u72 72),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2353,(R (R Z5733 u96 96) u106 106),Z2353,Z2353⟩,⟨(R u63 Z3237 63),(R (R Z6925 u40 40) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4327 u87 87) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1494 u94 94),(R Z5054 u120 120),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2544 49),(R Z6036 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3451,(R (R (R Z7227 u82 82) u92 92) u94 94),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z645 79),Z4478,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1896,(R (R Z5436 u87 87) u106 106),Z1896,Z1896⟩,⟨(R u126 Z2787 126),Z6288,(R u126 Z2787 126),(R u126 Z2787 126)⟩,⟨Z3644,(R (R Z7590 u40 40) u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z35,Z3875,(R (R Z7802 u40 40) u104 104),Z35⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R Z4761 u72 72) u106 106),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z2154,(R (R Z5578 u26 26) u120 120),Z2154,Z2154⟩,⟨Z3080,(R (R Z6652 u40 40) u104 104),Z3080,Z3080⟩⟩,⟨⟨Z251,Z4098,Z251,Z251⟩,⟨Z1287,(R (R Z4955 u87 87) u96 96),Z1287,Z1287⟩,⟨(R u126 Z2388 126),(R Z5800 u106 106),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u127 Z3260 127),(R (R Z6994 u40 40) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4358 u87 87) u120 120),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1629,(R Z5106 u26 26),Z1629,Z1629⟩,⟨(R u49 Z2597 49),Z6088,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3498,(R Z7254 u82 82),Z3498,Z3498⟩⟩,⟨⟨Z691,(R Z4519 u96 96),Z691,Z691⟩,⟨Z1932,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1932,Z1932⟩,⟨(R (R Z2855 u87 87) u120 120),(R (R Z6422 u40 40) u104 104),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3697,(R (R (R Z7645 u40 40) u92 92) u104 104),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3931 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z4817 u26 26) u72 72),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u108 Z2223 108),Z5623,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3124,(R Z6754 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z302 15),Z4140,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1361,(R Z4980 u96 96),Z1361,Z1361⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z5866 u120 120),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3320,(R (R Z7042 u82 82) u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4393 u26 26) u106 106),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1735 u36 36),(R (R Z5141 u96 96) u106 106),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2670 u20 20) u36 36),(R (R Z6143 u40 40) u104 104),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3543,(R Z7289 u82 82),Z3543,Z3543⟩⟩,⟨⟨(R Z720 u94 94),Z4600,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1968,(R (R Z5503 u87 87) u120 120),Z1968,Z1968⟩,⟨(R u49 Z2932 49),Z6536,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3735,(R Z7677 u92 92),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z141,(R Z4002 u72 72),Z141,Z141⟩,⟨(R u86 Z1112 86),(R Z4844 u72 72),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2317,Z5676,Z2317,Z2317⟩,⟨(R u126 Z3209 126),(R (R Z6868 u40 40) u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4174,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z5008 u96 96),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u113 Z2525 113),Z5994,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3378,(R (R Z7138 u40 40) u104 104),Z3378,Z3378⟩⟩,⟨⟨(R Z590 u44 44),(R Z4426 u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5187 u120 120),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u113 Z2731 113),(R (R (R Z6206 u40 40) u82 82) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3602,(R (R Z7416 u40 40) u104 104),Z3602,Z3602⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4664 u106 106) u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2019,(R Z5526 u26 26),Z2019,Z2019⟩,⟨(R Z2989 u26 26),Z6572,(R Z2989 u26 26),(R Z2989 u26 26)⟩,⟨Z3767,(R (R (R Z7717 u40 40) u94 94) u104 104),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3843,Z7766,(R u65 Z22 65)⟩,⟨(R u79 Z785 79),(R Z4739 u72 72),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z2130 u106 106),(R (R Z5559 u26 26) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3045 127),(R (R Z6638 u40 40) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z221 65),Z4070,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1264,(R (R Z4901 u72 72) u120 120),Z1264,Z1264⟩,⟨Z2361,(R Z5738 u96 96),Z2361,Z2361⟩,⟨(R u127 Z3248 127),(R (R Z6971 u92 92) u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z472,(R Z4337 u87 87),Z472,Z472⟩,⟨Z1503,(R (R Z5091 u87 87) u96 96),Z1503,Z1503⟩,⟨(R u49 Z2548 49),(R Z6054 u92 92),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3458,(R (R Z7232 u82 82) u92 92),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z656 79),(R Z4486 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1906,(R (R Z5443 u87 87) u96 96),Z1906,Z1906⟩,⟨(R u126 (R u86 Z2797 86) 126),Z6310,(R u126 (R u86 Z2797 86) 126),(R u126 (R u86 Z2797 86) 126)⟩,⟨Z3661,Z7608,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3883,(R (R Z7819 u40 40) u104 104),(R u1 Z39 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4766 u72 72),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z2158 u44 44),(R (R Z5584 u26 26) u120 120),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z3092 u44 44),Z6670,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z270 u22 22),Z4108,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z4963 u87 87) u120 120),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R Z2396 u106 106),(R Z5814 u120 120),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u63 Z3269 63),(R (R Z7009 u40 40) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z511 u106 106),(R Z4363 u87 87),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5111 u26 26),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2621 113),Z6096,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3505,(R (R (R Z7265 u40 40) u82 82) u104 104),Z3505,Z3505⟩⟩,⟨⟨Z695,(R Z4530 u96 96),Z695,Z695⟩,⟨Z1942,(R Z5479 u87 87),Z1942,Z1942⟩,⟨(R Z2881 u24 24),Z6438,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3704,(R Z7651 u92 92),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3950,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1023,(R (R Z4821 u26 26) u72 72),Z1023,Z1023⟩,⟨(R u108 Z2275 108),(R (R Z5635 u106 106) u120 120),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u63 Z3139 63),(R Z6826 u92 92),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4148 u96 96),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1381,Z4985,Z1381,Z1381⟩,⟨(R u108 Z2492 108),Z5915,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3326,(R Z7049 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z555 79),(R Z4401 u26 26),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1763 u106 106),(R Z5146 u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u100 (R u84 Z2683 84) 100),Z6162,(R u100 (R u84 Z2683 84) 100),(R u100 (R u84 Z2683 84) 100)⟩,⟨Z3559,(R Z7296 u94 94),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z726 15),(R Z4610 u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1972 u104 104),(R (R Z5510 u26 26) u96 96),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2946 113),(R (R Z6543 u40 40) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3745,(R (R (R Z7690 u40 40) u94 94) u104 104),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4014 u72 72),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1142,(R (R (R Z4852 u72 72) u96 96) u106 106),Z1142,Z1142⟩,⟨Z2328,(R (R Z5690 u106 106) u120 120),Z2328,Z2328⟩,⟨(R u126 Z3217 126),(R Z6884 u82 82),(R u126 Z3217 126),(R u126 Z3217 126)⟩⟩,⟨⟨(R u1 Z415 1),Z4182,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1455,(R Z5022 u106 106),Z1455,Z1455⟩,⟨(R u113 Z2529 113),(R (R Z6002 u40 40) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3395,(R (R Z7155 u40 40) u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u108 Z600 108),Z4440,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R (R Z5420 u26 26) u87 87) u96 96),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u113 Z2739 113),(R Z6220 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3616,(R Z7442 u94 94),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z751 79),Z4680,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2027 u104 104),(R Z5530 u26 26),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2995,Z6580,Z2995,Z2995⟩,⟨Z3793,(R Z7730 u94 94),Z3793,Z3793⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30315 ok30315)
