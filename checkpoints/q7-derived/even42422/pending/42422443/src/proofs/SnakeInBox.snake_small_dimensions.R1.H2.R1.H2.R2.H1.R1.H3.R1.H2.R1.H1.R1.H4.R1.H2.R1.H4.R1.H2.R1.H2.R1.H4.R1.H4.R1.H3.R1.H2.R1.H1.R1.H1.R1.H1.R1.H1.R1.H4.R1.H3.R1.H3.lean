import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s18063 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109956263641140) (lf 57349) (lf 57349)) (node (lf 3825541159) (lf 747674511205515276) (lf 3825541159) (lf 3825541159)) (lf 64327672045651) (lf 3359035)) (node (node (lf 5033517067) (lf 7896134315027861192776) (lf 5033517067) (lf 5033517067)) (node (lf 64325524332597) (lf 81371108769812) (lf 64325524332597) (lf 64325524332597)) (lf 139103322218653) (lf 3277173)) (node (node (lf 5570453523) (lf 122606687125542) (lf 5570453523) (lf 5570453523)) (node (lf 138551150084252) (lf 93465736970282) (lf 138551150084252) (lf 138551150084252)) (lf 7584194665) (lf 1008892084880637976)) (node (node (lf 85837127663781805736230924) (lf 14966227052) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 59929625468997) (lf 909830485801779260) (lf 59929625468997) (lf 59929625468997)) (lf 2105583) (lf 8265096193911231774748))) (node (node (node (lf 1089541) (lf 116560715481146) (lf 1089541) (lf 1089541)) (node (lf 12550774955) (lf 846753700323491852) (lf 12550774955) (lf 12550774955)) (lf 12617996332616565440534) (lf 3293515)) (node (node (lf 81000834017446539126980612) (lf 1008926169741606988) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1107986675685277862) (lf 9933062164) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 1827023) (lf 756690501989851164)) (node (node (lf 83418980732527781374738436) (lf 1004423675531460664) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 118211393167559) (lf 846777889579302968) (lf 118211393167559) (lf 118211393167559)) (lf 8121147507) (lf 138546787024920)) (node (node (lf 8117288054694580748428) (lf 6936741458422261956616) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 113813078204559) (lf 13556596804) (lf 113813078204559) (lf 113813078204559)) (lf 17249050849) (lf 109962437656616))) (node (node (node (lf 2617368583) (lf 14227767372) (lf 2617368583) (lf 2617368583)) (node (lf 103915460059277) (lf 114358605185036) (lf 103915460059277) (lf 103915460059277)) (lf 9224371956933029675162) (lf 3440987)) (node (node (lf 774704907479523460) (lf 1135026961187209306) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12416630952) (lf 7674692302657953431590) (lf 12416630952) (lf 12416630952)) (lf 7047274567) (lf 92368640737296)) (node (node (lf 12282159251) (lf 778308) (lf 12282159251) (lf 12282159251)) (node (lf 57729796874249) (lf 111063023042616) (lf 57729796874249) (lf 57729796874249)) (lf 140754200477880) (lf 116553870311448)) (node (node (lf 1269903) (lf 936823494653018120) (lf 1269903) (lf 1269903)) (node (lf 53331750395921) (lf 7785480260) (lf 53331750395921) (lf 53331750395921)) (lf 3178765) (lf 113261241024556))) (node (node (node (lf 79791760605864921497911300) (lf 14362214486) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1466419) (lf 97866467393556) (lf 1466419) (lf 1466419)) (lf 53332555767837) (lf 3309923)) (node (node (lf 82209907356971112272592904) (lf 76973062479884) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1126003273486450842) (lf 91267250585638) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 68726792478765) (lf 109960827043856)) (node (node (lf 10537361555) (lf 14093639762) (lf 10537361555) (lf 10537361555)) (node (lf 14631395466) (lf 990893080071340088) (lf 14631395466) (lf 14631395466)) (lf 68726792364093) (lf 117658213859356)) (node (node (lf 319523) (lf 945830696323792904) (lf 319523) (lf 319523)) (node (lf 1728595) (lf 114356994768976) (lf 1728595) (lf 1728595)) (lf 3359007) (lf 1135001672419770412)))) (node (node (node (node (lf 548869) (lf 138546787221556) (lf 548869) (lf 548869)) (node (lf 3825541129) (lf 765688909715030028) (lf 3825541129) (lf 3825541129)) (lf 64327135158293) (lf 3547567)) (node (node (lf 13624254603) (lf 8265105225299742343240) (lf 13624254603) (lf 13624254603)) (node (lf 93091568025198314593337364) (lf 111060607123476) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 9298167940976811344028) (lf 3449251)) (node (node (lf 14161191059) (lf 1004406082405629994) (lf 14161191059) (lf 14161191059)) (node (lf 581699) (lf 7674674294856513683506) (lf 581699) (lf 581699)) (lf 111225898279995991999184976) (lf 11274616856)) (node (node (lf 121508719730843) (lf 6789068426640514777096) (lf 121508719730843) (lf 121508719730843)) (node (lf 100344827939109294114947084) (lf 945859282820808764) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 2056415) (lf 8265123215508996046876))) (node (node (node (lf 1409392645) (lf 136351925076026) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 846753702739410956) (lf 1417261) (lf 1417261)) (lf 1108007568553951430) (lf 3359055)) (node (node (lf 86321394720907) (lf 1135030259721961548) (lf 86321394720907) (lf 86321394720907)) (node (lf 1515577) (lf 81371109064724) (lf 1515577) (lf 1515577)) (lf 106390194929471084095471648) (lf 7516815427)) (node (node (lf 117108525670533) (lf 1004411581171810364) (lf 117108525670533) (lf 117108525670533)) (node (lf 117661167575174) (lf 8117414170323392626744) (lf 117661167575174) (lf 117661167575174)) (lf 7986667575) (lf 102262098051096)) (node (node (lf 8117414157133615890572) (lf 801715507710803976) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1712209) (lf 114356189265988) (lf 1712209) (lf 1712209)) (lf 3187075) (lf 123156577386536))) (node (node (node (lf 11208302727) (lf 16643981388) (lf 11208302727) (lf 11208302727)) (node (lf 16040419495) (lf 9396092940) (lf 16040419495) (lf 16040419495)) (lf 53332555817045) (lf 3318163)) (node (node (lf 1187983) (lf 1004400582565707784) (lf 1187983) (lf 1187983)) (node (lf 16644513960) (lf 11140628518) (lf 16644513960) (lf 16644513960)) (lf 66528037642313) (lf 7379472327789397770256)) (node (node (lf 14429905047) (lf 1004413780866187334) (lf 14429905047) (lf 14429905047)) (node (lf 13490503816) (lf 909828287583830072) (lf 13490503816) (lf 13490503816)) (lf 17181909176) (lf 136347495825432)) (node (node (lf 1826959) (lf 74774039003144) (lf 1826959) (lf 1826959)) (node (lf 62128917192721) (lf 13288407110) (lf 62128917192721) (lf 62128917192721)) (lf 3457297) (lf 123156845821996))) (node (node (node (lf 110510650499207) (lf 15033303136) (lf 110510650499207) (lf 110510650499207)) (node (lf 102816619585683) (lf 828743702276407316) (lf 102816619585683) (lf 102816619585683)) (lf 68725718556749) (lf 3228009)) (node (node (lf 88520417976457) (lf 1004400583371014164) (lf 88520417976457) (lf 88520417976457)) (node (lf 33539064504349) (lf 828755796904312874) (lf 33539064504349) (lf 33539064504349)) (lf 68726792233005) (lf 123154966773776)) (node (node (lf 12550627475) (lf 122609640308818) (lf 12550627475) (lf 12550627475)) (node (lf 44535388921869) (lf 101162855235640) (lf 44535388921869) (lf 44535388921869)) (lf 141304224522429) (lf 136349911810076)) (node (node (lf 1417385) (lf 74774039298056) (lf 1417385) (lf 1417385)) (node (lf 102158438020455122562727954) (lf 14093811794) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 3227943) (lf 12482723892)))) (node (node (node (node (lf 77978150488493595035746308) (lf 109963377180726) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416524455) (lf 828739301813977100) (lf 12416524455) (lf 12416524455)) (lf 64327135043605) (lf 3260741)) (node (node (lf 13624369291) (lf 1008916275210747976) (lf 13624369291) (lf 13624369291)) (node (lf 93696104730989123407757334) (lf 936830093333495828) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1826911) (lf 3375485)) (node (node (lf 14161240211) (lf 1004406082942500914) (lf 14161240211) (lf 14161240211)) (node (lf 97926090784102505085681668) (lf 828760195756130354) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 68727329415221) (lf 11543085080)) (node (node (lf 103914654638221) (lf 7748299118475156291592) (lf 103914654638221) (lf 103914654638221)) (node (lf 44535523106831) (lf 990895279363031100) (lf 44535523106831) (lf 44535523106831)) (lf 1153058960071049438) (lf 1134992876326748188))) (node (node (node (lf 10000343173) (lf 1008908578629353530) (lf 10000343173) (lf 10000343173)) (node (lf 59927477723179) (lf 9395798028) (lf 59927477723179) (lf 59927477723179)) (lf 51133398278219) (lf 3211601)) (node (node (lf 95117487743109) (lf 9150566961834990714964) (lf 95117487743109) (lf 95117487743109)) (node (lf 31339772715033) (lf 93469628776486) (lf 31339772715033) (lf 31339772715033)) (lf 1153045214564941984) (lf 79168327057424)) (node (node (lf 116558232961156) (lf 1004423675799896124) (lf 116558232961156) (lf 116558232961156)) (node (lf 57729259987013) (lf 909828284765208632) (lf 57729259987013) (lf 57729259987013)) (lf 2039929) (lf 14227767320)) (node (node (lf 221207) (lf 846751501300236296) (lf 221207) (lf 221207)) (node (lf 44535523155985) (lf 115455700910148) (lf 44535523155985) (lf 44535523155985)) (lf 3318163) (lf 92366493548584))) (node (node (node (lf 11208417415) (lf 13825343566) (lf 11208417415) (lf 11208417415)) (node (lf 15973302438) (lf 76973062553612) (lf 15973302438) (lf 15973302438)) (lf 51133398294605) (lf 3473761)) (node (node (lf 1171591) (lf 74774039224328) (lf 1171591) (lf 1171591)) (node (lf 94905178124558541550600218) (lf 936839988938145830) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 13282196226605860044840) (lf 9150359758868735950864)) (node (node (lf 10330428900450345598996) (lf 1004418179181199434) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 58829979623499) (lf 936849884811231288) (lf 58829979623499) (lf 58829979623499)) (lf 8255135803) (lf 900805692213329948)) (node (node (lf 2214830097) (lf 108860778528776) (lf 2214830097) (lf 2214830097)) (node (lf 114912858284177) (lf 13556842570) (lf 114912858284177) (lf 114912858284177)) (lf 3375385) (lf 7822320301741961707564))) (node (node (node (lf 756683911430455428) (lf 16912449648) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 12483715218) (lf 846758101054357524) (lf 12483715218) (lf 12483715218)) (lf 123709890978005) (lf 3244397)) (node (node (lf 720655664502898824) (lf 945837291984273428) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 68723570810909) (lf 7674692304856976687146) (lf 68723570810909) (lf 68723570810909)) (lf 13429788191944845393964) (lf 79172354015248)) (node (node (lf 14698373275) (lf 1826920) (lf 14698373275) (lf 14698373275)) (node (lf 59929625469003) (lf 12617023548) (lf 59929625469003) (lf 59929625469003)) (lf 139104999932092) (lf 7896107269240841109532)) (node (node (lf 10847144904496058220550) (lf 666609715228344332) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 120410953375891) (lf 14764834908) (lf 120410953375891) (lf 120410953375891)) (lf 3244331) (lf 13825065012)))) (node (node (node (node (lf 1138823) (lf 136351656640566) (lf 1138823) (lf 1138823)) (node (lf 101166412513416) (lf 8117396131735627300876) (lf 101166412513416) (lf 101166412513416)) (lf 120960574963860) (lf 3211591)) (node (node (lf 42333143965709) (lf 981901273039798348) (lf 42333143965709) (lf 42333143965709)) (node (lf 135802102669479) (lf 945837292588253204) (lf 135802102669479) (lf 135802102669479)) (lf 778319) (lf 3539325)) (node (node (lf 29139004497941) (lf 122607492825138) (lf 29139004497941) (lf 29139004497941)) (node (lf 1630279) (lf 97863783186482) (lf 1630279) (lf 1630279)) (lf 13724936103172250681428) (lf 5100699672)) (node (node (lf 121506572181645) (lf 666607519426314248) (lf 121506572181645) (lf 121506572181645)) (node (lf 131405666967755) (lf 936857579513495620) (lf 131405666967755) (lf 131405666967755)) (lf 8658034801) (lf 819747494782468136))) (node (node (node (lf 1220741) (lf 13422690376) (lf 1220741) (lf 1220741)) (node (lf 7315234829) (lf 7674755338759085572108) (lf 7315234829) (lf 7315234829)) (lf 121510733439131) (lf 3359063)) (node (node (lf 702640716170477700) (lf 9298276022413756923988) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 66524279119913) (lf 101166210285606) (lf 66524279119913) (lf 66524279119913)) (lf 942187) (lf 702640710196887568)) (node (node (lf 3691192343) (lf 122608163913788) (lf 3691192343) (lf 3691192343)) (node (lf 57729259986953) (lf 101162049634360) (lf 57729259986953) (lf 57729259986953)) (lf 13872496543863466164280) (lf 16643981336)) (node (node (lf 1319067) (lf 846751503984590856) (lf 1319067) (lf 1319067)) (node (lf 53331750412305) (lf 884804) (lf 53331750412305) (lf 53331750412305)) (lf 3178761) (lf 100067101294636))) (node (node (node (lf 22541666230281) (lf 123159530176596) (lf 22541666230281) (lf 22541666230281)) (node (lf 7583670313) (lf 747678909252026388) (lf 7583670313) (lf 7583670313)) (lf 51133398229021) (lf 3162467)) (node (node (lf 1140957193) (lf 1004406080392364044) (lf 1140957193) (lf 1140957193)) (node (lf 138001394393259) (lf 11140956198) (lf 138001394393259) (lf 138001394393259)) (lf 7315742795) (lf 954842291477315600)) (node (node (lf 1269787) (lf 122609103372362) (lf 1269787) (lf 1269787)) (node (lf 99740291233316286277107722) (lf 120958627840056) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 2072701) (lf 109961632350236)) (node (node (lf 6509830161) (lf 909801898767892488) (lf 6509830161) (lf 6509830161)) (node (lf 1008921229322158224) (lf 111058459918410) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3391773) (lf 1135001672419475500))) (node (node (node (lf 1138699) (lf 963880277192048712) (lf 1138699) (lf 1138699)) (node (lf 33538661834773) (lf 945837291111743508) (lf 33538661834773) (lf 33538661834773)) (lf 121510733455517) (lf 3457393)) (node (node (lf 1204243) (lf 1004423673115541524) (lf 1204243) (lf 1204243)) (node (lf 139100905906333) (lf 909820590197129258) (lf 139100905906333) (lf 139100905906333)) (lf 7584211023) (lf 85765396856856)) (node (node (lf 85837127537679366701088780) (lf 1826932) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 59928820162629) (lf 103361878196284) (lf 59928820162629) (lf 59928820162629)) (lf 974959) (lf 1008892084881031196)) (node (node (lf 100616656707719) (lf 666609717912698892) (lf 100616656707719) (lf 100616656707719)) (node (lf 119860996235410) (lf 950380) (lf 119860996235410) (lf 119860996235410)) (lf 3162419) (lf 15033172020))))) (node (node (node (node (node (lf 90117) (lf 954873077803057204) (lf 90117) (lf 90117)) (node (lf 2751782921) (lf 6789167508031340363788) (lf 2751782921) (lf 2751782921)) (lf 51132995624981) (lf 3506491)) (node (node (lf 9597722763) (lf 8265069196502723313736) (lf 9597722763) (lf 9597722763)) (node (lf 64325255864341) (lf 81371645640724) (lf 64325255864341) (lf 64325255864341)) (lf 139103053717661) (lf 3309941)) (node (node (lf 10134659219) (lf 1004413778718703654) (lf 10134659219) (lf 10134659219)) (node (lf 516155) (lf 93466273841194) (lf 516155) (lf 516155)) (lf 7584194641) (lf 85769423388696)) (node (node (lf 86322065875085) (lf 6789032397843495747592) (lf 86322065875085) (lf 86322065875085)) (node (lf 51132458639373) (lf 909830486070214716) (lf 51132458639373) (lf 51132458639373)) (lf 2105567) (lf 9150539909450900865052))) (node (node (node (lf 872488965) (lf 117660227125306) (lf 872488965) (lf 872488965)) (node (lf 11611234443) (lf 7305757406889440149516) (lf 11611234443) (lf 11611234443)) (lf 12618104422856248672278) (lf 3375437)) (node (node (lf 81000834017453136398098442) (lf 119854284357708) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1107986675685277846) (lf 990873288862040084) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 1843297) (lf 426019)) (node (node (lf 83418980840614172431630340) (lf 122607895412792) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 117661570236615) (lf 7453331383668640809016) (lf 117661570236615) (lf 117661570236615)) (lf 8121147495) (lf 12214255640)) (node (node (lf 8117414157133615939732) (lf 93467615510536) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8781650092566125297806) (lf 990902974870536260) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 17249018081) (lf 11274911784))) (node (node (node (lf 4765048839) (lf 14630469708) (lf 4765048839) (lf 4765048839)) (node (lf 12684992653) (lf 936825695286984716) (lf 12684992653) (lf 12684992653)) (lf 9224371956933029609626) (lf 3473755)) (node (node (lf 5301739535) (lf 1135030259722092640) (lf 5301739535) (lf 5301739535)) (node (lf 16644513974) (lf 103365233573926) (lf 16644513974) (lf 16644513974)) (lf 7047274535) (lf 756683909751963664)) (node (node (lf 14429642899) (lf 1826884) (lf 14429642899) (lf 14429642899)) (node (lf 12101532530700077023300) (lf 8117477220718175928376) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 140754200477880) (lf 7516815384)) (node (node (lf 1826971) (lf 945830694041976840) (lf 1826971) (lf 1826971)) (node (lf 62127843418129) (lf 7785513028) (lf 62127843418129) (lf 62127843418129)) (lf 3244301) (lf 116559775957036))) (node (node (node (lf 79791760605869319544422404) (lf 123159932829786) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 32439284441139) (lf 6936804515414115024916) (lf 32439284441139) (lf 32439284441139)) (lf 68725987057741) (lf 3342691)) (node (node (lf 79724190736521) (lf 122604942622732) (lf 79724190736521) (lf 79724190736521)) (node (lf 1126003273486385306) (lf 91267250618406) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 68727060930637) (lf 9664299024)) (node (node (lf 10537361547) (lf 14966997074) (lf 10537361547) (lf 10537361547)) (node (lf 119860593516682) (lf 990893080339775544) (lf 119860593516682) (lf 119860593516682)) (lf 114852675792889672658288700) (lf 119857237147676)) (node (node (lf 352291) (lf 9127657480) (lf 352291) (lf 352291)) (node (lf 50033618231379) (lf 114356994801744) (lf 50033618231379) (lf 50033618231379)) (lf 3522847) (lf 9298276000423524368428)))) (node (node (node (node (lf 90119) (lf 1008922871206674484) (lf 90119) (lf 90119)) (node (lf 7046897705) (lf 6789203536828359393292) (lf 7046897705) (lf 7046897705)) (lf 64327672045637) (lf 3178821)) (node (node (lf 11476787339) (lf 963880278936961096) (lf 11476787339) (lf 11476787339)) (node (lf 11363716799950966136852) (lf 8117477200926966628372) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 1135030266232520860) (lf 3506553)) (node (node (lf 12013723795) (lf 1004413778987139114) (lf 12013723795) (lf 12013723795)) (node (lf 614467) (lf 101167015591986) (lf 614467) (lf 614467)) (lf 7852679251) (lf 92364077334552)) (node (node (lf 88521223348365) (lf 6936642379230459625480) (lf 88521223348365) (lf 88521223348365)) (node (lf 100344827939109294114897932) (lf 12617318460) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 2023663) (lf 9298140883638609985564))) (node (node (node (lf 4630618117) (lf 138550948364346) (lf 4630618117) (lf 4630618117)) (node (lf 4094009387) (lf 846753703007846412) (lf 4094009387) (lf 4094009387)) (lf 1108007568553951382) (lf 3440975)) (node (node (lf 95117487743115) (lf 138546787516492) (lf 95117487743115) (lf 95117487743115)) (node (lf 31339772813353) (lf 81371645935636) (lf 31339772813353) (lf 31339772813353)) (lf 12987084341976450596896) (lf 138546787221539)) (node (node (lf 85771907383428) (lf 1004413780195098684) (lf 85771907383428) (lf 85771907383428)) (node (lf 117661570228358) (lf 846777891995222072) (lf 117661570228358) (lf 117661570228358)) (lf 16712130775) (lf 13422362648)) (node (node (lf 270363) (lf 6936804508817045258248) (lf 270363) (lf 270363)) (node (lf 44535523156041) (lf 114356457701444) (lf 44535523156041) (lf 44535523156041)) (lf 3219847) (lf 11275206696))) (node (node (node (lf 13355786375) (lf 16912449612) (lf 13355786375) (lf 13355786375)) (node (lf 16040419471) (lf 9396125708) (lf 16040419471) (lf 16040419471)) (lf 53332555817037) (lf 3375457)) (node (node (lf 13892722831) (lf 1004406080123928584) (lf 13892722831) (lf 13892722831)) (node (lf 1531963) (lf 91266713419814) (lf 1531963) (lf 1531963)) (lf 66528037642281) (lf 774698305845559312)) (node (node (lf 963870385950048390) (lf 13288333382) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 13960290440) (lf 114361557975096) (lf 13960290440) (lf 13960290440)) (lf 2056315) (lf 92369446043676)) (node (node (lf 999887088542466190) (lf 74774575874056) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 101553901350691461298487368) (lf 13288439878) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 3277077) (lf 11543642156))) (node (node (node (lf 92918464454789) (lf 136354475212896) (lf 92918464454789) (lf 92918464454789)) (node (lf 102266796662930) (lf 828743702544842772) (lf 102266796662930) (lf 102266796662930)) (lf 51132995575837) (lf 3309929)) (node (node (lf 114908697043081) (lf 1004411578487455764) (lf 114908697043081) (lf 114908697043081)) (node (lf 68723570860085) (lf 828755797172748330) (lf 68723570860085) (lf 68723570860085)) (lf 13429788193594314408012) (lf 9664593936)) (node (node (lf 14698111123) (lf 14764728412) (lf 14698111123) (lf 14698111123)) (node (lf 51132458688581) (lf 101162855268408) (lf 51132458688581) (lf 51132458688581)) (lf 140754468946140) (lf 138548935098396)) (node (node (lf 1384581) (lf 74774576168968) (lf 1384581) (lf 1384581)) (node (lf 120410953392339) (lf 990907374527807570) (lf 120410953392339) (lf 120410953392339)) (lf 3309863) (lf 102262098051124)))) (node (node (node (node (lf 1106053) (lf 12214435894) (lf 1106053) (lf 1106053)) (node (lf 11342766217) (lf 7453313345080875483148) (lf 11342766217) (lf 11342766217)) (lf 121510330785941) (lf 3293509)) (node (node (lf 13624500363) (lf 1117002666804641864) (lf 13624500363) (lf 13624500363)) (node (lf 101717107957927) (lf 936830093601931284) (lf 101717107957927) (lf 101717107957927)) (lf 794719) (lf 3391869)) (node (node (lf 14161436819) (lf 1004418177570586674) (lf 14161436819) (lf 14161436819)) (node (lf 11953832472922519257092) (lf 103366038880306) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 68727597867061) (lf 102258474123288)) (node (node (lf 121506840682637) (lf 8117233999950018412552) (lf 121506840682637) (lf 121506840682637)) (node (lf 100949364644900102929465358) (lf 103361341620284) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2105473) (lf 94569274638376))) (node (node (node (lf 1122437) (lf 13422395464) (lf 1122437) (lf 1122437)) (node (lf 59926403964941) (lf 990868890010025996) (lf 59926403964941) (lf 59926403964941)) (lf 104576584825608357357961242) (lf 3162451)) (node (node (lf 95118293082253) (lf 1008922872280514644) (lf 95118293082253) (lf 95118293082253)) (node (lf 66524279136297) (lf 765703203097755686) (lf 66524279136297) (lf 66524279136297)) (lf 1153045214564843680) (lf 9663873040)) (node (node (lf 954848892909928580) (lf 103361341284412) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 40136939708425) (lf 936849882932084792) (lf 40136939708425) (lf 40136939708425)) (lf 70926621122665) (lf 14630469656)) (node (node (lf 221199) (lf 7674692286165279014920) (lf 221199) (lf 221199)) (node (lf 53331750412361) (lf 115456506216516) (lf 53331750412361) (lf 53331750412361)) (lf 3326211) (lf 1134999473396514856))) (node (node (node (lf 13355901063) (lf 136353267253326) (lf 13355901063) (lf 13355901063)) (node (lf 15973302414) (lf 76973599424524) (lf 15973302414) (lf 15973302414)) (lf 68725718605909) (lf 3490145)) (node (node (lf 1695887) (lf 122604674252808) (lf 1695887) (lf 1695887)) (node (lf 103916399648939) (lf 936839989206581286) (lf 103916399648939) (lf 103916399648939)) (lf 13282160193960348811304) (lf 9297933711458680799248)) (node (node (lf 10330428896601853558792) (lf 13556768842) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 99740291233317385855918146) (lf 936849885348102200) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 16980599003) (lf 85767007666204)) (node (node (lf 6509830173) (lf 891787499989942280) (lf 6509830173) (lf 6509830173)) (node (lf 123709085573265) (lf 13556875338) (lf 123709085573265) (lf 123709085573265)) (lf 3424537) (lf 900814490990870572))) (node (node (node (lf 900799099506311300) (lf 138555109113976) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 102266796662930) (lf 846758101591228436) (lf 102266796662930) (lf 102266796662930)) (lf 139103322218715) (lf 3309933)) (node (node (lf 936828446616682632) (lf 1004418175557320724) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 103916399599773) (lf 846770195413827626) (lf 103916399599773) (lf 103916399599773)) (lf 13429788193594314162220) (lf 954842293356625936)) (node (node (lf 8043618171440365453450) (lf 884831) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 51132458688525) (lf 990895278289092668) (lf 51132458688525) (lf 51132458688525)) (lf 140754468700348) (lf 900805694897848348)) (node (node (lf 88859811120682653817520134) (lf 7453151215494289850380) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 119861130461395) (lf 14764900444) (lf 119861130461395) (lf 119861130461395)) (lf 3309867) (lf 14227767348)))) (node (node (node (node (lf 1204359) (lf 1116992771199991862) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 828739304229896204) (lf 1400875) (lf 1400875)) (lf 14765695124) (lf 3342663)) (node (node (lf 42334217805837) (lf 1008922871206674508) (lf 42334217805837) (lf 42334217805837)) (node (lf 135802102669463) (lf 945837293393559572) (lf 135802102669463) (lf 135802102669463)) (lf 1843423) (lf 3383707)) (node (node (lf 46731190542357) (lf 12348547128) (lf 46731190542357) (lf 46731190542357)) (node (lf 98531217821735768226848834) (lf 909824988512075826) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 13724918087124272185396) (lf 116553870114840)) (node (node (lf 121508719730837) (lf 6936723444023752441864) (lf 121508719730837) (lf 121508719730837)) (node (lf 114912858300559) (lf 13288128580) (lf 114912858300559) (lf 114912858300559)) (lf 8658034785) (lf 11274715176))) (node (node (node (lf 1105927) (lf 136352864600136) (lf 1105927) (lf 1105927)) (node (lf 59927477723149) (lf 111060070252556) (lf 59927477723149) (lf 59927477723149)) (lf 138003542139083) (lf 3424599)) (node (node (lf 774698310208405636) (lf 8265123247394833252438) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 66524279119897) (lf 828753598149492774) (lf 66524279119897) (lf 66524279119897)) (lf 942147) (lf 85771570872336)) (node (node (lf 5838675991) (lf 122608834625604) (lf 5838675991) (lf 5838675991)) (node (lf 57729796874309) (lf 101162318069816) (lf 57729796874309) (lf 57729796874309)) (lf 13872528070710259417144) (lf 109956263641112)) (node (node (lf 1319063) (lf 846751504521461768) (lf 1319063) (lf 1319063)) (node (lf 53331750395977) (lf 950340) (lf 53331750395977) (lf 53331750395977)) (lf 3211529) (lf 837764093791649836))) (node (node (node (lf 40133852274697) (lf 14227996756) (lf 40133852274697) (lf 40133852274697)) (node (lf 7583670289) (lf 765693307761541140) (lf 7583670289) (lf 7583670289)) (lf 68725718605853) (lf 3195235)) (node (node (lf 44531361882121) (lf 9396019212) (lf 44531361882121) (lf 44531361882121)) (node (lf 138001260109995) (lf 11141021734) (lf 138001260109995) (lf 138001260109995)) (lf 7315742763) (lf 79172353818640)) (node (node (lf 3959660571) (lf 122609103437898) (lf 3959660571) (lf 3959660571)) (node (lf 14631420107) (lf 12348883000) (lf 14631420107) (lf 14631420107)) (lf 68727329366109) (lf 10469605404)) (node (node (lf 10805813393) (lf 114358336749576) (lf 10805813393) (lf 10805813393)) (node (lf 114912791167120) (lf 13959495760) (lf 114912791167120) (lf 114912791167120)) (lf 3440925) (lf 954857686519414828))) (node (node (node (lf 2885787659) (lf 1008916274136842312) (lf 2885787659) (lf 2885787659)) (node (lf 64325524299827) (lf 9932668948) (lf 64325524299827) (lf 64325524299827)) (lf 139103053766813) (lf 3482023)) (node (node (lf 3422724115) (lf 81371108990996) (lf 3422724115) (lf 3422724115)) (node (lf 103916332482716) (lf 936842187961401386) (lf 103916332482716) (lf 103916332482716)) (lf 1958095) (lf 10469212184)) (node (node (lf 85837127663781805736280084) (lf 120953527591004) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 44535388872717) (lf 891816087560699964) (lf 44535388872717) (lf 44535388872717)) (lf 115457138689183988937637950) (lf 85769423781916)) (node (node (lf 12282290311) (lf 6789149493632830849036) (lf 12282290311) (lf 12282290311)) (node (lf 119861130453138) (lf 120953527664732) (lf 119861130453138) (lf 119861130453138)) (lf 3424565) (lf 917556))))) (node (node (node (node (node (lf 155653) (lf 116553870311476) (lf 155653) (lf 155653)) (node (lf 7046766631) (lf 6936741460621285212172) (lf 7046766631) (lf 7046766631)) (lf 64327135158341) (lf 3522875)) (node (node (lf 10403029131) (lf 927851481917931592) (lf 10403029131) (lf 10403029131)) (node (lf 64325524299797) (lf 108861583835156) (lf 64325524299797) (lf 64325524299797)) (lf 1135030266232520916) (lf 3252619)) (node (node (lf 10403094675) (lf 14966636582) (lf 10403094675) (lf 10403094675)) (node (lf 516151) (lf 93466273873962) (lf 516151) (lf 516151)) (lf 8657969257) (lf 1116978477548142616)) (node (node (lf 103914386186381) (lf 6936606350433440595976) (lf 103914386186381) (lf 103914386186381)) (node (lf 59928551661581) (lf 936852083566051388) (lf 59928551661581) (lf 59928551661581)) (lf 2056439) (lf 9298113862040845713436))) (node (node (node (lf 1409359877) (lf 123157785346106) (lf 1409359877) (lf 1409359877)) (node (lf 12550758539) (lf 7453331359479384997900) (lf 12550758539) (lf 12550758539)) (lf 12618104422856248573974) (lf 3391821)) (node (node (lf 81000834017453136196747268) (lf 1135026961187029068) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1107986675685179542) (lf 990873289130475540) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 12986944728738600452128) (lf 548916)) (node (node (lf 83418980840616371454885892) (lf 122607895478328) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 963883583378350214) (lf 7748479288848530505784) (lf 963883583378350214) (lf 963883583378350214)) (lf 8121147479) (lf 100063074762776)) (node (node (lf 8117414157133615939724) (lf 765686710691774472) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8781650092566125265038) (lf 111057922768964) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 141304157634784) (lf 116559507521576))) (node (node (node (lf 9597689991) (lf 15033172044) (lf 9597689991) (lf 9597689991)) (node (lf 103365704237196) (lf 936825695555420172) (lf 103365704237196) (lf 103365704237196)) (lf 9224371956382669815962) (lf 3490139)) (node (node (lf 9731956875) (lf 1135043453861691504) (lf 9731956875) (lf 9731956875)) (node (lf 136351858475176) (lf 846767996390572070) (lf 136351858475176) (lf 136351858475176)) (lf 7986798663) (lf 774698304234946576)) (node (node (lf 12282159239) (lf 14966161476) (lf 12282159239) (lf 12282159239)) (node (lf 114912455614601) (lf 909828286778523704) (lf 114912455614601) (lf 114912455614601)) (lf 16712122552) (lf 1008922871206674456)) (node (node (lf 1237135) (lf 9127362568) (lf 1237135) (lf 1237135)) (node (lf 62128917192777) (lf 114362497499206) (lf 62128917192777) (lf 62128917192777)) (lf 3293453) (lf 117659287601196))) (node (node (node (lf 79791760605869320014209028) (lf 14630649946) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 92487031301390908245950482) (lf 7674674278363839266836) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 53332555702301) (lf 3178857)) (node (node (lf 114908697059469) (lf 122604942688268) (lf 114908697059469) (lf 114908697059469)) (node (lf 1126002723126591642) (lf 801734199408476202) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 68727060930605) (lf 113259361976336)) (node (node (lf 12550643867) (lf 115455969452114) (lf 12550643867) (lf 12550643867)) (node (lf 44535388921925) (lf 990893080876646456) (lf 44535388921925) (lf 44535388921925)) (lf 114852675792889672121417788) (lf 123155772080156)) (node (node (lf 417827) (lf 9127690248) (lf 417827) (lf 417827)) (node (lf 102158438020456222141603906) (lf 120960372670546) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 3162407) (lf 12214255668)))) (node (node (node (node (lf 155655) (lf 117655261069364) (lf 155655) (lf 155655)) (node (lf 7046766601) (lf 801717706734059532) (lf 7046766601) (lf 7046766601)) (lf 51132995510293) (lf 3195205)) (node (node (lf 13624270987) (lf 9150548940839411433544) (lf 13624270987) (lf 13624270987)) (node (lf 1499191) (lf 909808495837659156) (lf 1499191) (lf 1499191)) (lf 1135028616763703452) (lf 3187075)) (node (node (lf 14161207443) (lf 14966669354) (lf 14161207443) (lf 14161207443)) (node (lf 680003) (lf 8117396152626348228658) (lf 680003) (lf 680003)) (lf 7852679219) (lf 92366493253656)) (node (node (lf 103914654638229) (lf 666607516205088776) (lf 103914654638229) (lf 103914654638229)) (node (lf 1695823) (lf 12617351228) (lf 1695823) (lf 1695823)) (lf 2023647) (lf 1008892085954936860))) (node (node (node (lf 4630683653) (lf 900822185156345914) (lf 4630683653) (lf 4630683653)) (node (lf 3020251149) (lf 909804095509397516) (lf 3020251149) (lf 3020251149)) (lf 1108007568553853078) (lf 3457359)) (node (node (lf 95118293049483) (lf 1008919573745631310) (lf 95118293049483) (lf 95118293049483)) (node (lf 31339772813337) (lf 81371645968404) (lf 31339772813337) (lf 31339772813337)) (lf 141302345474257) (lf 116555749425187)) (node (node (lf 954848892909928580) (lf 1004418178241675324) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1646665) (lf 846777892263657528) (lf 1646665) (lf 1646665)) (lf 16712130743) (lf 622616)) (node (node (lf 270359) (lf 101164197019656) (lf 270359) (lf 270359)) (node (lf 53331750412365) (lf 14093533252) (lf 53331750412365) (lf 53331750412365)) (lf 3252619) (lf 136350717116456))) (node (node (node (lf 11208351879) (lf 116562057658446) (lf 11208351879) (lf 11208351879)) (node (lf 16040386703) (lf 9396191244) (lf 16040386703) (lf 16040386703)) (lf 68725987057755) (lf 3408225)) (node (node (lf 1171595) (lf 9127583752) (lf 1171595) (lf 1171595)) (node (lf 33539064487979) (lf 909818391442309158) (lf 33539064487979) (lf 33539064487979)) (lf 62129453998121) (lf 8264916043329066860560)) (node (node (lf 31337759285257) (lf 14966898758) (lf 31337759285257) (lf 31337759285257)) (node (lf 1663051) (lf 8117504242315940200504) (lf 1663051) (lf 1663051)) (lf 8389615707) (lf 94568469331996)) (node (node (lf 1318945) (lf 7453376393276635529224) (lf 1318945) (lf 1318945)) (node (lf 101553901283135817486237712) (lf 936859780415881290) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3293461) (lf 136350985551916))) (node (node (node (lf 110510650499205) (lf 138553498501216) (lf 110510650499205) (lf 110510650499205)) (node (lf 12483739827) (lf 828743703081713684) (lf 12483739827) (lf 12483739827)) (lf 68725718556701) (lf 3178861)) (node (node (lf 114909770817677) (lf 909808494965243924) (lf 114909770817677) (lf 114909770817677)) (node (lf 68723570860061) (lf 846770192997908522) (lf 68723570860061) (lf 68723570860061)) (lf 13429788193594314407980) (lf 136349106503696)) (node (node (lf 12550627467) (lf 14967079004) (lf 12550627467) (lf 12550627467)) (node (lf 59928551710789) (lf 909830483788464188) (lf 59928551710789) (lf 59928551710789)) (lf 140754468946108) (lf 900805692481929244)) (node (node (lf 11544100996) (lf 74774576201736) (lf 11544100996) (lf 11544100996)) (node (lf 118211795902611) (lf 115455969525842) (lf 118211795902611) (lf 118211795902611)) (lf 3162411) (lf 13422362676)))) (node (node (node (node (lf 1138821) (lf 116560447045686) (lf 1138821) (lf 1138821)) (node (lf 101716168335497) (lf 7674674273965792755724) (lf 101716168335497) (lf 101716168335497)) (lf 14765695186) (lf 3342661)) (node (node (lf 7453250302387237781643) (lf 1008919572671742028) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101717107957911) (lf 115458653700116) (lf 101717107957911) (lf 101717107957911)) (lf 778331) (lf 3416479)) (node (node (lf 7748434236364146507923) (lf 14966734898) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11953868501719538221060) (lf 846774593728774194) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 66528305913909) (lf 426008)) (node (node (lf 121508719763613) (lf 666607518621007880) (lf 121508719763613) (lf 121508719763613)) (node (lf 100949364644900102929432590) (lf 103361878491196) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 8658067569) (lf 7379472340983537303592))) (node (node (node (lf 10000375941) (lf 116561655005256) (lf 10000375941) (lf 10000375941)) (node (lf 4094009357) (lf 76973062258700) (lf 4094009357) (lf 4094009357)) (lf 104576584825608357357895706) (lf 3195219)) (node (node (lf 95118293049477) (lf 9150593983432754987092) (lf 95118293049477) (lf 95118293049477)) (node (lf 66524279136281) (lf 765703203366191142) (lf 66524279136281) (lf 66524279136281)) (lf 876647) (lf 954842291477086224)) (node (node (lf 116558702747780) (lf 103361341546556) (lf 116558702747780) (lf 116558702747780)) (node (lf 57729796874311) (lf 12348588088) (lf 57729796874311) (lf 57729796874311)) (lf 66528306077753) (lf 15033171992)) (node (node (lf 188431) (lf 103363220307976) (lf 188431) (lf 188431)) (node (lf 62127843434569) (lf 14764703812) (lf 62127843434569) (lf 62127843434569)) (lf 3449251) (lf 11543150636))) (node (node (node (lf 13356032135) (lf 117661971955796) (lf 13356032135) (lf 13356032135)) (node (lf 15973269646) (lf 76973599457292) (lf 15973269646) (lf 15973269646)) (lf 51133398294557) (lf 3514795)) (node (node (lf 1187857) (lf 1004384090159480844) (lf 1187857) (lf 1187857)) (node (lf 138001394393267) (lf 115459861659686) (lf 138001394393267) (lf 138001394393267)) (lf 13282196222757367775272) (lf 819734300642934800)) (node (node (lf 10330428900450345598984) (lf 14966931530) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 99739700883462732043010058) (lf 115461069619256) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16980598971) (lf 1008892084880834588)) (node (node (lf 2214797329) (lf 111059801817096) (lf 2214797329) (lf 2214797329)) (node (lf 123709085524113) (lf 990902975944425546) (lf 123709085524113) (lf 123709085524113)) (lf 3490073) (lf 1008900880974053420))) (node (node (node (lf 7379454313395251101828) (lf 927851479636213832) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 31339638579221) (lf 891794094777991188) (lf 31339638579221) (lf 31339638579221)) (lf 123709890977949) (lf 3342701)) (node (node (lf 936836693155233932) (lf 9932890132) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 139100906021037) (lf 846770195682263082) (lf 139100906021037) (lf 139100906021037)) (lf 1957999) (lf 1116971880479064080)) (node (node (lf 1286173) (lf 1826924) (lf 1286173) (lf 1286173)) (node (lf 59928551710733) (lf 103361072889916) (lf 59928551710733) (lf 59928551710733)) (lf 1056887) (lf 954848888547278876)) (node (node (lf 12282306727) (lf 81373255860236) (lf 12282306727) (lf 12282306727)) (node (lf 981902380739747986) (lf 884840) (lf 981902380739747986) (lf 981902380739747986)) (lf 3211569) (lf 14362001460)))) (node (node (node (node (lf 1204363) (lf 109963645616186) (lf 1204363) (lf 1204363)) (node (lf 10994736873683535806474) (lf 828739304498331660) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 1761367) (lf 3424585)) (node (node (lf 80999653353768227677749252) (lf 116555749425228) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 135801968418983) (lf 9932963860) (lf 135801968418983) (lf 135801968418983)) (lf 1827035) (lf 3506559)) (node (node (lf 46732801155093) (lf 12348809272) (lf 46732801155093) (lf 46732801155093)) (node (lf 98530627489893313900199942) (lf 936846586276347954) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 13724936101522781667380) (lf 123151745187864)) (node (node (lf 121508719730829) (lf 91268592222216) (lf 121508719730829) (lf 121508719730829)) (node (lf 131405666967751) (lf 108858631045188) (lf 131405666967751) (lf 131405666967751)) (lf 8657969249) (lf 100066832859176))) (node (node (node (lf 2617319431) (lf 138551887888456) (lf 2617319431) (lf 2617319431)) (node (lf 12684992683) (lf 8117477196528920117260) (lf 12684992683) (lf 12684992683)) (lf 121510733373595) (lf 3359067)) (node (node (lf 774704907479523466) (lf 1135024762163953750) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 66524279021593) (lf 846767993974652966) (lf 66524279021593) (lf 66524279021593)) (lf 942115) (lf 7822122127965194256400)) (node (node (lf 5838659603) (lf 122609103093828) (lf 5838659603) (lf 5838659603)) (node (lf 44535120437257) (lf 101162854940728) (lf 44535120437257) (lf 44535120437257)) (lf 13872528070710125199416) (lf 954873077803057176)) (node (node (lf 1319055) (lf 891787497708224520) (lf 1319055) (lf 1319055)) (node (lf 62127843418185) (lf 120953527566404) (lf 62127843418185) (lf 62127843418185)) (lf 3293449) (lf 109962706092076))) (node (node (node (lf 40134926082057) (lf 136353669906516) (lf 40134926082057) (lf 40134926082057)) (node (lf 7583637521) (lf 6789203541226405904404) (lf 7583637521) (lf 7583637521)) (lf 53332555767885) (lf 3228003)) (node (node (lf 5435957261) (lf 14966423564) (lf 5435957261) (lf 5435957261)) (node (lf 846779546229620890) (lf 990883184735125542) (lf 846779546229620890) (lf 846779546229620890)) (lf 7181262891) (lf 100065222246416)) (node (node (lf 6107144219) (lf 13959422032) (lf 6107144219) (lf 6107144219)) (node (lf 119860593516682) (lf 12348915768) (lf 119860593516682) (lf 119860593516682)) (lf 68727329366077) (lf 113260167282716)) (node (node (lf 15100813469) (lf 936823496263729160) (lf 15100813469) (lf 15100813469)) (node (lf 123159329751184) (lf 13959528528) (lf 123159329751184) (lf 123159329751184)) (lf 3490077) (lf 9150539918246993887276))) (node (node (node (lf 5033271307) (lf 109958679593032) (lf 5033271307) (lf 5033271307)) (node (lf 64324987412501) (lf 990873288056537108) (lf 64324987412501) (lf 64324987412501)) (lf 139103322218709) (lf 3506545)) (node (node (lf 5570207763) (lf 122605479493652) (lf 5570207763) (lf 5570207763)) (node (lf 138551150198956) (lf 936842188229836842) (lf 138551150198956) (lf 138551150198956)) (lf 7584211053) (lf 900805692213133336)) (node (node (lf 85837127663781805736280076) (lf 122610311331932) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 59929625501773) (lf 7674755365147364638780) (lf 59929625501773) (lf 59929625501773)) (lf 2105595) (lf 1134992876326453276)) (node (node (lf 100066833784966) (lf 6936723446222775697420) (lf 100066833784966) (lf 100066833784966)) (node (lf 1744981) (lf 120954064568412) (lf 1744981) (lf 1744981)) (lf 3424567) (lf 16643981364))))) (node (node (node (node (node (lf 286725) (lf 7516815412) (lf 286725) (lf 286725)) (node (lf 57727112241161) (lf 765688909446594572) (lf 57727112241161) (lf 57727112241161)) (lf 46734814781461) (lf 3350935)) (node (node (lf 11476770955) (lf 8043744296414825070664) (lf 11476770955) (lf 11476770955)) (node (lf 11363464596172608782356) (lf 891794097059708948) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1008927827197329564) (lf 3424633)) (node (node (lf 12013707411) (lf 122606687518758) (lf 12013707411) (lf 12013707411)) (node (lf 565315) (lf 6936804531906789441586) (lf 565315) (lf 565315)) (lf 7584161873) (lf 92362466721816)) (node (node (lf 121506572230797) (lf 630578721870413832) (lf 121506572230797) (lf 121506572230797)) (node (lf 59929625468941) (lf 936852083834486844) (lf 59929625468941) (lf 59929625468941)) (lf 2056431) (lf 963856089681149980))) (node (node (node (lf 4630585349) (lf 12483166266) (lf 4630585349) (lf 4630585349)) (node (lf 102266125508746) (lf 7674692288364302270476) (lf 102266125508746) (lf 102266125508746)) (lf 118211661586583) (lf 3490125)) (node (node (lf 81000834017453136398098436) (lf 123152819290188) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1107986125593821334) (lf 990873289667346452) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 12987084341976450695200) (lf 7516815395)) (node (node (lf 117108525670547) (lf 122608163520572) (lf 117108525670547) (lf 117108525670547)) (node (lf 113263121064070) (lf 103366441533496) (lf 113263121064070) (lf 113263121064070)) (lf 8121147447) (lf 12482723864)) (node (node (lf 8117414155484147122316) (lf 6936777487219280986120) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8781650092016033906830) (lf 13959299140) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 3162371) (lf 119858042454056))) (node (node (node (lf 10134560903) (lf 917580) (lf 10134560903) (lf 10134560903)) (node (lf 11476983951) (lf 120955675049996) (lf 11476983951) (lf 11476983951)) (lf 1810525) (lf 3539291)) (node (node (lf 9731956871) (lf 1826879) (lf 9731956871) (lf 9731956871)) (node (lf 136351858475176) (lf 846767996659007526) (lf 136351858475176) (lf 136351858475176)) (lf 62129454243913) (lf 94567664025616)) (node (node (lf 14429642887) (lf 14966227012) (lf 14429642887) (lf 14429642887)) (node (lf 13960290502) (lf 909828287046959160) (lf 13960290502) (lf 13960290502)) (lf 140754200477880) (lf 1117009263874179096)) (node (node (lf 1826967) (lf 74773770567688) (lf 1826967) (lf 1826967)) (node (lf 53331750363153) (lf 936857581124190278) (lf 53331750363153) (lf 53331750363153)) (lf 3326221) (lf 119858310889516))) (node (node (node (lf 92918464454791) (lf 136354072559706) (lf 92918464454791) (lf 92918464454791)) (node (lf 92487031319405306755432466) (lf 101165002326036) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 68725987057693) (lf 3211625)) (node (node (lf 114908697059465) (lf 1004393986301149204) (lf 114908697059465) (lf 114908697059465)) (node (lf 1548349) (lf 101166478721066) (lf 1548349) (lf 1548349)) (lf 62129722466349) (lf 116557896908816)) (node (node (lf 14698127515) (lf 122609640243282) (lf 14698127515) (lf 14698127515)) (node (lf 59928820162635) (lf 101162318364728) (lf 59928820162635) (lf 59928820162635)) (lf 139105067049149) (lf 10469900316)) (node (node (lf 11611218053) (lf 990866691792273416) (lf 11611218053) (lf 11611218053)) (node (lf 102158438002440724053245970) (lf 14093713490) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 3211559) (lf 100063074762804)))) (node (node (node (node (lf 155659) (lf 123152819290164) (lf 155659) (lf 155659)) (node (lf 57728185999369) (lf 6936804511016068513804) (lf 57728185999369) (lf 57728185999369)) (lf 64327672045589) (lf 3227973)) (node (node (lf 11476885643) (lf 981894677446475848) (lf 11476885643) (lf 11476885643)) (node (lf 93696104730989123407855638) (lf 114359142055956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1135030266232471708) (lf 3219847)) (node (node (lf 12013756563) (lf 122606955954218) (lf 12013756563) (lf 12013756563)) (node (lf 11953868503918762827842) (lf 828760195219259442) (lf 11953868503918762827842) (lf 11953868503918762827842)) (lf 8255332403) (lf 1134999473395925016)) (node (node (lf 121506840682645) (lf 7305577260705321746440) (lf 121506840682645) (lf 121506840682645)) (node (lf 44535523139655) (lf 12617416764) (lf 44535523139655) (lf 44535523139655)) (lf 1958111) (lf 9298167905236374257692))) (node (node (node (lf 9463472261) (lf 7822320309438543102010) (lf 9463472261) (lf 9463472261)) (node (lf 7315234859) (lf 936825693676273676) (lf 7315234859) (lf 7315234859)) (lf 1794139) (lf 3178833)) (node (node (lf 86321394720901) (lf 8265123246295321624660) (lf 86321394720901) (lf 86321394720901)) (node (lf 66524279136309) (lf 6936741474914936373286) (lf 66524279136309) (lf 66524279136309)) (lf 123709890896033) (lf 702640708586242064)) (node (node (lf 116558702747794) (lf 14966816828) (lf 116558702747794) (lf 116558702747794)) (node (lf 44535120453701) (lf 846777892800528440) (lf 44535120453701) (lf 44535120453701)) (lf 16577650871) (lf 13825064984)) (node (node (lf 270351) (lf 828737105475076104) (lf 270351) (lf 270351)) (node (lf 62127843434573) (lf 990907372917112900) (lf 62127843434573) (lf 62127843434573)) (lf 3285391) (lf 138549740404776))) (node (node (node (lf 13355835527) (lf 123159127523406) (lf 13355835527) (lf 13355835527)) (node (lf 11409866894) (lf 990868891083964428) (lf 11409866894) (lf 11409866894)) (lf 53332555816989) (lf 3440993)) (node (node (lf 13892706443) (lf 14966390792) (lf 13892706443) (lf 13892706443)) (node (lf 94905178124558541550665754) (lf 114360350015526) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 13282196226605860044872) (lf 774698308261478416)) (node (node (lf 10330320810210796666888) (lf 108858899685446) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 50033081294923) (lf 936849884542795832) (lf 50033081294923) (lf 50033081294923)) (lf 8389615675) (lf 10469408796)) (node (node (lf 2214830105) (lf 7674737322161552801800) (lf 2214830105) (lf 2214830105)) (node (lf 123709085573321) (lf 120959835799626) (lf 123709085573321) (lf 123709085573321)) (lf 3326229) (lf 138550008840236))) (node (node (node (lf 110512261177481) (lf 16643981424) (lf 110512261177481) (lf 110512261177481)) (node (lf 12215279762) (lf 103364025614356) (lf 12215279762) (lf 12215279762)) (lf 68725718491165) (lf 3195245)) (node (node (lf 114909770817673) (lf 1004413777510744084) (lf 114909770817673) (lf 114909770817673)) (node (lf 68723570810925) (lf 7453331375972059414570) (lf 68723570810925) (lf 68723570810925)) (lf 13429734148749316948012) (lf 138548129792016)) (node (node (lf 14698111115) (lf 852063) (lf 14698111115) (lf 14698111115)) (node (lf 42336231399437) (lf 936852081955340348) (lf 42336231399437) (lf 42336231399437)) (lf 1153060609606779068) (lf 7822320292945868685340)) (node (node (lf 1368103) (lf 6789068428839538032652) (lf 1368103) (lf 1368103)) (node (lf 120410819158163) (lf 115456506396754) (lf 120410819158163) (lf 120410819158163)) (lf 3195179) (lf 622644)))) (node (node (node (node (lf 1204357) (lf 12214730806) (lf 1204357) (lf 1204357)) (node (lf 12416524425) (lf 101164465455116) (lf 12416524425) (lf 12416524425)) (lf 14295908500) (lf 3162439)) (node (node (lf 1155085) (lf 113257214492748) (lf 1155085) (lf 1155085)) (node (lf 101717107859607) (lf 8117513229723985657876) (lf 101717107859607) (lf 101717107859607)) (lf 778327) (lf 3506557)) (node (node (lf 1220629) (lf 122607492759602) (lf 1220629) (lf 1220629)) (node (lf 11953868503918561476612) (lf 846774594265645106) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 68727329169461) (lf 109955995041816)) (node (node (lf 103914386137229) (lf 666607518889443336) (lf 103914386137229) (lf 103914386137229)) (node (lf 114912858300615) (lf 103361878523964) (lf 114912858300615) (lf 114912858300615)) (lf 8658067553) (lf 774711502401011752))) (node (node (node (lf 1155205) (lf 123158724870216) (lf 1155205) (lf 1155205)) (node (lf 7315365933) (lf 891789699281633292) (lf 7315365933) (lf 7315365933)) (lf 121510733439179) (lf 3277139)) (node (node (lf 6346382602072256233604) (lf 9298167936022699835476) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 31339638497305) (lf 801732000385220646) (lf 31339638497305) (lf 31339638497305)) (lf 942183) (lf 79172353589264)) (node (node (lf 1237015) (lf 122608163848252) (lf 1237015) (lf 1237015)) (node (lf 44535120453641) (lf 990893079265837112) (lf 44535120453641) (lf 44535120453641)) (lf 13872528070710259515448) (lf 917528)) (node (node (lf 86441664369572614215221262) (lf 846751503716155400) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 62128917192783) (lf 852036) (lf 62128917192783) (lf 62128917192783)) (lf 3383707) (lf 94565516607532))) (node (node (node (lf 1122313) (lf 119860995244116) (lf 1122313) (lf 1122313)) (node (lf 3020234769) (lf 91269397528596) (lf 3020234769) (lf 3020234769)) (lf 68725718605901) (lf 3539297)) (node (node (lf 44531361898505) (lf 1004400582834143244) (lf 44531361898505) (lf 44531361898505)) (node (lf 103916399583387) (lf 11140923430) (lf 103916399583387) (lf 103916399583387)) (lf 13282196226605859799080) (lf 9664102416)) (node (node (lf 10330428900450345582600) (lf 111057922941002) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 99740291179273090748661770) (lf 945857083797553208) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16846119099) (lf 102265050841116)) (node (node (lf 6509830169) (lf 909801898499457032) (lf 6509830169) (lf 6509830169)) (node (lf 123159329751240) (lf 111057923014730) (lf 123159329751240) (lf 123159329751240)) (lf 3375389) (lf 94565516804140))) (node (node (node (lf 900812293645844612) (lf 954873077803089992) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 64325255864371) (lf 909808493555908628) (lf 64325255864371) (lf 64325255864371)) (lf 139103053766869) (lf 3285391)) (node (node (lf 936836693155233928) (lf 14966489108) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 139100906021021) (lf 93465736675370) (lf 139100906021021) (lf 139100906021021)) (lf 7584211047) (lf 1134986279256981520)) (node (node (lf 33537050976269) (lf 950367) (lf 33537050976269) (lf 33537050976269)) (node (lf 51132727140421) (lf 103361341325372) (lf 51132727140421) (lf 51132727140421)) (lf 1007727) (lf 981870486714155036)) (node (node (lf 11342766215) (lf 8117234002149041668108) (lf 11342766215) (lf 11342766215)) (node (lf 117661972979858) (lf 950376) (lf 117661972979858) (lf 117661972979858)) (lf 3244337) (lf 14630469684)))) (node (node (node (node (lf 80273610948740) (lf 12482871354) (lf 80273610948740) (lf 80273610948740)) (node (lf 90068884532266470469812234) (lf 828739305035202572) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 47834326425623) (lf 3162443)) (node (node (lf 81000833945388945089052676) (lf 1135023662652096588) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 828762948696850582) (lf 9932996628) (lf 828762948696850582) (lf 828762948696850582)) (lf 1827031) (lf 3539327)) (node (node (lf 46732801187861) (lf 14966784056) (lf 46732801187861) (lf 46732801187861)) (node (lf 98531217785703672605851654) (lf 11946328114) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 13724936103172250435636) (lf 7516618776)) (node (node (lf 6936696433977169445004) (lf 747672312182259720) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 114912858267791) (lf 936859778536783940) (lf 114912858267791) (lf 114912858267791)) (lf 17249050873) (lf 102265856147496))) (node (node (node (lf 4764803079) (lf 13825065036) (lf 4764803079) (lf 4764803079)) (node (lf 11611234445) (lf 909804097791148044) (lf 11611234445) (lf 11611234445)) (lf 120410684874907) (lf 3391835)) (node (node (lf 774704907278172292) (lf 9298167939321234718810) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 136901614297257) (lf 7453331373773036159014) (lf 136901614297257) (lf 136901614297257)) (lf 13060808272824844697634) (lf 702640714223419408)) (node (node (lf 5838921751) (lf 122609640030276) (lf 5838921751) (lf 5838921751)) (node (lf 57729259970569) (lf 108863999754296) (lf 57729259970569) (lf 57729259970569)) (lf 17181909238) (lf 109958679560216)) (node (node (lf 1826977) (lf 909801896486141960) (lf 1826977) (lf 1826977)) (node (lf 62128917192781) (lf 120954064437316) (lf 62128917192781) (lf 62128917192781)) (lf 3326217) (lf 11543347244))) (node (node (node (lf 79791760533807327459983364) (lf 138552693194836) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1369155862324903952) (lf 6936777493816350752788) (lf 1369155862324903952) (lf 1369155862324903952)) (lf 68725987057749) (lf 3260771)) (node (node (lf 5435957257) (lf 1004423672578670604) (lf 5435957257) (lf 5435957257)) (node (lf 1126003273486450858) (lf 91266713714726) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 62129722712141) (lf 102264245534736)) (node (node (lf 6107389979) (lf 14966980688) (lf 6107389979) (lf 6107389979)) (node (lf 13826089098) (lf 12348981304) (lf 13826089098) (lf 13826089098)) (lf 68727329235005) (lf 116558702215196)) (node (node (lf 15100813457) (lf 936823496532164616) (lf 15100813457) (lf 15100813457)) (node (lf 1008921229322158224) (lf 114356457898064) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3522845) (lf 1008900882047959084))) (node (node (node (lf 2885804043) (lf 1135017065582264392) (lf 2885804043) (lf 2885804043)) (node (lf 33538930286613) (lf 81370840334356) (lf 33538930286613) (lf 33538930286613)) (lf 123709890928797) (lf 3228021)) (node (node (lf 5570256915) (lf 122605479559188) (lf 5570256915) (lf 5570256915)) (node (lf 138551150198940) (lf 945849387216158762) (lf 138551150198940) (lf 138551150198940)) (lf 62129722695761) (lf 85767007469592)) (node (node (lf 85837127663780156267462668) (lf 122610311397468) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 59928820162573) (lf 8117477222917199183932) (lf 59928820162573) (lf 59928820162573)) (lf 2105591) (lf 8043735265026314502172)) (node (node (lf 1384489) (lf 747674510937079820) (lf 1384489) (lf 1384489)) (node (lf 51132995625029) (lf 7785513064) (lf 51132995625029) (lf 51132995625029)) (lf 3522871) (lf 16912449588))))))
set_option maxRecDepth 524288 in
private def p18063 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x38c280822901f22cd41838b5d0462285c121823f164e2b9c2ae84db09da19b433885a90b5a17e4319860f000a0db41c08b4116b20d84217843716aa101428583e8800b0c1c61e8c5d14ce00140838b0a846308a41c2802b18ba183c2d6867109e613bc2ae84db164e08f457340e3830a00cc00f8b5d166a2d7c0718a17070a00ac11884b501aa317430685ab03da17d40ff823904bd31761838c3d062e299c202810916a9316e26d823309dd12d659a802b16ba0e1407c830700662d7c25a8a67020e04245858b550a1a101418b860b0c1a16a42d586330cce0f9c20e85cb065a0cc4337c329167d12d659a8b5d070a0c1c0198b5f187a18342d586670b5e318c25a45af806607b2118c50116b9038e0198b5d166a038c59382310b5e316c2808b5d16be157433784f298b72c9c11b8b5c8cdf00cc3378c3f8b56199c2e5c4b503d916be1bc8c60846306140198b35065a0cec61f8b4a81c70614019801f01f22cd41838b5d16be247c62d823114ce00b42088c5d02ea05840ce8b59070230f430686110b5616bc33385cb024a09f40f68b0b03fe084c0858ab90396130c28080e309a6318e196807298bb00cc05f44b583fe084c26984c3157108c662d81971852038c05b41858026006c0c28b5d04622c9c59a802b005a285c5338243032e02dc60a81ec8463012455c820516be00ec0248ab900962cfc260801b030a12d45738b350056285c6318331002608c42d4866509a613fc63042318462136c00181e10bca17b42fc81f3043e001414682cb04e62c2a25ac18500922ae40258b3f008e01140098b5f123e2cd45ae8331005600b450b8a67047e12d405b81830316072a0c2c0491572012c59f8047008a004c5af891f166a0cc45ae818515ce317450b823f044e31945938c670396059461884b581aa081425a4c67802603a405d4c65808e01140098c5b05ae072a62ec18515ce012455c8b3516ba012c59f833109820c2401d801b070a0c4c30585a90c2e0c7c1c6823916ba0e140f08b5f0f2a13641af8b408f2b0c4c30585a90cb22d7425f8c5d0a1a15745858427164d06160248ab9166a2d740258b3f06620784260830900762d7c26d818504521e54631c22909b607841218b270aba140410284ed03e2307c3364185966a2d7426d804b167e0cc4184801316be061459382310aba31741c28379142e31865a58c5f81d602ea62ec31309e230d630786858d0a19c20c2c04915722cd45ae84db00962cfc19881e1061208bc0c28795942e0e1403d8313186a182a0c2c0491572011c022801b0026247c62d81cb030a02dc60a8069040a1e5262dc19101d202da62cc26f1615315e28084d2819f0cb40674c5586da0e14629cb410112285a628c38d072e2cfc260803f063d31365ac843716a9310613081e50a1a12fc26084c3167e2ae402a832b188207f4625c52f02920a8a620c213135a036411c80a0884f0b4c138418f84662d72067c0cf189a2d02067cb5b031e033c30585a90c3e0c1c03c801906622cfc193838d06ae13645ae418f8056009c50b89ad1882312a067cb5f060e0c5c1fe8c3d081610145338b5916aa314400e83f902de0fdc00c8015123e0c9c21380cf0396063c0994c4d989a314659f833116b5313e5aa843707f1313600c8327072e312e5a5833b16b5025603c8b3516b62d7418384db012a285c0448b41189a0c4c30585a90c3e312a626c33b067e2d2c62089ac873f187c346860a812b2d6c59a8019189e0cec1988b4b167e0c9c1cb8019002a2d6c59a8c4f06762d2c1988b3f064e0e7c04b830716be086c00e8b41189a0c5c61e809507fa299c0b18132989f2d7426d8b35060e2d6c189860f0b5a19c46214c4d8c1616a430f807909ba312e1ab838d18920f6c5a54c4980320e341c78327167d311e1fc8b54988b1364621c50109dd310600c8015187f03ac039412d860e30f4533801d002a0c3c189840b00562d6450b8199025930f60168411062d30ee20480fd024930e62978149085517860e981b7094e178434d864a986f10bc21b8b55061a142c07e83e8986b16a42f6821c9867175432a868a826b06f40dd82550b160a92097c135002e04ba618c087016d12ce24d84b2985f0a5c02881fc985b30a40954c2b89b20dc4278466981260d7a2fbcb2d04222b1a25ac501046e157412f85f50bee16ac2d6866f0cd213b425a84d29853041408181ca984f08440f64c21984217921d1c4fb0745300e27d8254874f128427d83a68ae7060c0c580ad0396040c60145718ae215f42b94c038172007c0c1818b1805309625083a298471a3430f42cd8b52185a000c0070002130c0f84005800e001413d82cc98431a3433246378d1a17b2310c5af0c6d1866260831e8be716ac33342cd859a143413345ef8b5618622d8c5f30b6218822f3c5e70d1e17ba60fc68d0bc917c634285f08b9319ec2e441438286051c00f4c1d828a050400f4c1b80aa07f260cc6010d361a4260bc10704dd3056033806b003d304e11182529823304415d82af0e45304640c82ad0e71303e11c822d15e93036283850316cd302e6058b47070a2cc2605c37506de2cea604c38516d9301e0de81c103492746198833f13a130162818507172522561e283b51129220e1de83bf075e220a601c0510395300601a8132948f291c525838317e1291e1c28381148d) (ReplayFast.packedGroup 6 0x30de0848132981f093c06880c900e12fae01683148bfb1a242fe4bcd84420b725dfc51b177b0c542f28682976303ec09145cd8b9a1a0a5d7c04900aa0d22126c591049a072a5cfc05506552d6e06880cd003d0c56183831496b311f42584b3f84ae09643754a95952a10242028a7a952b2a542088bac94af2b242088a56961710245d74ab9882210245d8465783a6195c0bd85df8c12177a255c4930955293e32786878d121a1a430c49303a6118425342b385661c2415a879c85670af4159872287c7216c43083e310c92906024803100e128f65538bbf080e2faa51cc57f0b0a15aa091c307005a048c2e78314945b28b439c4a3391fe25a42038946945f00cc0248070945b1eb41588818941304241fc4a05803601c24ffc01f044a05b417149e9809207f24d6c22105bd09960f28264933f04241fb491d8aaa0b8248dc4c1007e135403185bd8cd619242de48a38aaa0b8a43cc093044d21de0ed80b301e91e563ca8a05045e28aa3cac23704562822338c235181d0c4618383108ccf199c5db83391735199e19f83331791194e329866714660db452746678ca6199c1b58a348cdf0cfc18a466786e2194e51f8a3d070228b231ccc110c721f9415a87fc8c73304438a461f807204aa30cc5850afa151a30bc8a3115611344534613841a080c4ff45f9933e08144f445f58b2a158a1b9c37306de2ef22f6c02b062d179632486128b9b19242e645d1806e07b22e7c6150b97181c2e745c3823e05ea2ddc0c901e916de249859d079212a22b9c0b3015a15cc026801e8b6b128424f832a8b5b077c06045ab8d1a17e22d4c11307f50a3e182828e820304043064549804e0c4a2a2c04f01a60caa276c2931835135e5d38385148112f6044835c8977127c0a1801f02c2072a25bc493095205e425ac64d08f31a542ec40c1819203da05ec0bd002a03021d1c08906bd0b2e1d18bab05962e7a1d1c3a306de0db452243a3979a0e1451c435782ba10d2165c37506da28ba11dc4a101a60e8a118c08906c103ce06480f2843f195432941a9806a30a400f41a78aa2057c167418f893611fc2584185822609ba09ec1a7037206a2096c27d082203ec09241018d1e16ea002c00516b503fe01a812a81af16a42f2800c819f0f54259400d83c2130c103803d03e1001600289ad041a003204ac5490afe1512006cb5d16be00144d68b35067e02540068b4106da136418583130c1a16ac333860f0b5a19c428084d709d6144c4034095804e2cd2006c00d060e2cd2006cb35012a00341b0405f8c721a6c2e8400d801a2d645af8101012a00144d6833f019e182c2d4861706be31445a5834b06ee21dc20a841b07c210fc1f5811710f2017c01d803f0cdd017e0028b5f012a26b419f80cf0c1616a430b8c5106960e3430685ab0b76186459f805f065204ec02a8063040e2ae202fc005135a247c48e8b3f08420ca41d0863900a601542db81cb157217440e6820702a2018a006cb5f0202025400289ad067e033c30685ab0b76182c2d486330c2e246c48e812d085e10dc61b8b550a160fa41f2800d027a03fc1af8c5116960d2c02f837916b9017e223887708f211dc238876d10fe21ec0e98597094e178432780d70b6a017c2e98150825b02541b041018822102c2028a6716b22d540848100819f0c542058405189a0d8204ac005135a2d7c00e8089142e008c59a8307067e02540968315030a04045ac409596ba183c2d685c30c1616a432c86170bda00144d68b35067e0c1c0448a170046024c573818f03c601e400e8b5f18aa136c04a821f16962c2c6288c40812b008c1bf80db0141001659a8b5f012a12ec00282cb16b2102c0c280cf061e182c2d485ed0462285c043823b15cd08c604a84bb16be0b2c5ac840b000a0614067830f0c1616a42f68231168208ec0498ae685972d7c04a850b16aa12ec25c8005003a0b2c5a080930112040421b8ae7142e0fec0c7802b083a0d5c5a5837b06760c3c5ae860f09fe16b433884ee86af2d7c2858b55086e12ec25b835b071a0e5c59f8331062a0c6c166860a85970b2c1b68b5c859700141188a17010e2b9c5af80cf025a182c2d485ed04772d7c04a850d161612f425c800500f200745ae822f043d08c65af80950a1a2c2c25e84bb097212dc0028079003a0dbc067812d16ba182c2d485ed04622b9c119821f843e0b2c138423180561e54213823b164d06161c1836b18a504061fe8405189d02565ae800500f22d7c59a830718aa033c096860b0c1e16a42d686590202170c3388b41012602245738a1703c6136c0158233014212fc27780d5098213fc04a8b3f068a2d2a096c307061e0ff40964101820213640028b3518aa0c1c03c801d00322d7c30f865906ae0e3412f8b3f09820cc425f818503c608c45738b270aba021c278823b142d097e1a283268463078c0f28ae7084e2c2a080c4d9000a2cd462a830700f22d7c5a5833b09fe06142778229046216a430f810106ae0d1c6244231800a005433285ca82032d7c26c84ff000a2cd462a833b030a13bc114830700f2007400c80150c3e18cc1ac8357085e0e34195810107f20ff41878c3f0c19040620e8b35060e247c5aa8c39080a0f9c0808c58830b0c1c03c801d0cda19c42d485ad0c3e183c1ac830f085e0ff42028c4681c7020410e4005830a2d7c0198b5d003e)) (q (ReplayFast.packedGroup 6 0x112c3c543eb87d610a22dbca471769152e231846508ba1e12234c59b0857075c63343ef82ca072a1c5c16505c50a3e27d80d3074904fe09f828e831b063461443898aa2313a144c1651239098e06881fb04a907ce1f5842a836700f40f940e181c221bc424825b0f9a06cc22b886702ce098c179822118e9098e070886f0366111c424846310d611a442e845710ce0e2c40c825b0f9a09743d684e30ffa20a4136826305120b0c31c8b0685130b0c14442d189f6327a144c82902ce111c3fe8289103209b41318639161d06ce070886f04b61f3442484e3078616540d9816505e6088463d82e30d12025c2a5855710a61594433834f0d2e189c1c441b381c221bc42484e30b2a20a42a785650cee1a5c348886b0c0e18040d9886708ea2e44070886f1092138c414854f0cee21ac2ca85650d2e181c34886010366219c23a82d105861ff41c5885d0a2e2ff21c5c3ef09610b46070886f1092138c414854f0cee21ac2ca85650d2e181c34886010366219c23a816704b61f3412e87ad0ffa0a2440c826304da30445864289994e090464941b382be0b44630821b195903863fe88490dda21bc3b483c309c60264237859503a2177c414825b01c21f34110868910a6030c27c869910ce155c0b882e5030a11141a68389072618a431140e19092038443584e30132165423781d10bbe20a412e825b0f5a1f3411081f519261a24128824f0552214c2c381c1019a1ce434c82e506be046443382610886060423885db10ba17ec28b828881c3138c04c859508de07442ef88290786096c2db86770d3a1f34325864d0ca215dc0d9862908f218942e486630a1203840c0838b04ba009c08c85ed04420e54656c68910a532ae08c81cf02f517762ee817a933f1614297899f088132a60188072994f324c11e81a4994b093c1128c1c84d309a45ad4ca38c5a19422ffc149085915ee2ff857a9893165c6244ca196b6095264fc0d304a90a3e294828e991b0f1c6464c9d847621e434443ef8b0215f42bf825d04b61eb43e681f504a2095411081c1038a110415383ef04e1326e00d812a9933145c08f8aa68c0715fc2c08c948bbb177430145df82b6153c2ef817c992f00d405b456388ce158a32cc5f30cb1324e0fa8251049e162c6494c9583ea0954649c1c505491a26069868899230284647c5c70c2932361568c68991717cc3064c89971e29bc2088b709903070407b40cf83be1684067486183a6046c6408860990f041c098463b8c76193a31fc63f0c9932162c38a2c8d3f07ec134801e82c7168434f416182c2058c60a44bb815e12ea635c15b18d5320e0b08163003d31ae1768c6a8347058409381a2990330fc0ab4c7f86320e5263ec5c70ce931ee63881bd02ca2f34638819f020e00e45ad4c7182ca31c263cc02b014931de1108a2d0382228a63ac55705c531ce2338597060931c61108a2d18df161c1714c6d82b631ae2a782d098d3076402d8c67895630fc0aa46778b3a19dc2db4c65844e093a631c473096131862a8834f0869317660e82a498b3155c2224c55816202ac00f4c53819228b611082528d33138c2ca846f02ba15341a78565145a10d22efc5650bbe1a62628c15f0aa20b42627c15f08690a7e134829e989b032443b4c498cee0c125acc167088528b630386968d3b074c34e491b8192094a34fc48103b91a762db84b502f91a6e04480be8d2b169c305469383be12c2347c3d50d1b077c25941dd83ba12c2344c4fb04a51a06314839480eb032403a467b8486174233cc6210c2119de2b286610c9916ce2f285b28cdf006403844bf8cbe12fa32ac321085919262cb8467094d1916066824e8c13004c00d81328ae700d42b945e1892617822f6c339123512de0e984b68a93126c5ac437386ea0dca254c3850bd90d5e013866e85670acc516431b860e1522071c4dd01c50c2624a8356825b00b4096421d83c60872182c49309510a46184831a84cf0c1414841f383c207ca0f8c1e103e107960f2826686270c1c189430f860e0c3a18bc307062d0f9e18683e6863b0c2418e431f86120c7a1f2c30d07c910d624a8434872712641c941b78c1206da302c6090c0917fe30485fe8bbb19542ee46278caa189a303c6550c89175632a85d48023181c00845c78c0e171a2dfc6070b7d171632485c48cc719ec33c462d8cf618b22fdc6890bf518ee344863a8c3b1a2430e46618d2a1a4a31fc6950c7d189634a86248c7b1a6c31e46298d3618a2300c69b0c01197e33b86808c631a3c31845e38d1a178a2d3c68d0b4d18ce34686328af71a7c2bd465d8d3a15ea25fc65f097d196e32e84be8cb3196c25f45e38cb212fa2ecc663097d16ce33084be836f178c0db40118b6600422d3c5a70021158e0e984930952193434a85d902b605ec349854f0ac6192c167c69b0c0209f418182ce85a30c0c1684433892a10ca211c4970845108624b8420884b125c212439589320e5244ac3bd11290d56185835486b30c2c1ac435386160d4a1f4c30d07d1129e24984a6894b124c2524c47842627a2517c213145d16de0ec85b6987b0c1c61e418f83ba063a12fc04b04bd069e18181a6984f00e461343a589420e92216c49f085910ae24f842a8853127c21444b1893612c2222c49d0889110624e8440888712742214c39893e30e2620c151187f193c2e9c6890ba5) (ReplayFast.packedGroup 6 0x89a440c5810b0e15aa3b9c59f0a7d1dc60e9817a82fb074c0be45378b3614da356c95b19a6243a355c50d04c919d61988bea8ce712f44aa465b87ae257a32cc21700ed189e11086268c37101c4b14617928610444bc45e1804a2c322e6c40719a9048e01683150c1616ac07d826504ce048a2dcc21513d115be60f85b88863078c11580e2883f163c0e48254872316fc30d430b87fe0dac65d413391ee001e09988e712c604cc185841f000e0e4220fc199006e16242c1849b093a10c4245856d048602fc00c85b48723127c25083231299001e2c681330b0614fc1858199088e25c418c843109a2001c20f897912ea15bc4af839109fe14cc449456f893612841eb439192ea231c4b8849b093a12844af84ff0ee62214448888f02ba0e442f04007800e126c24f849d094222343b88881110e22242cd815d0b9a12da268c331128510c60cc8347069203ac1f1cc9f0c3d0c2e00388dc826716242c1856b0266001c185856f07c610c4268456f91be238c2ad88e489d708f412944d1930225fc2b08938886310c42ad855f11c60f8c49b443191be25f42ae893107c7090c0cb830087b309bc172430b8266001c4b883e307b20c2c4be850110e10f662c781c9093a230428088e3047e094a185c3d90a02238c3028c8f06150f6624d849d07b10f8e2c189710b1a0f8c2a084310a022604491853510e510c6218849b093a23041ecc3d9118510c64be897f1242140429a88c487c7163c0e48c2704a90f6622586168617256421889668267001c4b885890b06127c24e84a111aa15bc47e88f911fe15ac2ad84bd11de0c2c26c83710d56229421888f30b5223a4286865b0d0a13aa06dc65909a1029626184c11171027e00e8132801300740954007800e334c2c781c904a5001e06d88f7013e25c401588e7128a24fc0158009000e24f41ec84d906ea08e4621866d0bc6142c4a3409f92ea23dc06d8971013e02941fe895b128e0dd4280823918f502961f1837509b201f411c8c430ce6171445a80a487c7239c24f849d12a214041f1409f92e2036c47b88e7111608e433a8951013e0c342858501127a0e1420287db062e1ab4305860f0bc61a1426d84f31216157411e892a8ceb25c426c83751206171c33a8c4292070dd403e849b093a02940ba84869117240c11c888a920713644aa488b81b623dc1fe897111ce222c4a8893d061a14041c28c750951222e1fe897112860dd4445448982ea15642444901867e0c6a475c3130676257a473c413198522d60ba812e89d7140427540db81b623da2b7c49f0942130c26088e7173e23aa28cc9790a6a247a04fc49f0942130c2608903173e252202cc059013d0f6624f84a1098613044808b9f1275036e4a1858d0b0614fc4b689710936128401583830ade332c30586150c1e0b342e3868512f2146429a8955123e22d448988cf040e00f45208cc91826035406d83d912bd2906467832d18da0d2a489c031042e07b41148c2b12e922d64aa807d005625c424f84a1120a2e7c45a8349042a290406a80a10452309a45ac8b9120a255445a88cf063e0e3c4af820d007e0cc424d84a107b2035460948b9893e12844828b9f129922d601882151163012403b456f881625e228cc979005616242c1849b093a102c66586110cbe323c20a88b1116a1134227851911721e0c286850b0ade0bdc3238912991f127c24e8cc698db126c2508c1301aa0f72445c50118f5191e08382708c83206464783168c0b127425084bc8b9b126c24f8889076e222a287c50b0b9a30ea0dbc1d70b36129c527853a808314342e5830704fa04b407d851d0a36073c0ae850f03ca099422d843305da04e432086470bfa18140db8267008231b266dc13b03ae165c66ccc41094d335e02585b499ab0dbc18b4cd3893a1284668c09306c5333e24f849d0b51333616982fa99970e0c18b45cd8b9a1472090c5cf024133264b888cf067e250a663c10907f5330e24f849d19853316083861e998704241fa4cc180960c9265fc55702e20b8a63dc4d918f5143e287854f03c932f602a832898af083462b4cbb8862226265cc07d06ea028218fc4c1067200fc18f4bcb86722f2a65bc29303f906ce26181b2996b0a4c1374cb38122024c1714a09886e2822658c01d017501fe1b684d909e101060f0807f00820042657c5e5187932b660f81f0994f136c27748a3805e228a64fc017003a02e263dc31718eb30d427745bd80c216f42694c678a0e134a627c66509a530ae2ad8c2a9867204415a883a9827009c18a810100c12f5615a87b88f3330cc0a8470b8e161e625d8c41117612e8e29a87fc8b8303642d385c101392c3601f814d00c5291e03d80a08f1717cc26944d58f161352451c073003202e2435c3970cd10a46260829089bb10dc1184359810213741ac481980f602923c5c53105851e1608481308e171e6c15887148acb153c2b2469d803e2d6c6094699870a29ea34bc1710aae1102063c59f0a85031606280c7003d1a4623f86778b460772313c2f5114518960ec83c70955108e09d85250845188e271870a8af3193c32886870cc614ec2bc85088353021c0d44607810e02fa234c2b508d1099e15a81390a4e099a2f6c54d189114de292853688d304e423445df8ca60dcc5d1838517a90436088810d039517265e98a4b06de2ee2214c46308ca))) (q (q (ReplayFast.packedGroup 6 0x27fa04ec0010b02161c2c5856d0a821ed43e787cd0a262fe2021c20504162aea000c0430246036c11b823903fe161c108821703d6027400081e504e6092c146ca2506da28820f2c237047207944818379144107961c58087017602fc0d9c0c903b603da000c12303fe010c06d8211042e07ac04e85870b0215b411b8239127e00041258912813b161c2c0856d045e08dc11c809d03ca06cc2f3828d06da28944438aee851b027449f8887134207c455741e586f2000204ecaed110e2882000c2370a0222ac35386a9100e138456180010139036e28087ca813b2de455e85110a26130c06d4043813a048c2c385810ada07fc1548211042e07ac02181e504e6092c14682351246280451a898704b614ca146cb770be2240212fc36f145507960ff858703ca248c283825b1756277c2998ad283cb07ac0ff8b770bee24044dc8b8706f617a45154043842e08440ff82a903ca06cc02182350456248c12d825f110e280451a8533130d097e55a8af70a662692021c1ff16ee17dc4dc825f098615bc02141e5842e07fc154850712462ddc2fb89b901be14ca0d9c8f3110e240a06bc0870175027609181ff0b0e1604108821703d615b40f287cb0a0e0b84218864504e6092c04e89c913b2261c1b787be813b07ac108821703ca1f2c28382e10862161c0ff85810ada191412582730f6a035c5e18a35174a09ec142802301b201f458c8a81182e041c14681b30c3e17ac0ba85c50139035e01e80d7067e0a5413d82850f160dbc50689f9182e041c14681b3026217ac1fe85e506ad1e2e0ff8a3f16362a3406c8c1718260afc28b85150fc51b4e0dc81c101e10a565e18bd906de2952125c5870b1e0e2c04380bf0176092c0b280ed052919165f189df175600f419f85e9148a03cc06c86d30d8a145c60945e98f160e2a218c5870b0215b43da85e90f2e179c3d8864508621ecc1b78bc304f60a1458c864715011ece52a827b050a283432389f88c8b27b413d82851352191c4cb45e7873221e4322835e8863221c49987b108622c1413d828515ca191c52d44318862179c00647b197b209ec1428b1b0c8e2a323cbcbe304f60a1458e8647152517a63ec82eb0f750b862c3858f15a62b8c56587bf0bd209cc566836f06d6280456e838b010e02fc125816503260a5617083ef052a19ae085826e87170b8c1c5816d017d17a63da827b050a2adc3238a5883cb161c2c0856d03d6085c0ff82a916ee17dc5cb890113720cfc01e85e9170e141c06f87e103ca304a2f4c5e915ea19ac1398b8306de28ac3c5c08701760354299466b910e21e42f8ca2b06de2e0a2f4c0430a6617a406a80d90be228ac07180bb01122e0a2b7c533183e096c6274533804e0cfc01e800d0ade0182139c587073232cc1af412384e6141c09188470f2e0de41bf8367144219ac5b6412384e6141c2c385810ada048c49187ca8247141c49e8b77172e29c419d802d0822048c18a8ac70c1a130c102878a84e714cc28082730f2f08dc3e542738a6614042c385810ada09cc11c822f0f2e081410687b11582266c4fe8aaf0066021c62f47b1849217443ca47978f6213a43d942738a021f5c3cb8205041a09cc55e8ac106da0e1455f893313f909ce49e88f904e607b43db80331376262c13e89a6926b0cc4511493387320e8a335c4fb074514ce2c385810ada19ac299893104b2248a498c7af05de1e6a299c93d170e2ddc5cb8a7104be00b420883150c16307c498853302472ddc49e8a71005a2e5c20883150c22197c30585ab126a24cc27a81ef11f209cc58a850d04fa03ec091466b8f9616043c984cb0ccb162c29f87cc8af704ec215453380862b1a12fc33f0662097c4dc40018a0e0002132c04b064d0006261800083cb145c3db40018676134c332866b183e1794000831282472efc0f282650a3a14cc29381230a9e15ea47cc587049223e41718293021e09ba498c20d126124fe51089fd03e22612491c87105de1fea480c1ff16ee17dc4dc81f18986248a06bc90101ae182a021c00d03e226e4021825f96f60e7412f493d807207b249dc1db01e124c62d789b88d5703ec35549239202248601e8cad0c15244e5c38211042e2dbc56089b309860cfc485c31b1916315a481c8fd046e08d452248fd944e08e45c348f98b0e092416f4273852632dc00d827291e723cc11b822b15f923ce5c3822f15e1143e204850e8b9b00b42e648ef86da31ea2f6c44d0bd9238e2368c9891bf0f1c634456385d6158a46ac2f318e108ce0af8c60843b08cc10e41f9828a07e20d9c207036515260e98c72895316842a44307860e12a21abc30706ad038e0f180e2800f045c00348c58372070407a421d80f6136c10e48c1886e0d822ffc52f0bfd22d61108cbe9127021c041825288830c14651839482cf059c22041478b16127c0a3842d009f013c0e541f983f20a92447c25b0f790cde45a888f11260ce419b488f916a223c4e08335138d22d64608893116a0cda460c88f137922d6449834117310cde19b8ba891270cf444941f1898607c2449c33f06662f1a19bc341066e2e72447c88f13ba0cc44e7488f86760cbc4e9488d8942032c0e547838f060e041b68b7e8f072dcc1b88b6c8e0b1c1408e87829117222c44687f302321cc2446c11f02361c52445c6fb0e9e04743af4889812611ec1b04887810e) (ReplayFast.packedGroup 6 0x16ba0c7c83904b21e82091c84710d20eb4428410182e20b92032c10100c9038605d80db819a1aa2006c4c3001a3084269409b800216042c5809b0a7e048c164409b81c2036c00080b70b02162c1da83a9073a0f3c29f828b0db61bd43788395031e1afc05e809b0b0e16042f843958de61b6c35b8395025e198c0ee409b8dee026c274851314a90a2e1a4858b0b0214fc154828a872b145408e8aa085170c642c3858109ea1fec437885101860e5431585fb0516216c0c785f106010a2e173828b0e6d0e761da80e106920e741ee43b586960382134c9e313a22712047c1c1011e093a070c3b501b6000405b85810b1603840ef84e10cf614fc09140e184ae084427d883901c21b420a3c147038a32920a3c58f0b16072c13482a681c313ec2c0858b028e0c9c0dd81bd0036093c21382a701c10f7e407878d1166238c46143b58d8a036c06f8211076a07ac07984fb03ca1e4c0438796876b0ed427d83de878f04e464643b585c21bac27a886f107221a42cd8337078e13ec312831910a2192c061868084af095c59f86c281b702dc1da82e101be08442f380db04b2096c2c385810dae1bb435984e50dde15ac240847d025e1e2c37345e7800202dc17080df0422096412d82a905ce048c2c385810dae1bb435986e909f6166427281d70dca1bbc1db856b0956193c2fd828b0dce11dc24186e307ba02f42f346c589f60f5a272c4e50a261b144f68ae30a662f0a3d9cbdb0a022f720a3c4fb028d0ed61708001016e037c12d812307691ec61e985ac824707ac1088122876b161c2c086d70dda1b8427d84c90dca1b141da86ef0ad61ec4239848106b61b8c1ed80bd05951ec637086ed0dca0ed426483df17be139c371479787ae02fc0794793819213ec0ed83d701ed1e2e08e851515561404556428b823a145414546d187b60cda362c4e50a262ffa353c1df07ad19462c0858b0a8d17ae00a801900ed15be0248047054d14462cd83d983ae12aa0f8c14104e107b6254812e828f0c9c191801901a2051c63282d7049d038629f82c281b70f542d6408f85ae023c63240b78f9602dc07080db000207c42b781ed03d61c4406a85030f6a0aec5b48b39169e14541ec8a1b00560e1418386150b8e32e45238b450a222ba21ecc2bb0a060f645a741ed83da174401c80330f6a032407881db0e220aec53481190e9915be2c585810a821f321ecc0eb07b107c62c585810a82140c3e687b50ade2da40f8858b0b0215043e6865116d102de00080e101b617ac0f58217042202dc36285810b161a9a362c50313d61ed417087cd0ca207c2331c19b025d02de05b80010bd6084410b81eb0cc614c409140b78002038406d85eb03d6198c3da8503016e1c42354c087049d02de29886c701b202dc0f88a52816f02dc354811d02321f0c3a6819d08351aa63288aaa8d4f14fc091c58b024519ae08c8665988212aa331c5810cc917ae0f68033002e004c2e8858b04960b0436984e10376076c17d8663054e109c0f240db81b60382091c1230bd503860708bf48ca3161c2c085150a261f0c32887ce8cc7161c1248cb705c919462b5848301791916105820d135d17e60e280f081c303843e545f188fa15aa070c0e10be111fe01b867b07b308642c3858103ea092423f856b033a0bec1ec80be8bef13ec1ee45f18b1616042a087cd000a17a629a8bf887b3007404283d888ff09242c3858f0b02162c17e830102ca06442f4824c84e711fc1ee40b7832e04ac00e80b681c3000406f82170422162c07082e104e617ae0f280c901e20b0c0dd81db199a0a9a139c50704e607c627d85870b021ed43e685130a2a1f3c3e1856b08fa11dc0f845e786b60b2a0f8c7bf06b60f7416540e18002037c0f5821105c20384091c58f03ca03244438087017e06441f78c1d0585038606f8217042207fc28382e70bce1564180819d032207c407086c50a261b42070c12301c107c65e18ae317c627b45fe81f106d624cc5ec45e98cd60b922f3c5870b021f3c2b585e5833a02f2170c5810b1614fa14ac20d0bf109ce5e18ae314aa27b410280d90a65037e2c0858b013b14fc1644001800209cc06f8295045e08dc2c085870b1615b42a08b9515e6092404e8237047228a4281825b09ca0b845c286ef01d6086214ac29504e517163da856f85761c42288c3990cd1138606480f0814f149c29d40a3814e000c0514431804e138212bc2570f550b8627282590f5d092e363825d0f25037e2c385810ada0b840ff8211042e07ac14a823716ea2b144db803d086221c40138237045e2bcc11c8a2909d2092c5c280df067a13860308101063510c627284e710950a562c385810ada0a521c5ca4f0955092e125888685c30a5411c82370ba228a214ac7cb0f9e138c3df427380022fd20f2c0c9049d048e28987b48087194433185088003010c00080db0b0e16042b6858b0b021504280812310de1fec15d87368247162c2c08541046e1404597809d90e221bc28987fa80870274000858b0b0215042c3856d024608ac021892304b60794124821904e60bbc43986ef099201bc41e42738ffa1b5c264806f0fd907965758b0505022e8a021c123045607943d5820b0086092457541e58b02161c2b682591261048e2c585810a82161c5cb8b2d0a6a082c3d681eb0ffa09dc1418b1514e2041c323826f03f2)) (q (ReplayFast.packedGroup 6 0x8c41d08089087a072c07480b88c77022400f43538932125426c83528523126424b829089d3042400f442589d218ec212491f8b3a0c12489c52d0b21240e04983609203015419348f9802e32c22eec15b0bba31aa479caa515020dac54648ef8cd20d7c066825291c7247c0e548b38a5614fa457c5850ee522b62cf856a885b14ac2164641870a1902191ccbd04aa13ec19148ab8b4612c2447c01f16b6012412a47d385d62082364c39d0d92223c3e944278f86109c42d488391062f0215ac2b50f990bbe3f682ef1079229e3fd825b0dad226624185708afb15f42c2853e8967168c25945bd807e140410684c1067216f244bc74b0f5e0bb43cf48758b3a165c4384837833220da347c5a30d1d17562a985d4835b14bc0d6428985ee0a221b4c02d11dd0b2e165887506d122563d18849057a1cb2448c891112a0de41bf8a10912b28541c28b3291232d4459d837b1439053e0eb814e910b005c00d807686d322141b4837b1749221651a8365147d0eee5c5820515850ece442889507760ecc44b4885912a229c1ddc89507760eac456443f88b211944574173812210fc0b9488397de101c555487d805a10445de851e80871674021830484b30964423487586fe0d9c51d454983ae1522439c983067e284218bc40b062d116e22d887c8a67081c299486f90de26344c88405133121be4378411080e2782437c9cb0812270a41bc035082630da28ec50b0a39194e329887a90370eb44424807900e26dc4d8833b1365201e4038341067e2dba403cb75067a2e12032c31b004e01923f3c02d08222efa3f1c6570e210bce17987e3108a0f1441947e3877e0ef441b46f5889e226235fc6f50d7d0fd608683f48ca7220c448454d952e101453e445b876e21d2179c84710720eec43441658442059417982e2886715340ae845b0865166e0f9848a8a6f1134220438b8b360e2c29b45df87320d6a23ac4770ad50dce32985df06e60e1c1c18ba483bb11d40ee47e185d6207a3ecc88b14cd06c60eb81b102691aee35d82ed0dbd14ee29d8c6a837706ec25847bb85d20bac3b547b796422cb41b68b228f6704ec2ff87f48f33161c2c082430ad91e5e17588268f271e4c395411382260fe23cac4730ad51bb636b86ed05761aca039c02f00e511062cb84408f270aec3f6478b85d220723b8cb2d0a022caa3a4c21704260a923a3c44f1085051e08c81468e4b2e1c2808b848e0b0dbc54045ed89c617b236ac4650da91c063fd882705d21d9a2b1c5630e091bde3d985070a062fd237ac1d303ae1bea379cb8b16e20cfc4da46f193b62e9c19f8bda8dd7076c05980f08db7007413846d58b3a051a2fcc1bb0bf11b1613c8b108d8721c43b382ed104d1b065978a6304fa2c1a2b1c563023e1d1a35fc735039e1d92091c1230d7e213c1d788448d7f0edc1df883e8d6f11bc22d88a085cb0b9417f408581960f5a041c0850106072a354c701023e1c720dcc1b919011a9e15d879a8acb0eb4252453b98321592292c52502761e6429d4699806e30c2338c6710f2912de23284b68d170ab43dc46818b2e1a02211c05f0845129e2cb8119094d06c606c81b08b87056c17485c28d03075c08e845f19b1029e0538150894f119c0a3c1cf094e193c32685d308f2051c0a8414f987e053a12fcb8304be2dda335c3d500de16b2333cb5d166a0e1450b46638272075c156866a8caf2f543e646458aa2057c219462b86560d222bac3e1083114f654f869913e914e629e85750a71189623187be8c270bdc2b645fb870e28c22f8cbdb174e0cc45e245e78b2e10aa2eac47b16b104d608c81348a93310425241b182320bc42a484670c9e19342e98479029e06c43b8413585e204d21c8c657060901861c88060814f175434580a688ff0f1423f456382321c122b0c3b708ff075c23f452794f62a141988a9c89d3167425544e5897e1472134c66704d1134e1e9868c88ff167402184aa85430edc234428798162874508836d1425092e2b0855d16c908b61b6831683e327945e58bf4835b052415241ab94a228d41988a3683032fd45248385176d05fe07886a701e505ee08683f882af05fc0d5818082a7055c0d68152828f06c40bd413588ce152425a8180816f095c12587ca8137165c2b1408f864e03441274001845a02dc04d80010b02162c01982130a82001431c808f0b1604d4152814703e20a82133c51504b6099c143442784b61b9a15ac86f050f096c376422d8b5e02de04d80b7000211fc11642678d660ad415d86d4845b099c10c85810b1615040fa82490c720a1c50e822d15d50a5650f823916d5099e12b84e103be076c0dd81cd01aa13a41d485810b161504213826709ca134c12482950472260c4fd8a1b1422184c29944d389a60a1e11c822f1405099e12c85990e961c243d484ab0c9e17ec2fe8687050e0a8c159879d0a4e099c29d81ef0a020a52143c2e704c21e6c08c82bb050d13a6079825704320d2c27445158a2a1ff43f382b50e3d145628a82bb055e1c9228ac81b055a1d2223fc09b08fe000227acc0d16a214045a744e9873a0cdc02a84fb064d13963d582bd0e6d134e5b386450f550a565b389af16760a542998aba8987199c4d144278f5a096443743b596ce26bc19f8b3a81370a2c04d439d9072096c3704395811202ea12bc257167e096c360428b842e) (ReplayFast.packedGroup 6 0x164c1ef889d0ef621843a140438066012c06f821704921a742768345185e020c46280c5179a086c06480f503be076c0e68c1b01f20a6418c80570642010c1f0810905520b243b986f70e021d9c39b805f101e230c08c830f14e2156c539405f80be203445e811908ce0c3a02fc13b02aa017c2104043818a086c10b82a9022a045c164812f0ee6105422380430e020d843c8878d0e06336c3c3436190e20c3e2ee87eb1062129c39440438402010c10ec7bb0b860bc44154083809616d40648033068a03a404181cb003e04440b48621193a08fc34440f9842e037c60d8299068a16bc1648c4d0ee614fc2c0891b18a6031444b80f90403301439240df8192085c06f8254813b160404e416f809601c207cc2170f55031611e828a81132a7c2088bf880f314ac195400f868a003c1028acf001e081456c800f0a0e081428881ff0b5e08a4284832d06f20c3c3078685194e13cc558823d0776157456d400f8a2207fc2d782290a120d14196800f15c22b7c56883790a060c3c3078685194e13cc559855d047a2b12007c345001e08045a781ff17c22f7c28885af0a1200cc196804b00e20224548802d062a182c31b8079170a1574142887d014714c416440798cf608f4521821d15f5003e100851103fe16bc114850900660d14196804b001e028c1bc8503061e182c306860f0c6618c434284ef097201c403c8109018901e62d78033068a0cb4025807101aa03141e680f90206041c1c6807906560edc5ab40a383fe16bc019834500960ebc0388089818a040c08380798ac20b22007c51103fe16bc2848033065a012c0078aa917fe00b418a860b0c6601e41bd836506ee29445eb8bfb01120f2c460836101f22fb4217816e80f307fc288832d0a12012c01985af001e2aa401683150c2a171c11480791726028c52880a1847e303a03cc2290cf608f452884631601003e11483790a060c3c30586150c1a183c31985c70c621a1465384f309de12e426c85d50bfe19ec11e8a0715f2037401580a1079a003c03c838d003e0cac1b1841d07e20f9c57f45ff95e62e0411f80931452007c06e80f9079a0e341958363083a0fc41f38b888bab08a42ae8aab160608fc52980a381ba05dc0514561858214b415340c58c3e031443b450980661424288cac9040a2eda284c50915b608145fb450987fa101428882050a121e145f3451187fa295c3c28ad48a13104454e44e9886e122a273c437082d118e06e8a46888b0ec4427444384ba211a215c89301750ede20e83e6875f2d9c1028aba8543224c05f409f815a027a067c59f115e15b2021c7fb04ba010c36b406d81920952021c06f0f36010c10587fb00de1e6c02184cb0ffa1a3c3fc859d0f5e1c5402b80cf05820a843f883b700d90a860648c02819f1fec037879b0086132c3fe868f0ff2167438a880b00ae2d2c21587b302721f92021c7af0192010c60187f08087010c3f7406d8bfe04dc21540438ff613e438a806f0f360ebc02187ff00da1ff416482bd0542033c3fc42a18b32015c15087e50f662d2a036c7fb09f20ebc02187ff071a1ebc38a806900da0324347859f0ff2167423184e70f6a079412a8669044608842c78587003e1fa4284815f0fee17540b58443088a11dc08684e9111603bc54845098b0e111c2b5446389f21582021c7150ff6165427185090cfa087c288868f0ff2075c23180428a231c54037879b0ffa0b2415e85110ff20f545a747af8e2a01bc3cd87af0ffa0b2415e80048f5f1ebc3fac2a901291ebe3fd868f0ff216743d7871500de015c3d9888d185e202c2ffc1d70b3a12ac215864b036a04ec31487f506aa1fc42ff84f918fd1ece02b83a9068a1ecc215488d8ff61a3c3fc8b4b10170efc3f747af80de27a2310c621173d0fa601988b08047008c1f4466d872e240232cc9030d120d7232ac08d07360d7221dc43b06b5190e0fa82548c5b1ebc12e86ee8b871d3c3dd8756835f11ac2e1415f869e15440af8233086a190c0d7862d072518fe20d88c1082d05260a4852f18960a9c31dc1f5059113a601884e88bdb0efc2f64435860a18fc21a4635867e304a0bdc0d302f518be296854689af2cd45aa840714cd0dfe26b837f06f228c21d5c3ab10a1188661c8c1a8bdf320c0cf45bd985200c4098449389b613c2248c775113e119c44d43e981b216f218dcc9106350f961df891e82df142c1f4416b82de05aa1e5c02f0c750e9608c880a86ab14ac32a43138cda329a0b5c16b003d002600a8008852305c462c40cb81960e9205cc09106c1027e00a809e804300cc32c4003928225dc446896f000625ac1bb840b061e183431889730932124c1bc84ff0795000e4b7888d0932124c001837b00560d54189400392de25dc446849111b6000c202867907ca0084013802d0c6a18842f7861105220c3c1bc836511f6253c46889570332248c04483a3003e040c05c400392ee22344b788db088e000c1bc836511c1000e24c849300060d5461e40038932124c001830f06ab1834318835480071264249800306ab0f2c27f89728007126424a862f0c62308c306831300060d5449888ed09ba23c2498c3fd081625ac4b08a0912a5248e24c84970076012c18e894e8cf3101418a867907c923864bd88e112ae13744b243e5892a125c28583e4911b250419d896e874303a444640b9805e)))) (q (q (q (ReplayFast.packedGroup 6 0xd144a688c71286015c00883c912da126c24f849d07c2239c667897911ee245401684110cea0164286860b0c2a18443f385ab0b96197c29a80410d5604b42348139039e22ec211815480c7250c208802d022e00441e4896d093612741f08c3b0a3a105c24440599286333c4bc8063122900f624d84a10cb500a646e849d09420d943394007800e00442c1858d0a861ff428c8970800f001c0e4858f0049008e11f85d0800f250c4b88029007a001c4b881c70b061634667853f058a0a9c0f788cf11ba25d401188b8800f04cc0038011093e128402c89050c2e105c5cf8349100501660998059119d00f633d85890b0615b41e4896d09361274242848b000e127c24e803d0b52105a01ec17507fa127425084bd026625c40088915119e250c4ba895501f60cfc1b68124802300f400882a50b1e0724062403d854a048400885830b1a25c429f89051172084433d82c50526001c47b803d119216cc01188d680b325c4103826080530cfc4674011807a00440148ccf123100a602c892f00220204099802902ee06fc4b8800712d2243c469894714660c3407e81e300f6159434a8356837f0a9400382170b5e243c4a38a33045219044c0408192e2016400884a111ca26041d1831280b324bc0088007037e070c040819f12e20164099412183de107a02cc08119a6086c15280070d5a239402c88d3042e16bc5198229130214041b4405982ee00a403e896901fa0c3415280070aca0164108890703c208d42e040598aca00a403e896901fa0c344a38a3306de0d5c19f860b0c2a04842d385c700b21a82008c133050a0c1c46c80811212078c0084081854a163c0e4823f0ba2009610882548023127424f8007041e16a40998285060e236449680fd0a160c344b880a509aa176420488cb004a159400880810c0a24aa204c49d093e001c10785a902660a1449684090a160c344b889270982335c4944307893a127c003820f0b5204cc142892d0812142c1868971014a113448481e309aa178c3058927060e24da26ac4db126d11360998285124e127424f82a5000e083c2d48133050a334c495807d005224b44b885cd06de183c342844d1196085c2d78229188a24da226c971067e159430685f30c16127424f82a5000e083c2d48133050a24b407e830d12e202942d381e1120a0a4c10684d4841f00f4488828511d100f601e827b04f2001c47f403d925e00f40e481c7037e070c10788e2854b00f4226420f8b1e072410780c5818a094a107c20f026509864a180a51242186c1ab420f92e209f413088d3041e07fc10889070b66251c280833f0019083e4b880a504fa098433d894711ca16cc19f83851215004e0098c9a807b163c0e48971000e04cc141827f041e241430b88b9127213ac0e3858d128e0cc433a86150b7e00f462387490b5d00f615485cf007a234a107c2a90b1a071c0f782a50b06151c608406384fa2ec201ec20f004a018c2f0803c8b9f249447f814d11a50c463d082b70e55049601681250b9e0c422eac49f093a245c2d489668627251c4ad890f0a0208bc1894369928e26041b4895a8b931d1c3ad459390921cb415d87ee889b07240e381bf0386238a01ec03d11710f261e485930b920f2424e884b089a210a2e4c49b1089164e223859289df04ec27745b58b361df422687768b67245c13e89808b37113c23388a48b2716242c1856a8893112423086f488931ddc22487748793164c1e489548b270dac4a14565807a00fc45c43c9893a128425e8975070e23720bdc4a102f50e2e00a866e832309040c88c3080a70f241c5404f80a6013a2b0cc83034110d60ae81d3086915762a9856c88db11b4454451b8a361f9c34183bd195d125617a8c7688eb154c23a445d83ae1172001c00312b9010624a80408723074c1c845418766194a22ec45d0ac904d60e78134887f11ac21f453b8056206228ac52d0581144608d811d0ea5142627d835e862b0f241df86ca824300b407e81210629140e17687fe80bf216c02f86e686c30d8439b44f38f062e0c5bb836b1721057e22583ad02bd13be0eb8664898319d426085b289db076c05984e089730adc15e87fc89670324321431381c60db431b8312865f17c4197833b1791118e2e4846317420dd451844a789160a4417f446386da0e1451d4443938a27541b689e4880f2a545dd8aa1080e2fa2210c541083b16142b64299853207f21d3c58b04a101de5f28bb5080a2fca025c0d3074d003e007804b00ed0fc62cd848e87db0bb429d43e78896119422e877e80ef00cc03b43df88ce074c62443cb8bd60d7a1ddc1df09650ede156879c875f02dc1b1c00100d90c3e18787fa86c31c2412e86b2861f1b5c12e879a839b320c0ed81cb01ea02a460e416f8a5a031a08ac2d106bd037e37184430f45027640b8737055a1fea021c5e917e9003e06f873701be0274021800f000903e60ef80f4801f01bc3d5800f056e1eba06fc3450ded02761a286f7013a084c021804b01be06b4168832a81bf037c02185150009037e0218094813b00cc0b74043809600cc10b804300e1020e168866880bf09743d24043842e037c60d82990086027448d4043842e16bc06f821704920d140648c2f010603d40ef81db18360a6415480330096015c111869d00862e7c310810907da0fc41b182c905961dcc29f848b0dee) (ReplayFast.packedGroup 6 0xc0410c8079058605242a2834904d21b2203cc77300f20d2436886c8829b08440fa826480eb083c13e8b0f0472282a014c00d0452032403a8029029a0bdc443893a829b07ac114800100da08440fa814d012a18e412c414d845200041504029845203240148075842606a2014c0c9001a08a418081db05fa089449d81b3006e00040ce819700ea01b410881f7003e02940148419197a07240f1812d10de053426b4265812a099c12c425b8ad2010212cca1704722d7211bc705151908d64f889f906da27ca107c9ef047229aa0f1c26910690726134872a835706ac53f899506662a1a0d5c1ab067e0cc44c741ab931a0ce453a419386e609620bfc6ef04b621c20a7c14f07b102260448bb882171b7412d881680eb089c0a182d700790036114800d0216064c03a817f03560c1c14f818e835708a408585d08327042c00683e902fe08a4085800d031e02dc40382690cda078c076805080eb00cc0008ca104aa006c03a417f82fe08a408583ae82ff042c006818f07d208a408585d1046e08d451a8987067e2942085c1ab021608a4186800d02fe084c168800104ca01b418986c90662072411c8b9282ff042c0bf8193035600341838219053e07d4115417f8356042c0068211042e0b44183829f041e03240bf420f801a0e720d5c235046e042c528820f04520034152821905a20004132806d03561b22152c20f0216064c11b8235146a003410981f5130e0cfc115c7ed10220ab4395420f846a08dc0858211042e28d452882a5067e261a085c229000200dc44980bb045200040368211042607d408586f3012a00341158b2d1656140441c410b806e08a4000889300da07dc00f8213021608a4000891b110e05a40648893006e00341348323028600f407681db0d36083a085c2290002246c4438037112601b40fb801f02d208440fa80c9001a0bbc2aa891d0ada042c2cf803d045620e407684f4866f08a406b40e981d226d2189cb7b0472288a186cb77047228820e4c1c914510b1612c811505950a7e14f823914520cfc510429f97260cfc5bb424d895a0102115cc330e55083e6128901066d01964398a1a801b08a403285d10b5e0032032c22b041e01941148219006601bc338819300020a7a115c065041e08a410c806f01c300dc070420f842e0034114821700ca00dc000820f045508be10b834a841f01b406b400d80ca0cb41528307041e0b1411c8b93001a2dda115c065065a08ac1268313061a0034579822f172508ae1158237156a2c044d2800d15ed0c4e4dc822f13410c36576822f16ed0a7e04e808b84aa32840e2808b053e089a183c9b904722612162ca29001a2882152c237046a261c5288a01001a28d2130c2cb04b31b8c12d8846849b2abc1178ac6841f27f411c8ac683df19a4231406580ca07bc108820f032501960328256841f07d4032809c8327064c11b8235143907be01b8065045207ba04ec09d040e096c36e82ad0dad081e359825b0e6d07be000842a83c309643d14193941e08e459641238a5e2e7c1a440e9829a29ba032c0e90452078409183d10ce219a4032819303c7078c11c8a29144228944c2820d06da1e8a0f1c9b917262ddc5158b83041a0dbc3d14065845203a40f0812307a219c433483d50192035419681ff00de08440fa80f103b60ea40f189b917262cb45bb8a2b170602741b78505108a01943ad88130cc61fba0f1c23914522884512850106da211a091c0c901d203cc07c8213001e0a3c09188fc832708a40c941e183c603ac0f041e38ba200dc037800103660a82074c22901d2064e10985ae81d308a407481e1046e08d452540fb8b3e15b2028c03701920004449891b017e089c0c9805101f50786000891b005300a41a440e9846a08dc06480e9148a03e40798213001e0a3c09140e9819208a401b834b188e03a40008893111e246c60e888702d200f20c9c1fd1906307401e41878326061c01e41cd880e109a006c00d04b614ca0e5c63b0585072649a8a20838f1064213400d841a00320e1c7931075041e083801e837f06fc0e186b1023e1aba0e1c11b023a1ae20dfc6b50db2046435e41a9800209520c6c10b007905de00e8ca082db08940b68c6f04a505562d08c6282670144026803c825b04b40998a9b081629e2099c3ff08022a0a096c54d154d013e01e8c8300c5001e003804e824b001c0e64121800e16f208bc00707e90436003891281fb001c0c640fb800e0fba062c00703510296003810c8103001c126407b800e15ca031c007185901660038c288083001c2c8403d800e072a014c055047e00dc04380d7017e03b407283d109762e7a008c4290b69001e0998059128600b401e83a912e200a447586150c22183c2e5865f0d0a001c1a68cd30c0a010420880630021010601e898111ca1ab427f8c5a802300442658975121a316c46e4011807a0ea44a1802d12e200a4475860d0be602940208011099e146c27f850d0ba9001e4aa803d0752250c0168971005223ac306863100b201040038507040a22e4482838f079a0354517405980b2250c0148c3d12f100a64a1803d06f600a202cc60d0be6010401e8971014a319a01ec03d0083128424f8007065a33044a684d112e100f6003803d12be0d144a689710082258c09989791286101433a86150c22172c32f8062808300f4003895f12e2)) (q (ReplayFast.packedGroup 6 0xbbe3e9885e840f081c20582ee840f0c345dd406983d601a41034261840e1144235878882e709842484111822205ca137c10f04dd0bbe2008bac8563220c55c8a99080a29fa13bc37906ce2db213ac275050609dc52f427594e609d458b4255801a0952155c3fd07ee135a125c24b16d6157c5b1429796de2df41b68b86814302843f640fd81fa0a5c1c1838516c50a5e50e838114310a4e2aa82fa851b09ec1428a5c83c70a4c0f1838105190a4e59d8b6306d62d1a05ac0b5015a31720f1cb3706e22cc207ecb3b166e0e1c508407180e203f20a6c101091504b6096814d0e150636378818d13c60cec4e2418d86820cf45db418986da2f3a0b3c059180105360c68708825b078c38a82b10fc9042e04a823481971f8442540a1907a0bc43ac407180e20f041d686e480e311143744069887e1e02027c11f023a1bfa024c7ef10960bc43ad4023832a062401e400f8046003c2d7802f11620282018c23f049d008e011800f01d6059a011c00f005e01c402480450046093a007c237009e003c01888b1025a042a027c237012a042c03480cb046e03bc073800f00620b040278297025b0b84036410b801e00c417e82e1046d02fe085812d081e0532019c5a30c5d008616482c10b4614b429f400f801e02fc11b400f801e08dc296809505c20a4c2b780330b5e0084065800f07a2039c12988ef08c60c6a149c29300d908de1648234801f08dc0078094846f003c11ac1e10009063615b83b6802f08d411b8375070a29da007c00f05920d8418780b700be047401982ef0a7a0cba007c2c9002e106c20b800f0b4611c445983fa801f032c1c5800f0c7e0c1a098c0590261043e087818c83c70adc15587228197078c0078339066a22441648311068e0b84065431187160d641af41e3801e0d1c0f1831086df1cf440181190edd0da6273841a86b3003c14741538232054a189c3b306250d5e208880486230c443f64081985e02020f0c1e10e121a9c3d6434582ee0b020fec10d03f90ce600781e3068e0b2c4194267856e1cc2065c0cb04cd0cde2d183dc866b003c1a381e310650cbe00782e1065e0c6c1a3432f8bd6221444743298fae0c543ea431b81be01a407780e70446007c0528417080e2102189c45b10f50c361ff8be8860f012c1ee42fd8716005c44742ef806628bc6074017802e2812172c00d0f7d0b6607185b106b10b5e227843485ab090444342d388ca166a163c23f0d3101e611f807883a7074c324416d819a05b2162c2d3047a1b6c11342bd804e0c6a15cc5990af103f637180fd1089098612b82610f010a6e1bf8bb914960dec5ee4273853609ca159c15b19550a96152886c855f3074151409b9002026c43d42ad8e5604643ac414d880605345d9429b85360ddc1be8b3a854b1fe417887648543123c2458439082d0a7e15d885c85372d44599838116990a5611e82e4851b0db45a1427396c62cdc1bc8b4c84cf0f2c1654265965608344d542638eca1fe4174882484c311ac23788b684b715c42ae848684b3140c3f4409b90fe20b404d876c821728f40858b0b0259095e251854b0922117c230877c84ab17143e6409181220d7211cc0a9015e007a112c6250f9d05ae171816904de0b7a05cc16b0171083e28a853e840f07ac450889b08aa1de20f5c3e70891078e2f8832f17360cd45db41e18972078415c873883c31ff415e871482970a6c0a541c9851a0dd460441c796ee26e419f8b92836714ac0a541a18a5e0b0a0c9c15b0721064601e818f983a0b020abc4b502ad05fe1b58bd28203155c080412383b6068207ac5670aa60d6c1b940878ace096a032c0ed01ca00f2026c58505aa0a8a014c25104a601340fe400d8052095c006822901ad014616883dc801b00a411483af045200a405b80c903c200340ed80511276019407a4051845200a405b800d03b601441d7400d801a08a401480b7010e003c0c881e1075e01961f483d103dd0036043817f005208a405b800d0bf20194091859f0a5a0bec16982d9054e092402041238052019405fc2c1012901961148029010e0034000806504c602fc0c782fb05920b4c625832904d102fe0148229010e019400083af016e03cc0bf81e1001a0f4433483730ace15a40918040810f08a40438037017d06460f0828f0cd20b2a032c229016e03cc0f082c705660194143818f07a219a20bfc00d04520c020bbc59f0219059e0078346829b1034096410b825a104451e40fd877220fa04ec3fd07f2101a03ac1d70d6500a6114802901ae02746498095114e08a40008253019a01d411480370175035e000891a80eb08a403a409d845200a4108808b80020942032c06504720ed203cc03701ad01d615a8259055e042a014c02900f201d4045821103ea08a400682f7110e0992045c229001a0bdc43c82d1011600dc0c9826109020f72045c00102ee089a03ac1eb00ea003411482fd05b20b5c112802902fe01e4114800104aa06f465082d1040e229c19b808b0342027421382730589027608e85171541022e006819b0212064c0b38cd080eb003411482fd005201e410881f503ee091c04e81eb044a003416988a7003e03f404580750529022e00680fd045206440ce80a509ae071a03cc1eb045200a434c800d05f60b4c000814d00f2085c045826480f308a4000814d04aa328400d82d1001a) (ReplayFast.packedGroup 6 0x1fcc39888770ebe04bc44581b100de03cc0dc8841012e0efc09a84b710be06ce0ad8627104106c642c8835078a2a3a0aac3bb0b46077c25883d303be111c0d8884d1082058c0aa812f1116215c1ad834f151106c634788350b46216c42f81d50b2a06c404781e512362fd426687a503e2085432841b1909a210410d82210cd220845e983ed069e1d7c0ee88568357137c2724061863e00fc030419f8ae20a4c2b54179875e1f420b9c287009d028e17c8898802b005405141678192085c375415785ea05a2084cc9303ea088c036404f85ca07a402740a3803a067a027c0a3009e14c444a80048147028c02740df8a5607ca04dc05d1311013e424815701be003c3d18109009e026c396812f091e059c3bc877504ae14440bc4167891e08140bc817304ae11b2027c2e502ae037c3d1810903fe003c06481df0d1e1ec40d982611202059c05581b106be09240e986ff0e76013c0d541d39066003402e81ab09860c6c16c842f091a08143bd877d0eea133422989e68213003c00684ed0f7d026e06f800f0f460b94170891b019228b40d882fd03a60edc1d485f903fe08f437982c1013614b40fd839d07e204220d9c0df001e03240ef869101e20b840d8c1b31235055e0ab884901be00343df800f0f46246c24a80c90dd60bf40d881d3847a08220d8c59f041d055e170884881bb046423382f10362074c06e8156809f05d41028741009e1c62102c11902362012101c59f116507fe0ff800f040a08341018ad6840b278c102899c84ab0844103424b82c60f5a105c509123507de0648221049e1a7c0fa80b1001e1b4a0b4c0c90442094c2c3816883cf0bd41be41d59082217c271885a82db088416e81c1041505a6110816d05c605a40f3801f03ee0c420d9c037047e181a0bccaa3041a264a0aec213001d049e5e880db86da2eda05ac5a10169032e15f800e80eb01d40ea40bb83be11c4455409f82c6027a05ac5530f29027e0ed80b300fa085c042407b818605741a781790bae18a431e83930aee0c22039c3a30581002e19f843100160af2023c02f0729011603988a3008a011c0c3407780ee174401a80bb00f6084406d407b80ee001404a825480ef07a4121807707c606642b882c1025a092c1914077847e090c01a8077024e078405a80cb013e01ec6628330819700d42c2825f053a0b7c1f181990306062c056807b0496267c09887850cb206cc13980cb101102d603b823f074e02d4153412780ee025204fc035190e027c157407780ee049c03b82c90a5a08fc1218035054e06640c581a3062101de01a812f0f0a066403b427383c609cc1cd835e8497092c5978b290ab62cb2111c2230492162c0f38c5c81a30344147435787460b22105cc8513590826132820b041226da176c41117d505be2a782ed07bd01f617c8571113205bc5ae8b3516be01f43338199065e299c20887f280fb2d7c59a82f9045201f450b8199065e0d5c533407d8ab205d403e8b4111120f2c573407d80fa01fc63e8c78851b0a343628a6c82df0be40b786390b3e10821b8c7e907121fda0b7c16f06e106260c48bf0853f1cc414f87f286e307a40f0430b96be2cd45aa830b14cd0cf6479833d14fa0dc453b43cd8c3215aa1e5c53b18fa124a107c3a3041e0b221e4c6d3078705840074207840e32d2185c02d0a1d06160c2869704d906ce5918b2516520c2c590410d821a06ca1e0c2bf0a5a32521dcc067001d0ede00780f2876b003c07b40ff833203fa0f6c16303d90e0e209878483a316dc0e885fb177107461c18381149505e60e8809902f104ce0998298876715f445640a78272073c2cc80a6875f1f6c26487dc86d713641b543ad86e22e821d1c21103d20d8a1b4c36912050a5614a8300873b0f44315438f83b613821c5c8b504390c361868834870f08442e8437f8b02161c2b6437d8aaa16842b6437786ee1fb2158c2b1041a21ba018c21100610dee2aa80fa86f3132429c404b81a2012a1bbc78b0eb104fe09f864e86d713c461a8c3c86cf00343de417f870205fa048c43d01210d8610e81c884bf15fc20e41c98392097a042c0f3010a03c21a3cc550bf10c4e25185c908ca0c4a0eac34703aa1ba21acc23f04a10d1e03a87348683165c255433d87020db4545407583b201d20a6c14d05fd0b4e0b1812e80230b4c00887790f1e115c3c4433b936a08345c5407780ee017a189c76508961d8a082c3b302090b4e16983128653320c0d2431586520cec18a83c10d9d0cee36683c30fbd0ce600687b4866b07d40d641a983ea06a2198c12b003a0aba13ac2750d810cbe5af8b27050a299a192c12f0fb109ae087826a827f17f409f43138d6e0c4a191c62d10e1049e1f1807b824e01ea0cfc22306210486090819e80df01bc007431b939a275c19889be811f1a2404740d1864603440698324811f240404743139152116445f427b84f62e3c5508279163d0c465ad824e84f709ec142827d162509ee530827b14dd042620d84150212187a186c3fd025e3222130c1df09c107ae3d0830d0dc1012e3448903009504162a08313077e206a07fc0ff02070f8c081810500c901a60f5826100d10c3612e8838860f1b0c44b862d04ba1aea153ccc50c3e040c153425985c22d6c129421d843a09642e142fd8fde1d6c174881e85f7154c1f94207803632da03bc20700ed))) (q (q (ReplayFast.packedGroup 6 0x12bc0038326809b16140268647054502663fb87ff08661d3a03ac37f18a500060008513001a1f2c2648bf680030004029c0c505690006062805300021a4403a8083801a1f2a03ac04f09c6109c28b8bf88003029c0668597015e000400683c707821ee2029c00d0e9a014c06680dd0f91014e006874d02320bc42ac85a3060229bc004812f00a61b1c34680bb0d26134c07f835d0255014e00480130ab20c04006874d065a035402d8c97195202644c24025818a003418a8025019a03140578053056a011415f815302720ce403a80a7055200343e5859d11be1b2404181350d02109c06b87c50a56030c00683eb016e1f1a061c31906421f0406184f9044a110206bc59d027214a42bd842500ae0c641a44025819a03140578053056a011415f815302720ce403a80a7055200343e5859d11be1b2404181350d02109c01287c509de0d0413c813e804b02bc000800d004a10b41aa80df06321f043e380c309f214da012c1c500490336062800d0d8d021600a813480a70ce402980830269014e29885590b4a03141548053015e000416181a903ea052429780cd04a2035c02040538a62029c00685130d8e07640294083829e0b44062808507ba0004128804f01060b2a062c0c5015e000425982c3000202bc25980c5001a011432b8004818b02bc1d1809480b301640628c1501e1054e00687b8829f084405741418746001209ec639000904d600687ce815302a41b7412b8392013a094c35700090496140827f1541009e1e780268247167c23a4121877a0eaa08fc3450591045e0a08346822b1c7c2718720820f1c3c311870c81af0b6c11340b78bda013a04cc099009d02be08582c9016e003c2e880f309c2077c085836301ae091c49d85f9009e0144057834907a22ebc19582990ee60fc2057c0b7001e03cc1b1836704d219b423140a9815202bc37e40f78576214a063c1db034608e409e8129065102be08d811f0e2d02a608d811d0ea10276279804e810b005405e403f807e013a038c79b0e960ba43cf40538f8a1f243e686c700a61f2a001c0030cb901460e8804e8047041c15740158046005403e80008047008c0288015010a28e464a402380a20054011804b8b3e0f32011c09d002a014431c8023032e02a2011c639013a0bdc00a807d00a2008c0b1826d00e21a24443804a80e30f740388b531612299413e8338815303f4027409d8ae2014604e80af015201440118123006e23e403c8b5b06fe094a057c47b11121a241ad40a9802a01f204ec01500fa0054042802302c602742cf860307ba1a24444807901510276011808500a2058c2fb801504be027464a83dd018e1a244448887015300343f1817280a301440ca819b05f2120c23d802302c60f740bd81cc80a3067417b82f908f632741ad8122802b058c0118015010a08440284015802a08bc0424015810a084410b818d009e008c3648015022a0be4165837f06b102762aa8612810b021401180b6810b0be403e80cf0591008e04280230ae2220417b82d51235021607b802301ca02a405781db02ea06740cc847b0906061c0a18c1d022e1564039825f018e18e4197830a8047008c1c7402f88c6013a011c023005e066c24180f7001e039c090402f83b600bc60381a5078624ea017c2f905ee00bc344804b90f204d2017c04b049603da011c02f0046012e037838e8047120c23d80f703b6058c042800f00d6019c07385ef05f2008c025801d0ace15a4006804f0002021c086809d02f20602025c3d70286012a091c2cb009d03de0ed85bb019202a40ed83b501ee02cc60a810f0512019c0578125188e3192081c0c900ed029e00687c8808b0034388403f82a6053a017c3c90245009e21d824c80072504001897312d60e0402740039282029c0018977005e2334013804511ea040c095867905da25843058437059a12f401f8397129501164668027008a04ae19f896e808b25dc33c883712c100be053800301d600bc1968044820725dc4b988f512a600b42088154805f029c4bb802f080a10444b0883711e900be4b98003014e25dc01788f5005a19e40aa896109ba254a017c02f0332040c095415582aa0e7c11640a791b625cc0538940807f126424b803f06660c720aac36d06a5054e0bf83ad1771053e0c48bb480bf026c02f41378e8a0e943c0412183b605840758120826b0dcc02740a7870a013a04fc0410aa60d6a04dc135013e1d7c097888b1082026c09b800d0f860a7c42d87f30e62029c0ab866b1042216417486d4814f217414f885b0f4a0b242658a6881371cc40e7885b10ba166414f8835099214940538855102a053c3d282c9001e026a0a7c3a3066904de42e87f310be144c550409f826a00343e1885d053e032442d87f30dd601bc007883502ce027c264885f0a262da209ac135001a1f0a09ac0c910b61fcc398815510b216740d883a9026a20d41ec864d0cc2054c3af80b30dd6076c46a8057001e019c03583c31042027c0988561007a217c1778447026e153c2f385f50506053a0a9c73110b616741ec864f0ba6198c40a81530f4a0afc084415380ba0adc0a9413583620ea442d88590b3a1cc40eb87f300de13b4420875f025e222c232891f0c9a11e409a80970da606cc410862703aa123c55241b385d20aca09ac135096e217c0ac81b28363216c42c859d0192) (ReplayFast.packedGroup 6 0x3940768021003e00fc245814d02e2019405d826e807f03140088241000602cc17f803f018a007c0b8810100ca02ec0c2403f846200fa008c0c501ca02cc07680630156000c010805d002229bc024804f00be222c31f87b680bf007c10480c714de031407680e50006017c0538283047e043c5cb8cbf18aa041c0fc826a80bf0314059800300420ea4383871d0e4203c437c816f02d21c4a024c48b04620272008c05d018a039405980ed00c6000c01083a9054a012443a805f091608c4008833c80bf031405980030715004602482a50d7e122c0088231060a078c32581250c7a222c2ba809880bb031405980ab0162000c0398c1d00ca017410e81f702d9017606280b1015601cc60e806501ca02cc076806300060084537888b00ba111c008841902e2044404e405d818a039405980ed00c629bc05880ab00e63074032815900421afc04b80030752030c02e8875060a193423c817d009e1dac27182a117210176033873480831eac03887708007000c02080c50c720aa408481e080831fd4001c0210082000c00a812f00ba0c9403983570a5a017c456855300d2013c4458aa514fa0cf41c2810280bf13ec043405d802a000c010825b0b3e04a2001c0c50146031400180890251000e02083d100ea0ea4001805d0eb220cc40e883906ee0ab423280e680bb013c001807500fa017c02e807f17f101f6298812880bb000c01086bf00ea0ea402f807f012601f425280c30232192c31e805d069a036c06f84cd07461d2a049c0210d7e0ea439c87370df61c9c091859d07ca0ba40ad87330c9a154423c82d706ea05f203fc0210d7e0ea403f87390e6e1bec39381230b3a0f94174815b0e66192c1c88551059d01fe01086bf07521294325860100fa0a1408c827d0ed21d5c0d381230ec501f61d480210d7e129432684790a9204ec03e81b30ed2080c3b0407d9052080c411405f86261194091876880bb1da43ab812307121d8a001c0210d7e0ff402083d100ea1564062822907521fb43f787150d4a1a8c3a787e90ff61194181859d07ca193c325821f0c3a18f402f87fd02461fdc1b886450aa20d4402e851f00fa19fc26384f70d0a000c23f807f098a0d0a02ec07500821fbc3a7846500421afc3fd83e50c9618f41d4855907fa0f443f687150d4a1a8c02f87fd02460dc41a6801f01be2fe41d1836d0f3601744e5407d8a3e142c25f405f8c9e1a1c1bc84c9036e0ae42908523035501060a080c5012601042b8837f0876047c03e835b086e11dc09784d700bd0106049814100ea031400f82f905ea013c05b80eb0b3e0104039852d013e0d6c440835f086e11d400482b101350106334804081d7013c0498357018a0be419280eb08ee0d6a075c0c5048603f2049c093009d039e2ce81928127024c1ab80cf01ce111c1d940e785ce005406280890b3e01d41d480e70ff61fc43a787e90b3a13e40ad815f07221fdc23a888a81cf01d400a80c50112167c0a080e710a2209c3b387370366175c23c863d0c9a08cc22e886508ea017a073c07507520314044801500421afc2cf891f0c96193431e847901ce1cbc37d8727035e08cc04d84750e65039e1d48021002a1afc03a891f0c9618f42ce82e7018a02242cf81470eae1d74119876308ea04bc4458243002d02de01086bf07521eac05b891f0c9a1e7c3cd874b0e1211e40d94093818a013c1438243050e03141bf809281bf2dac59e836d169101d603a804e8177051408b407580ea0012044c2f506f501d604483570246005406280bb05ea01d205dc02104c61fe439a88250eca218c0ad84591956175c300863d18a208cc10d80ba81130054010812f013602243fc8021002a031407383570b3e096c11e80150042037c07383570b3e096c06282f5013604bc3b286bf104a06bc2eb86290bb6174c43484fd0e6a03241d482530d12213c075834d0f32005a075c393036a0542073c12f14ce037e06f813681a70cb40038268814b13ec62940418ca2246a019cb610a022d8a018c43b01220d742ef8655007a006400e8040804300840ef801f09c100860188021006202bc0198651012708fc48d4033846a00c606280e5006202cc07281df07aa0f4c00f8219047e090c480806304d202940198619045605ac1bb8092814b086448082690149024e5c680c701262caa052c1c30009024e280873e80d703dc3f840678eca04643fc4059800a0604021853501a5007e073801f02ba093a00fc04f001e019c07580e701de007c02c809308c5007e02780eb08c6003c033806b01ce03bc04983690136007c02c80a5080d040e11889f681ff1fcc13387a481e3045402740e98e9e1bec15d876881bf1aa408d811d0ea9018e01c80628037006c1fe86090555037609781bf14cd032e06585b881af033409340d3949a0e145dd40cd8a02020a063c0e9164d030e39b876702321fea053c0a704e9030614b827717060d945bb40b781821ea43a5845908d61e9c2a987a5016e08da060c4650e9502ee344884e815b1e5c3fd40358176060c01a80ad0182063c03240c1859202ec0c58183033219dc1ee80ad006a034c0c840bb80ee065c0c581990176031c1dc80c0815b02b405740bb806a062c08181308087010c00240b788fa22b2040c133010101ee1d8807a814f04941464041821a010203dc45900f5001e1cb83d70122)) (q (ReplayFast.packedGroup 5 0x94412980cb038206f400d8081011e01441a5400b8052025401d80af05c2002c1228251006a081c13d400b812a00a400a8049005a008c057800b0056032c0ff402d805202bc2be8164804700ec05682eb0f3e09740114029815e00b42be82e1006605dc11e802880670b842be802d012a02bc17f823d145a09440e08255052900b60578033048a08842be80fb001e00b2019c0af047e00dc0198258805b010405782ff00570cec005c7ab001a08fc11e8201171614045bb8a2b0056003c4da81c701b2002c0e4886b0cd22dec1c68060803f058c23e8033005e11cc0f383f904e208c4001801f00663004203804f00ae09ec38d802d00b6110a02bc30d0ede200c174882e803709a400d4055848600ba004c00901b9014600483368093002419140478012011a020c009060d00fe004807880770024187403980121bb2019c009193d00be00480bc805b002436c402380121b7a010c00907b500461ee80098012004200fc01f1145000e0018079048600841c3808a8043090c0018077006e0084533800d0f9617941ca803303c600e4017803b16762d1c01683170c1618dc01f802315d500fe1218003010a0b1a01dc00d019a2ce41b58b4480732dac0668b68805f000c1218021001a1f2c2f28037072a078c019807714ce156c59d8b47005a0c5c305863700462bac162833904fa2c3a011c00d01c5008601082430ba2084c00180e08043090c2e88219001a0ce402281f50d15000e001801f01e6090c062401f80de004200dc3490025004606280110006006c06480f905e5006e0628011000602ac058801b05a208ec14780d100aa050c05c83a10b5a0bca00dc0c5009e004409080138026000c06280c9003e03cc07c815d05a2006a00fc013003e08fc062401f80260314001891b0d121604346801b820a0042009c6c903d207aa008c0030022015c079801100ae000c0c6801100ae08fc12180090006013c0dc80ab0166246c105858701820b8c1bb40118022013c009815d047e0792009c0030535004600189da8013000c037834a800700242c585850afe000c062801f01aa13b4629806d05fe08740f480110a5a14ac0fe8073025a006c01d8b2b13562c8413286348023000c10e82ff003e0d5c0f080408013031400f84ed002200bc001803f004213a42478417007e004400180c500423314024800907a219a40a68244801300e4004801300461fd4002803f009200841eb801f0746034c3d080030142031400f80a505fe0cea024c03f00720e0c010801100060122011c357000a008c31c40498916129c027829106c101061328040807f0144008c0c50022090400180b305fe) (q (ReplayFast.packedGroup 4 0x1e0078218800700a401084af03da00b40018163000e02a4010804f003e118c0148021001e034a003c0210052000c00f804f002e001c29380128007000c04a8163005a002401483cf004211cc008803514ce164c074801b00f6219a008c163005a002401483cf004211cc01b8a670b2603a400d807b002a0aec3994003809e00b40b180030056008c0174003806200a41e7802108e612bc00184630022009c048835d03420062018c04f0042033c0018029005a11cc2d084af079e00c40b1802f9116005a015c0210052004412f8026804315c41d9802b0396058c014802100aa16841e7856b01ea013a010c02905a20082015c04b005e001401685a1006600ac14f4033800a00cc0d68638806700cc025813c806f00b40b1888a806b158c3fe40338b4206ec01982a30b4215ac026802d016a044c0fa80bf01fe0012019c52d03ea08d2017c2d3005b11f42d08163033e11f42b88881095206f4275402b8ad60bec05f402982c6013c14d8023803a00ba007c00f00460a2c027804300b2011c06b4023801e0a2c04a8052801f07a400740118732177c239801080030004009401d83d2002a000c135008a000419c401980320074046814b0079006e035872e802b00ec0f48338801300e4004400b82160b24057800b047a1a2404a857d05c2) (ReplayFast.packedGroup 1 0x16007400280250006000400e802501061bdc10883cf0116013c01f81ee800b003400a800703ea001400e868b0e21))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18063 : (runProg 6 (evenMask 217) (s18063,get4 s18063 0) p18063).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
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
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h44 h76 h82 h87 h88 h90 h96 h102 h108 h114 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u23 := (R u87 Z1129 87)
  have u49 := Z2507
  have u113 := Z2508
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u121 := (R u114 (R u113 Z2527 113) 114)
  have u97 := (R u114 (R u113 Z2528 113) 114)
  have u81 := (R u114 (R u113 Z2529 113) 114)
  have u50 := (R u114 Z2541 114)
  have u116 := (R u114 (R u113 (R u82 Z2571 82) 113) 114)
  have u118 := (R u114 (R u113 (R u82 Z2574 82) 113) 114)
  have u122 := (R u114 (R u113 (R u82 Z2576 82) 113) 114)
  have u98 := (R u114 (R u113 (R u82 Z2577 82) 113) 114)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s18063 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5542 u90 90) u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z975 24),(R Z6930 u118 118),(R u24 Z975 24),(R u24 Z975 24)⟩,Z2142,Z3589⟩,⟨⟨(R u1 Z213 1),Z5762,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1301,(R (R Z7135 u98 98) u118 118),Z1301,Z1301⟩,Z2390,Z3847⟩,⟨⟨(R u1 Z426 1),(R Z6256 u98 98),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z7486 u116 116) u118 118),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,(R u24 Z2872 24),(R Z4917 u76 76)⟩,⟨⟨Z697,(R (R Z6712 u118 118) u122 122),Z697,Z697⟩,⟨Z1941,(R Z7709 u116 116),Z1941,Z1941⟩,(R u127 Z3250 127),Z5174⟩⟩,⟨⟨⟨Z35,(R (R Z5656 u32 32) u96 96),Z35,Z35⟩,⟨(R u87 Z1051 87),(R Z6982 u98 98),(R u87 Z1051 87),(R u87 Z1051 87)⟩,(R Z2211 u44 44),Z3668⟩,⟨⟨Z270,(R Z5807 u102 102),Z270,Z270⟩,⟨(R Z1389 u95 95),(R (R (R Z7166 u44 44) u108 108) u122 122),(R Z1389 u95 95),(R Z1389 u95 95)⟩,(R u127 (R u79 Z2447 79) 127),Z4121⟩,⟨⟨Z481,Z6480,Z481,Z481⟩,⟨Z1796,(R Z7633 u98 98),Z1796,Z1796⟩,(R u63 Z3019 63),(R (R Z4978 u76 76) u90 90)⟩,⟨⟨Z719,Z6782,Z719,Z719⟩,⟨Z2016,(R (R (R Z7743 u44 44) u98 98) u108 108),Z2016,Z2016⟩,(R u127 Z3293 127),(R (R Z5258 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z5718 u32 32) u96 96) u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1110,(R (R Z7017 u44 44) u108 108),Z1110,Z1110⟩,Z2344,Z3737⟩,⟨⟨(R Z299 u102 102),(R Z5867 u120 120),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z7346,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,(R u49 Z2597 49),(R (R Z4773 u32 32) u96 96)⟩,⟨⟨(R u79 Z550 79),(R (R (R Z6551 u44 44) u98 98) u108 108),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1837,(R (R Z7662 u44 44) u108 108),Z1837,Z1837⟩,(R (R Z3119 u116 116) u122 122),(R (R Z5022 u76 76) u102 102)⟩,⟨⟨(R u79 Z748 79),(R Z6841 u98 98),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2045,(R (R (R Z7767 u98 98) u116 116) u122 122),Z2045,Z2045⟩,Z3372,(R (R Z5365 u32 32) u96 96)⟩⟩,⟨⟨⟨Z164,(R (R (R Z5740 u32 32) u96 96) u120 120),Z164,Z164⟩,⟨Z1235,(R (R Z7102 u44 44) u108 108),Z1235,Z1235⟩,Z2361,Z3773⟩,⟨⟨Z375,(R Z6095 u118 118),Z375,Z375⟩,⟨(R Z1496 u95 95),(R (R Z7396 u116 116) u122 122),(R Z1496 u95 95),(R Z1496 u95 95)⟩,Z2762,(R (R Z4849 u32 32) u96 96)⟩,⟨⟨(R u79 Z645 79),(R (R Z6655 u44 44) u108 108),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R (R Z1922 u97 97) u102 102) u117 117),(R Z7682 u116 116),(R (R (R Z1922 u97 97) u102 102) u117 117),(R (R (R Z1922 u97 97) u102 102) u117 117)⟩,Z3197,(R (R Z5142 u32 32) u96 96)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6873 u122 122),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2083,(R (R Z7831 u116 116) u122 122),Z2083,Z2083⟩,Z3460,(R Z5416 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5558 u90 90) u102 102),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u24 Z987 24),(R Z6944 u118 118),(R u24 Z987 24),(R u24 Z987 24)⟩,Z2146,Z3620⟩,⟨⟨(R u65 Z227 65),Z5775,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1311,(R (R Z7147 u44 44) u108 108),Z1311,Z1311⟩,Z2397,Z3861⟩,⟨⟨(R u65 Z441 65),Z6308,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7571,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2880,(R (R (R Z4926 u32 32) u76 76) u96 96)⟩,⟨⟨Z707,Z6736,Z707,Z707⟩,⟨Z1948,(R Z7720 u116 116),Z1948,Z1948⟩,(R u127 Z3255 127),Z5183⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5661 u32 32) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1076,(R Z6989 u116 116),Z1076,Z1076⟩,(R Z2236 u108 108),Z3680⟩,⟨⟨Z275,(R Z5813 u102 102),Z275,Z275⟩,⟨Z1394,(R (R Z7170 u116 116) u118 118),Z1394,Z1394⟩,Z2478,(R (R Z4611 u102 102) u120 120)⟩,⟨⟨Z503,Z6500,Z503,Z503⟩,⟨(R (R Z1815 u97 97) u115 115),Z7639,(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,(R u63 Z3037 63),(R (R Z4999 u76 76) u120 120)⟩,⟨⟨Z723,(R Z6816 u118 118),Z723,Z723⟩,⟨Z2030,(R (R Z7751 u98 98) u116 116),Z2030,Z2030⟩,Z3318,(R (R Z5264 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5723 u32 32) u96 96) u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1168 87),(R (R (R Z7028 u44 44) u108 108) u116 116),(R u87 Z1168 87),(R u87 Z1168 87)⟩,Z2349,Z3756⟩,⟨⟨(R u87 (R u79 Z334 79) 87),Z5980,(R u87 (R u79 Z334 79) 87),(R u87 (R u79 Z334 79) 87)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z7357 u44 44) u98 98) u108 108),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,Z2664,Z4789⟩,⟨⟨(R u79 Z557 79),Z6572,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R (R Z1868 u98 98) u108 108) u116 116),(R Z7666 u122 122),(R (R (R Z1868 u98 98) u108 108) u116 116),(R (R (R Z1868 u98 98) u108 108) u116 116)⟩,(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R Z5054 u76 76) u120 120)⟩,⟨⟨(R u79 Z755 79),(R (R Z6846 u98 98) u118 118),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2050,(R (R (R Z7788 u44 44) u108 108) u116 116),Z2050,Z2050⟩,Z3395,(R (R Z5369 u32 32) u96 96)⟩⟩,⟨⟨⟨Z174,(R (R (R Z5747 u32 32) u96 96) u120 120),Z174,Z174⟩,⟨Z1273,(R Z7115 u116 116),Z1273,Z1273⟩,Z2365,Z3795⟩,⟨⟨Z390,Z6120,Z390,Z390⟩,⟨Z1506,(R Z7431 u116 116),Z1506,Z1506⟩,Z2773,(R (R Z4855 u32 32) u96 96)⟩,⟨⟨(R u79 Z656 79),(R Z6672 u122 122),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1928,(R (R Z7686 u116 116) u122 122),Z1928,Z1928⟩,Z3219,(R (R Z5146 u32 32) u96 96)⟩,⟨⟨(R u114 (R u82 Z903 82) 114),(R (R Z6881 u116 116) u118 118),(R u114 (R u82 Z903 82) 114),(R u114 (R u82 Z903 82) 114)⟩,⟨Z2108,(R (R (R Z7836 u44 44) u108 108) u122 122),Z2108,Z2108⟩,Z3501,(R (R (R Z5521 u32 32) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5598 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u82 Z998 82),(R Z6972 u98 98),(R u82 Z998 82),(R u82 Z998 82)⟩,Z2156,Z3637⟩,⟨⟨(R u65 Z238 65),(R Z5783 u120 120),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1366,(R Z7155 u116 116),Z1366,Z1366⟩,Z2401,Z3873⟩,⟨⟨(R u65 Z450 65),Z6408,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1734,(R Z7577 u122 122),Z1734,Z1734⟩,Z2972,(R (R (R Z4941 u32 32) u76 76) u96 96)⟩,⟨⟨Z711,Z6742,Z711,Z711⟩,⟨Z1984,(R Z7728 u118 118),Z1984,Z1984⟩,(R u127 (R Z3263 u95 95) 127),(R Z5191 u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5702 u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1085,(R (R (R Z6996 u44 44) u98 98) u108 108),Z1085,Z1085⟩,Z2300,Z3690⟩,⟨⟨Z285,Z5845,Z285,Z285⟩,⟨Z1402,(R (R Z7302 u44 44) u108 108),Z1402,Z1402⟩,(R Z2503 u108 108),(R (R Z4737 u76 76) u90 90)⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z6520,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1821,(R Z7644 u98 98),Z1821,Z1821⟩,Z3071,(R (R (R Z5005 u32 32) u76 76) u96 96)⟩,⟨⟨(R u15 Z731 15),(R Z6829 u98 98),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2034,(R (R Z7756 u98 98) u116 116),Z2034,Z2034⟩,Z3326,(R (R Z5282 u102 102) u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5729 u32 32) u96 96) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R Z7034 u116 116) u118 118),(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,Z2353,Z3761⟩,⟨⟨(R u87 (R u79 Z343 79) 87),(R Z6023 u118 118),(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨Z1471,(R Z7380 u116 116),Z1471,Z1471⟩,(R Z2669 u50 50),Z4797⟩,⟨⟨(R Z588 u44 44),Z6608,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1879,(R Z7671 u118 118),Z1879,Z1879⟩,(R u63 Z3140 63),(R Z5105 u90 90)⟩,⟨⟨(R u15 Z760 15),(R (R Z6851 u44 44) u108 108),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2063,(R (R (R Z7809 u44 44) u108 108) u116 116),Z2063,Z2063⟩,Z3432,Z5375⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R (R Z5751 u32 32) u96 96) u120 120),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R (R Z1286 u81 81) u90 90) u121 121),(R Z7126 u118 118),(R (R (R Z1286 u81 81) u90 90) u121 121),(R (R (R Z1286 u81 81) u90 90) u121 121)⟩,Z2375,Z3813⟩,⟨⟨(R Z400 u88 88),Z6147,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1519,Z7437,Z1519,Z1519⟩,(R Z2778 u50 50),(R (R Z4873 u102 102) u120 120)⟩,⟨⟨(R u79 Z660 79),(R (R (R Z6680 u44 44) u108 108) u116 116),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1932,(R (R (R Z7692 u44 44) u98 98) u108 108),Z1932,Z1932⟩,(R (R Z3228 u118 118) u122 122),Z5151⟩,⟨⟨(R Z940 u23 23),(R Z6891 u98 98),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z2122,(R (R (R Z7844 u44 44) u108 108) u118 118),Z2122,Z2122⟩,Z3521,(R (R (R Z5534 u32 32) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5606 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1021 u88 88) u116 116),Z6978,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,(R (R Z2187 u98 98) u122 122),Z3644⟩,⟨⟨Z262,(R Z5797 u102 102),Z262,Z262⟩,⟨Z1376,(R Z7160 u116 116),Z1376,Z1376⟩,(R u63 (R u15 Z2421 15) 63),Z3879⟩,⟨⟨Z471,(R Z6448 u122 122),Z471,Z471⟩,⟨Z1765,(R (R Z7595 u98 98) u118 118),Z1765,Z1765⟩,(R Z2986 u50 50),(R (R (R Z4970 u76 76) u90 90) u102 102)⟩,⟨⟨Z715,(R Z6747 u122 122),Z715,Z715⟩,⟨Z2006,(R Z7734 u98 98),Z2006,Z2006⟩,(R u63 Z3269 63),(R Z5222 u90 90)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R (R Z5714 u32 32) u96 96) u120 120),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u24 Z1092 24),Z7009,(R u24 Z1092 24),(R u24 Z1092 24)⟩,Z2328,Z3716⟩,⟨⟨(R Z295 u102 102),Z5852,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1409,(R (R Z7338 u44 44) u108 108),Z1409,Z1409⟩,(R u49 Z2518 49),(R Z4754 u90 90)⟩,⟨⟨(R u15 Z518 15),(R Z6532 u122 122),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1828,(R (R Z7649 u98 98) u116 116),Z1828,Z1828⟩,(R Z3095 u44 44),(R (R (R Z5010 u32 32) u76 76) u96 96)⟩,⟨⟨(R u79 Z742 79),(R Z6837 u118 118),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2039,(R (R (R (R Z7761 u44 44) u98 98) u108 108) u118 118),Z2039,Z2039⟩,Z3351,(R (R Z5341 u32 32) u96 96)⟩⟩,⟨⟨⟨Z158,(R (R Z5734 u32 32) u96 96),Z158,Z158⟩,⟨(R u24 Z1195 24),(R Z7066 u118 118),(R u24 Z1195 24),(R u24 Z1195 24)⟩,Z2357,Z3765⟩,⟨⟨(R u24 Z365 24),Z6060,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1482,(R (R (R Z7390 u44 44) u108 108) u118 118),Z1482,Z1482⟩,(R u49 Z2706 49),(R Z4819 u90 90)⟩,⟨⟨Z618,(R Z6624 u118 118),Z618,Z618⟩,⟨Z1896,(R (R Z7678 u44 44) u108 108),Z1896,Z1896⟩,Z3177,(R (R Z5138 u32 32) u96 96)⟩,⟨⟨(R u15 Z767 15),(R Z6861 u118 118),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2078 u102 102),(R (R Z7817 u118 118) u122 122),(R Z2078 u102 102),(R Z2078 u102 102)⟩,Z3452,(R Z5389 u102 102)⟩⟩,⟨⟨⟨Z194,(R Z5755 u102 102),Z194,Z194⟩,⟨Z1294,(R Z7131 u98 98),Z1294,Z1294⟩,Z2381,Z3829⟩,⟨⟨Z406,Z6156,Z406,Z406⟩,⟨Z1546,(R Z7465 u116 116),Z1546,Z1546⟩,(R u63 Z2814 63),(R (R Z4907 u76 76) u90 90)⟩,⟨⟨Z693,(R (R (R Z6688 u44 44) u108 108) u122 122),Z693,Z693⟩,⟨Z1936,(R (R Z7696 u98 98) u122 122),Z1936,Z1936⟩,(R u63 Z3241 63),(R Z5161 u102 102)⟩,⟨⟨Z951,(R Z6899 u118 118),Z951,Z951⟩,⟨(R (R Z2134 u97 97) u121 121),(R (R (R (R Z7848 u44 44) u108 108) u118 118) u122 122),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,Z3553,(R (R (R Z5538 u32 32) u90 90) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5544 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z976 24),Z6934,(R u24 Z976 24),(R u24 Z976 24)⟩,Z2143,Z3595⟩,⟨⟨(R u65 Z221 65),Z5764,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1304,(R (R Z7136 u98 98) u122 122),Z1304,Z1304⟩,Z2393,Z3848⟩,⟨⟨(R u65 Z434 65),Z6264,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z7487 u116 116) u122 122),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u24 Z2875 24),(R (R Z4918 u76 76) u120 120)⟩,⟨⟨Z702,Z6719,Z702,Z702⟩,⟨Z1942,(R Z7710 u118 118),Z1942,Z1942⟩,(R u127 Z3251 127),Z5176⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5657 u32 32) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z1052 87),Z6983,(R u87 Z1052 87),(R u87 Z1052 87)⟩,(R Z2212 u44 44),Z3671⟩,⟨⟨Z271,(R (R Z5808 u102 102) u120 120),Z271,Z271⟩,⟨(R Z1390 u95 95),(R Z7167 u116 116),(R Z1390 u95 95),(R Z1390 u95 95)⟩,Z2454,(R (R (R Z4377 u32 32) u90 90) u96 96)⟩,⟨⟨Z483,(R Z6488 u118 118),Z483,Z483⟩,⟨(R (R Z1812 u97 97) u115 115),Z7635,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,(R u63 Z3023 63),(R (R (R Z4980 u32 32) u76 76) u96 96)⟩,⟨⟨Z720,(R (R Z6788 u44 44) u108 108),Z720,Z720⟩,⟨Z2027,(R Z7744 u98 98),Z2027,Z2027⟩,(R u127 Z3296 127),(R (R (R Z5259 u32 32) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5720 u32 32) u96 96) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u82 Z1119 82),(R Z7019 u116 116),(R u82 Z1119 82),(R u82 Z1119 82)⟩,Z2345,Z3738⟩,⟨⟨(R u15 Z309 15),(R Z5870 u120 120),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z7348 u44 44) u108 108),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,(R u49 Z2598 49),(R Z4781 u120 120)⟩,⟨⟨(R u79 Z551 79),(R (R (R Z6552 u44 44) u98 98) u108 108),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1839 u44 44),Z7663,(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R (R Z3120 u108 108) u122 122),(R (R (R Z5026 u76 76) u102 102) u120 120)⟩,⟨⟨(R u79 Z750 79),(R Z6842 u98 98),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2046,(R (R (R Z7768 u98 98) u118 118) u122 122),Z2046,Z2046⟩,Z3375,(R (R Z5366 u32 32) u96 96)⟩⟩,⟨⟨⟨Z165,(R (R Z5743 u32 32) u96 96),Z165,Z165⟩,⟨Z1236,Z7107,Z1236,Z1236⟩,Z2362,Z3774⟩,⟨⟨Z380,(R Z6096 u118 118),Z380,Z380⟩,⟨(R Z1497 u95 95),(R (R Z7397 u118 118) u122 122),(R Z1497 u95 95),(R Z1497 u95 95)⟩,Z2767,(R (R (R Z4850 u32 32) u96 96) u102 102)⟩,⟨⟨(R u79 Z646 79),(R (R Z6656 u44 44) u108 108),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z7683 u118 118),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,Z3200,(R (R Z5143 u32 32) u96 96)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z6875 u44 44) u108 108) u116 116),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2084,(R (R Z7832 u118 118) u122 122),Z2084,Z2084⟩,Z3467,Z5417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z5568 u90 90),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z988 24),Z6959,(R u24 Z988 24),(R u24 Z988 24)⟩,Z2153,Z3632⟩,⟨⟨(R u65 Z232 65),(R Z5776 u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1314 u18 18),Z7148,(R Z1314 u18 18),(R Z1314 u18 18)⟩,(R Z2398 u102 102),Z3863⟩,⟨⟨(R u65 Z446 65),Z6320,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7573 u44 44) u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2920 49),(R (R Z4928 u76 76) u102 102)⟩,⟨⟨Z708,Z6737,Z708,Z708⟩,⟨Z1950,(R (R (R Z7724 u44 44) u108 108) u116 116),Z1950,Z1950⟩,(R u127 Z3257 127),Z5186⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5662 u32 32) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1078 24),(R Z6990 u118 118),(R u24 Z1078 24),(R u24 Z1078 24)⟩,(R Z2238 u108 108),Z3683⟩,⟨⟨Z276,(R (R Z5815 u102 102) u120 120),Z276,Z276⟩,⟨Z1396,(R (R Z7171 u116 116) u122 122),Z1396,Z1396⟩,(R Z2479 u44 44),(R Z4617 u102 102)⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z6504,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R (R Z1817 u97 97) u115 115),(R Z7640 u116 116),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,(R u127 Z3050 127),(R (R (R Z5002 u32 32) u76 76) u96 96)⟩,⟨⟨(R u15 Z726 15),Z6818,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2031,(R (R Z7752 u98 98) u118 118),Z2031,Z2031⟩,Z3320,(R (R (R Z5265 u32 32) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5724 u32 32) u96 96) u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1171 87),(R (R (R Z7029 u44 44) u108 108) u118 118),(R u87 Z1171 87),(R u87 Z1171 87)⟩,Z2350,Z3758⟩,⟨⟨(R u79 Z335 79),Z5988,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1447,(R (R Z7360 u98 98) u118 118),Z1447,Z1447⟩,Z2665,(R Z4790 u102 102)⟩,⟨⟨(R Z562 u76 76),(R (R Z6583 u44 44) u108 108),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R (R Z1870 u98 98) u108 108) u116 116),(R (R Z7668 u44 44) u108 108),(R (R (R Z1870 u98 98) u108 108) u116 116),(R (R (R Z1870 u98 98) u108 108) u116 116)⟩,Z3124,(R (R Z5062 u32 32) u96 96)⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R Z6847 u98 98) u122 122),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z2051,(R (R (R Z7789 u44 44) u108 108) u118 118),Z2051,Z2051⟩,Z3417,(R (R (R Z5370 u32 32) u96 96) u120 120)⟩⟩,⟨⟨⟨Z179,(R (R Z5748 u32 32) u96 96),Z179,Z179⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z7116 u118 118),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,Z2366,Z3799⟩,⟨⟨Z392,Z6136,Z392,Z392⟩,⟨Z1507,(R Z7432 u118 118),Z1507,Z1507⟩,(R Z2774 u50 50),(R (R (R Z4856 u32 32) u96 96) u120 120)⟩,⟨⟨(R u79 Z657 79),(R (R Z6675 u44 44) u108 108),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1929,(R (R Z7687 u118 118) u122 122),Z1929,Z1929⟩,(R (R Z3224 u118 118) u122 122),(R (R Z5147 u32 32) u96 96)⟩,⟨⟨(R u114 (R u82 Z906 82) 114),(R (R Z6882 u116 116) u122 122),(R u114 (R u82 Z906 82) 114),(R u114 (R u82 Z906 82) 114)⟩,⟨Z2110,(R Z7839 u122 122),Z2110,Z2110⟩,Z3505,(R (R Z5529 u90 90) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5599 u32 32) u96 96) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u82 Z999 82),Z6974,(R u82 Z999 82),(R u82 Z999 82)⟩,Z2169,Z3639⟩,⟨⟨(R u65 Z239 65),(R Z5786 u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1369,(R Z7156 u118 118),Z1369,Z1369⟩,(R u63 (R u15 Z2411 15) 63),Z3874⟩,⟨⟨(R u65 Z452 65),Z6428,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1735 u50 50),(R (R Z7583 u44 44) u108 108),(R Z1735 u50 50),(R Z1735 u50 50)⟩,Z2978,(R (R Z4967 u76 76) u90 90)⟩,⟨⟨Z712,Z6744,Z712,Z712⟩,⟨Z2001,(R (R Z7730 u116 116) u118 118),Z2001,Z2001⟩,Z3264,(R (R Z5197 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R (R Z5708 u32 32) u96 96) u102 102),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1086,(R Z6997 u98 98),Z1086,Z1086⟩,Z2318,Z3697⟩,⟨⟨Z287,(R Z5847 u120 120),Z287,Z287⟩,⟨Z1403,(R Z7304 u116 116),Z1403,Z1403⟩,(R Z2505 u108 108),(R (R (R Z4740 u32 32) u76 76) u96 96)⟩,⟨⟨(R Z510 u90 90),(R Z6525 u118 118),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1822,(R Z7645 u98 98),Z1822,Z1822⟩,Z3082,(R (R (R Z5007 u32 32) u76 76) u96 96)⟩,⟨⟨(R u15 Z732 15),Z6832,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2035,(R (R Z7758 u98 98) u122 122),Z2035,Z2035⟩,Z3327,(R Z5311 u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5730 u32 32) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R Z7035 u116 116) u122 122),(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,Z2354,Z3762⟩,⟨⟨(R u87 (R u79 Z346 79) 87),(R Z6028 u122 122),(R u87 (R u79 Z346 79) 87),(R u87 (R u79 Z346 79) 87)⟩,⟨Z1478,(R Z7381 u118 118),Z1478,Z1478⟩,(R Z2670 u50 50),Z4798⟩,⟨⟨(R Z589 u44 44),(R (R Z6611 u44 44) u108 108),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1892,(R Z7672 u122 122),Z1892,Z1892⟩,(R u127 Z3153 127),(R (R Z5106 u90 90) u102 102)⟩,⟨⟨(R u15 Z762 15),(R Z6853 u116 116),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2065,(R (R (R Z7810 u44 44) u108 108) u118 118),Z2065,Z2065⟩,Z3434,(R Z5379 u120 120)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z5752 u32 32) u96 96),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R Z1287 u81 81) u121 121),(R Z7127 u122 122),(R (R Z1287 u81 81) u121 121),(R (R Z1287 u81 81) u121 121)⟩,Z2377,Z3816⟩,⟨⟨(R Z402 u88 88),Z6148,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1534,(R Z7441 u116 116),Z1534,Z1534⟩,(R Z2779 u50 50),(R Z4886 u120 120)⟩,⟨⟨Z669,(R (R (R Z6683 u44 44) u108 108) u118 118),Z669,Z669⟩,⟨Z1933,(R Z7693 u98 98),Z1933,Z1933⟩,(R (R Z3229 u118 118) u122 122),(R Z5154 u120 120)⟩,⟨⟨Z941,Z6893,Z941,Z941⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R (R Z7845 u44 44) u108 108) u122 122),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3524,(R (R (R Z5535 u32 32) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5650 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,(R Z6979 u116 116),Z1023,Z1023⟩,(R (R (R Z2188 u98 98) u108 108) u122 122),Z3651⟩,⟨⟨Z267,(R Z5798 u102 102),Z267,Z267⟩,⟨Z1377,(R Z7162 u122 122),Z1377,Z1377⟩,(R u127 (R u79 Z2437 79) 127),Z3881⟩,⟨⟨Z472,(R (R Z6473 u44 44) u108 108),Z472,Z472⟩,⟨Z1786,(R Z7610 u118 118),Z1786,Z1786⟩,(R Z2989 u50 50),(R (R Z4972 u76 76) u90 90)⟩,⟨⟨Z716,Z6768,Z716,Z716⟩,⟨Z2007,(R (R (R Z7736 u44 44) u98 98) u108 108),Z2007,Z2007⟩,(R u63 Z3270 63),(R (R (R Z5224 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨Z88,(R (R Z5715 u32 32) u96 96),Z88,Z88⟩,⟨Z1096,(R (R Z7011 u44 44) u108 108),Z1096,Z1096⟩,Z2329,Z3719⟩,⟨⟨(R Z296 u102 102),Z5853,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1410,(R Z7341 u118 118),Z1410,Z1410⟩,(R u49 Z2521 49),(R (R Z4757 u32 32) u96 96)⟩,⟨⟨(R u15 Z519 15),(R Z6536 u98 98),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1830,(R (R Z7650 u98 98) u118 118),Z1830,Z1830⟩,(R Z3096 u44 44),(R (R Z5012 u76 76) u102 102)⟩,⟨⟨(R u79 Z743 79),(R Z6838 u122 122),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2041,(R (R (R (R Z7762 u44 44) u98 98) u108 108) u122 122),Z2041,Z2041⟩,Z3352,(R Z5354 u102 102)⟩⟩,⟨⟨⟨Z159,(R (R (R Z5735 u32 32) u96 96) u120 120),Z159,Z159⟩,⟨(R u24 Z1198 24),(R Z7080 u118 118),(R u24 Z1198 24),(R u24 Z1198 24)⟩,Z2358,Z3767⟩,⟨⟨Z366,(R (R Z6083 u44 44) u108 108),Z366,Z366⟩,⟨Z1491,(R (R (R Z7391 u44 44) u108 108) u122 122),Z1491,Z1491⟩,(R u49 Z2707 49),(R (R Z4823 u90 90) u120 120)⟩,⟨⟨(R u15 Z621 15),(R Z6628 u122 122),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R (R Z1918 u97 97) u102 102) u117 117),(R (R (R Z7679 u44 44) u108 108) u116 116),(R (R (R Z1918 u97 97) u102 102) u117 117),(R (R (R Z1918 u97 97) u102 102) u117 117)⟩,Z3194,(R (R (R Z5139 u32 32) u96 96) u102 102)⟩,⟨⟨(R u79 Z786 79),(R (R Z6864 u44 44) u108 108),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z2079 u102 102) u120 120),(R (R (R Z7824 u44 44) u108 108) u116 116),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,Z3454,(R Z5400 u120 120)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5757 u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1295,(R (R (R Z7132 u44 44) u98 98) u108 108),Z1295,Z1295⟩,Z2384,Z3830⟩,⟨⟨(R u1 Z414 1),(R Z6163 u118 118),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z7471 u116 116),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,(R u127 (R u87 Z2852 87) 127),(R (R (R Z4910 u32 32) u76 76) u96 96)⟩,⟨⟨Z694,(R Z6695 u118 118),Z694,Z694⟩,⟨Z1937,(R Z7703 u118 118),Z1937,Z1937⟩,(R u63 Z3247 63),(R (R Z5162 u102 102) u120 120)⟩,⟨⟨(R u87 Z960 87),Z6920,(R u87 Z960 87),(R u87 Z960 87)⟩,⟨(R (R Z2135 u97 97) u121 121),(R (R Z7849 u116 116) u118 118),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,Z3566,(R (R (R (R Z5539 u32 32) u90 90) u96 96) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5552 u90 90) u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 Z977 24),Z6935,(R u24 Z977 24),(R u24 Z977 24)⟩,Z2144,Z3596⟩,⟨⟨(R u65 Z225 65),(R Z5765 u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1307,(R (R Z7140 u44 44) u108 108),Z1307,Z1307⟩,(R Z2395 u102 102),Z3854⟩,⟨⟨(R u65 Z437 65),(R (R Z6276 u44 44) u108 108),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z7488 u118 118) u122 122),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u24 Z2877 24),(R Z4919 u76 76)⟩,⟨⟨Z705,Z6720,Z705,Z705⟩,⟨Z1943,(R Z7715 u116 116),Z1943,Z1943⟩,(R u127 Z3253 127),Z5177⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5659 u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1063 87),Z6984,(R u87 Z1063 87),(R u87 Z1063 87)⟩,(R Z2214 u44 44),Z3672⟩,⟨⟨Z272,(R Z5810 u102 102),Z272,Z272⟩,⟨(R Z1392 u95 95),(R Z7168 u118 118),(R Z1392 u95 95),(R Z1392 u95 95)⟩,(R Z2476 u44 44),(R (R (R Z4379 u32 32) u90 90) u96 96)⟩,⟨⟨Z484,(R Z6492 u122 122),Z484,Z484⟩,⟨(R Z1813 u97 97),Z7637,(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R u63 Z3024 63),(R (R Z4988 u76 76) u120 120)⟩,⟨⟨Z721,(R Z6791 u118 118),Z721,Z721⟩,⟨Z2028,(R (R Z7746 u98 98) u118 118),Z2028,Z2028⟩,(R (R Z3316 u96 96) u120 120),(R (R Z5261 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5721 u32 32) u96 96) u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z7020 u118 118),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,Z2347,Z3739⟩,⟨⟨(R u79 Z328 79),(R Z5872 u120 120),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z7350 u116 116),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,(R u49 Z2608 49),(R Z4785 u90 90)⟩,⟨⟨(R u79 Z555 79),(R (R Z6564 u98 98) u118 118),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1851,(R Z7664 u116 116),Z1851,Z1851⟩,(R (R (R Z3121 u108 108) u116 116) u122 122),(R Z5038 u76 76)⟩,⟨⟨(R u79 Z751 79),(R (R (R Z6843 u44 44) u98 98) u108 108),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2047,(R (R Z7777 u44 44) u108 108),Z2047,Z2047⟩,Z3378,(R (R Z5367 u32 32) u96 96)⟩⟩,⟨⟨⟨Z167,(R (R (R Z5744 u32 32) u96 96) u120 120),Z167,Z167⟩,⟨Z1259,Z7111,Z1259,Z1259⟩,Z2363,Z3793⟩,⟨⟨Z383,(R Z6100 u122 122),Z383,Z383⟩,⟨(R Z1499 u95 95),(R Z7421 u118 118),(R Z1499 u95 95),(R Z1499 u95 95)⟩,Z2768,(R (R Z4851 u32 32) u96 96)⟩,⟨⟨(R u79 Z647 79),(R Z6667 u118 118),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1925,(R Z7684 u122 122),Z1925,Z1925⟩,Z3201,(R (R Z5144 u32 32) u96 96)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z6876 u44 44) u108 108) u118 118),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2104,(R (R Z7833 u44 44) u108 108),Z2104,Z2104⟩,Z3498,(R (R (R Z5510 u32 32) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5574 u90 90) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u24 Z989 24),(R Z6969 u118 118),(R u24 Z989 24),(R u24 Z989 24)⟩,Z2154,Z3633⟩,⟨⟨(R u65 Z233 65),Z5777,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1341,(R Z7150 u118 118),Z1341,Z1341⟩,(R Z2399 u102 102),Z3866⟩,⟨⟨(R u65 Z447 65),(R (R Z6332 u44 44) u108 108),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7574,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2921 49),(R (R Z4934 u76 76) u120 120)⟩,⟨⟨Z709,(R Z6738 u98 98),Z709,Z709⟩,⟨Z1977,(R (R (R Z7725 u44 44) u108 108) u118 118),Z1977,Z1977⟩,(R u127 Z3258 127),(R Z5187 u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5663 u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1079 24),(R Z6993 u98 98),(R u24 Z1079 24),(R u24 Z1079 24)⟩,(R Z2240 u108 108),Z3684⟩,⟨⟨Z281,(R Z5832 u120 120),Z281,Z281⟩,⟨Z1397,(R (R Z7172 u118 118) u122 122),Z1397,Z1397⟩,Z2494,(R Z4661 u120 120)⟩,⟨⟨(R Z507 u76 76),Z6512,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1818,(R Z7641 u118 118),Z1818,Z1818⟩,(R u127 Z3051 127),(R (R (R (R Z5003 u32 32) u76 76) u96 96) u102 102)⟩,⟨⟨(R u15 Z727 15),(R (R Z6824 u44 44) u108 108),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2032,(R (R (R Z7754 u44 44) u98 98) u108 108),Z2032,Z2032⟩,Z3322,(R (R Z5266 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5725 u32 32) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1174 87),(R (R (R Z7030 u44 44) u108 108) u122 122),(R u87 Z1174 87),(R u87 Z1174 87)⟩,Z2351,Z3759⟩,⟨⟨(R u87 (R u79 Z340 79) 87),(R (R Z6011 u44 44) u108 108),(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨Z1452,(R Z7375 u118 118),Z1452,Z1452⟩,Z2666,Z4795⟩,⟨⟨Z579,(R (R Z6584 u44 44) u108 108),Z579,Z579⟩,⟨Z1871,Z7669,Z1871,Z1871⟩,(R u63 Z3127 63),(R (R Z5077 u32 32) u96 96)⟩,⟨⟨Z758,Z6848,Z758,Z758⟩,⟨Z2053,(R Z7801 u118 118),Z2053,Z2053⟩,Z3418,(R (R Z5371 u32 32) u96 96)⟩⟩,⟨⟨⟨Z180,(R (R Z5749 u32 32) u96 96),Z180,Z180⟩,⟨(R (R (R Z1283 u81 81) u90 90) u121 121),(R Z7117 u122 122),(R (R (R Z1283 u81 81) u90 90) u121 121),(R (R (R Z1283 u81 81) u90 90) u121 121)⟩,Z2367,Z3810⟩,⟨⟨Z394,Z6139,Z394,Z394⟩,⟨Z1510,(R Z7434 u98 98),Z1510,Z1510⟩,(R Z2775 u50 50),(R (R Z4857 u32 32) u96 96)⟩,⟨⟨(R u79 Z658 79),(R (R Z6676 u44 44) u108 108),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1930,(R Z7689 u98 98),Z1930,Z1930⟩,(R (R Z3225 u118 118) u122 122),(R Z5148 u102 102)⟩,⟨⟨(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R Z6883 u118 118) u122 122),(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,⟨Z2113,(R (R Z7840 u116 116) u118 118),Z2113,Z2113⟩,Z3517,(R (R (R Z5532 u32 32) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5601 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1004,Z6975,Z1004,Z1004⟩,(R (R (R Z2183 u98 98) u108 108) u122 122),Z3641⟩,⟨⟨Z244,(R Z5792 u102 102),Z244,Z244⟩,⟨Z1370,(R (R Z7158 u44 44) u108 108),Z1370,Z1370⟩,(R u63 (R u15 Z2417 15) 63),Z3875⟩,⟨⟨Z455,(R (R Z6432 u44 44) u108 108),Z455,Z455⟩,⟨(R Z1736 u50 50),(R Z7586 u118 118),(R Z1736 u50 50),(R Z1736 u50 50)⟩,Z2981,(R (R (R (R Z4968 u32 32) u76 76) u90 90) u96 96)⟩,⟨⟨Z713,(R Z6745 u116 116),Z713,Z713⟩,⟨Z2002,(R (R Z7731 u116 116) u122 122),Z2002,Z2002⟩,(R u63 Z3266 63),Z5198⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5710 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1090 24),(R (R Z6999 u98 98) u118 118),(R u24 Z1090 24),(R u24 Z1090 24)⟩,Z2319,Z3699⟩,⟨⟨Z290,Z5848,Z290,Z290⟩,⟨Z1404,(R Z7305 u118 118),Z1404,Z1404⟩,(R u49 Z2514 49),(R Z4744 u76 76)⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z6527 u118 118),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1824,(R (R (R Z7647 u44 44) u98 98) u108 108),Z1824,Z1824⟩,Z3086,(R (R (R Z5008 u32 32) u76 76) u96 96)⟩,⟨⟨(R u15 Z735 15),(R (R Z6834 u44 44) u108 108),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2036,(R (R (R Z7759 u44 44) u98 98) u108 108),Z2036,Z2036⟩,Z3333,(R (R (R Z5329 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5732 u32 32) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R Z7036 u118 118) u122 122),(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,Z2355,Z3763⟩,⟨⟨Z353,Z6032,Z353,Z353⟩,⟨Z1480,(R (R Z7383 u44 44) u108 108),Z1480,Z1480⟩,(R Z2671 u50 50),(R Z4813 u90 90)⟩,⟨⟨(R Z590 u44 44),(R (R Z6612 u44 44) u108 108),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1893,(R (R Z7673 u44 44) u108 108),Z1893,Z1893⟩,(R u127 Z3154 127),(R Z5111 u90 90)⟩,⟨⟨(R u15 Z763 15),(R (R Z6858 u44 44) u108 108),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2074,(R Z7813 u118 118),Z2074,Z2074⟩,Z3437,(R Z5386 u102 102)⟩⟩,⟨⟨⟨Z190,(R Z5753 u102 102),Z190,Z190⟩,⟨Z1291,(R Z7128 u98 98),Z1291,Z1291⟩,Z2378,Z3817⟩,⟨⟨(R Z403 u88 88),(R (R Z6151 u44 44) u108 108),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1535,(R Z7442 u118 118),Z1535,Z1535⟩,Z2806,(R Z4901 u120 120)⟩,⟨⟨Z671,(R (R (R Z6684 u44 44) u108 108) u118 118),Z671,Z671⟩,⟨Z1934,(R (R Z7694 u98 98) u116 116),Z1934,Z1934⟩,(R u63 Z3233 63),(R Z5158 u102 102)⟩,⟨⟨(R u87 Z948 87),(R (R Z6896 u44 44) u108 108),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R Z2131 u97 97),(R (R (R (R Z7846 u44 44) u108 108) u116 116) u118 118),(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z3546,(R (R (R Z5536 u32 32) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5653 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1046 u23 23),(R Z6980 u118 118),(R Z1046 u23 23),(R Z1046 u23 23)⟩,Z2189,Z3654⟩,⟨⟨Z268,(R (R Z5799 u102 102) u120 120),Z268,Z268⟩,⟨Z1382,(R (R (R Z7164 u44 44) u108 108) u116 116),Z1382,Z1382⟩,(R u127 (R u79 Z2443 79) 127),Z3885⟩,⟨⟨Z475,(R (R Z6475 u44 44) u108 108),Z475,Z475⟩,⟨Z1787,(R Z7616 u118 118),Z1787,Z1787⟩,(R Z2990 u50 50),(R (R Z4975 u76 76) u90 90)⟩,⟨⟨Z717,(R (R Z6774 u44 44) u108 108),Z717,Z717⟩,⟨Z2009,(R (R Z7738 u98 98) u116 116),Z2009,Z2009⟩,(R u63 Z3272 63),(R (R Z5236 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5716 u32 32) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u82 Z1107 82),Z7012,(R u82 Z1107 82),(R u82 Z1107 82)⟩,Z2330,Z3733⟩,⟨⟨(R Z297 u102 102),(R Z5861 u120 120),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1414,(R Z7343 u98 98),Z1414,Z1414⟩,(R u49 Z2522 49),Z4761⟩,⟨⟨(R u15 Z525 15),(R Z6540 u98 98),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1831,(R (R Z7651 u98 98) u122 122),Z1831,Z1831⟩,(R Z3097 u44 44),(R Z5014 u76 76)⟩,⟨⟨(R u79 Z744 79),(R Z6839 u98 98),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2042,(R (R Z7764 u98 98) u118 118),Z2042,Z2042⟩,Z3357,(R (R Z5363 u32 32) u96 96)⟩⟩,⟨⟨⟨Z161,(R (R Z5736 u32 32) u96 96),Z161,Z161⟩,⟨(R u24 Z1201 24),Z7095,(R u24 Z1201 24),(R u24 Z1201 24)⟩,Z2359,Z3769⟩,⟨⟨(R u24 Z369 24),(R (R Z6084 u44 44) u108 108),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R Z1494 u95 95),(R Z7393 u118 118),(R Z1494 u95 95),(R Z1494 u95 95)⟩,(R u49 Z2719 49),(R (R Z4827 u32 32) u96 96)⟩,⟨⟨(R u15 Z622 15),(R (R Z6635 u44 44) u108 108),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1919 u97 97) u102 102),(R (R (R Z7680 u44 44) u108 108) u118 118),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,Z3195,(R (R Z5140 u32 32) u96 96)⟩,⟨⟨(R u79 Z788 79),(R Z6866 u116 116),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z2080 u102 102) u120 120),(R (R (R Z7825 u44 44) u108 108) u118 118),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,Z3456,Z5401⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5758 u102 102) u120 120),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1298,(R Z7133 u98 98),Z1298,Z1298⟩,Z2386,Z3831⟩,⟨⟨(R u1 Z415 1),(R Z6164 u118 118),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z7472 u118 118),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,(R u24 Z2863 24),(R Z4911 u76 76)⟩,⟨⟨Z695,(R Z6696 u118 118),Z695,Z695⟩,⟨Z1938,Z7705,Z1938,Z1938⟩,(R u127 Z3248 127),(R Z5164 u102 102)⟩,⟨⟨(R (R Z967 u81 81) u115 115),Z6921,(R (R Z967 u81 81) u115 115),(R (R Z967 u81 81) u115 115)⟩,⟨Z2136,(R (R Z7851 u118 118) u122 122),Z2136,Z2136⟩,Z3575,(R (R (R Z5540 u32 32) u90 90) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5556 u90 90) u102 102) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z980,(R Z6943 u116 116),Z980,Z980⟩,Z2145,Z3613⟩,⟨⟨(R u65 Z226 65),Z5774,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1309 u18 18),(R Z7142 u116 116),(R Z1309 u18 18),(R Z1309 u18 18)⟩,(R Z2396 u102 102),Z3860⟩,⟨⟨(R u65 Z440 65),(R Z6292 u122 122),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7567,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u24 Z2878 24),(R (R Z4923 u76 76) u90 90)⟩,⟨⟨Z706,(R Z6729 u118 118),Z706,Z706⟩,⟨Z1944,(R Z7716 u118 118),Z1944,Z1944⟩,(R u127 Z3254 127),(R Z5180 u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5660 u32 32) u96 96) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1074 u81 81) u117 117),Z6985,(R (R Z1074 u81 81) u117 117),(R (R Z1074 u81 81) u117 117)⟩,Z2230,Z3677⟩,⟨⟨Z273,(R (R Z5811 u102 102) u120 120),Z273,Z273⟩,⟨(R Z1393 u95 95),(R Z7169 u122 122),(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R Z2477 u44 44),(R (R Z4609 u102 102) u120 120)⟩,⟨⟨Z492,(R Z6496 u98 98),Z492,Z492⟩,⟨(R (R Z1814 u97 97) u115 115),(R (R Z7638 u44 44) u108 108),(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,(R u63 Z3025 63),(R (R (R Z4991 u32 32) u76 76) u96 96)⟩,⟨⟨Z722,Z6807,Z722,Z722⟩,⟨Z2029,(R (R (R Z7749 u44 44) u98 98) u108 108),Z2029,Z2029⟩,Z3317,(R (R Z5263 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R (R Z5722 u32 32) u96 96) u102 102) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1167 87),(R (R Z7027 u44 44) u108 108),(R u87 Z1167 87),(R u87 Z1167 87)⟩,Z2348,Z3741⟩,⟨⟨(R u79 Z331 79),(R (R Z5934 u44 44) u108 108),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z7351 u118 118),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,Z2653,(R (R Z4788 u32 32) u96 96)⟩,⟨⟨(R u79 Z556 79),(R (R Z6568 u98 98) u122 122),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R (R Z1865 u98 98) u108 108) u116 116),(R Z7665 u118 118),(R (R (R Z1865 u98 98) u108 108) u116 116),(R (R (R Z1865 u98 98) u108 108) u116 116)⟩,(R (R Z3122 u108 108) u116 116),(R Z5040 u76 76)⟩,⟨⟨(R u79 Z753 79),(R (R Z6845 u98 98) u116 116),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2048,(R Z7779 u116 116),Z2048,Z2048⟩,Z3380,(R (R Z5368 u32 32) u96 96)⟩⟩,⟨⟨⟨Z173,(R (R Z5745 u32 32) u96 96),Z173,Z173⟩,⟨Z1260,(R (R Z7113 u44 44) u108 108),Z1260,Z1260⟩,Z2364,Z3794⟩,⟨⟨Z386,Z6108,Z386,Z386⟩,⟨Z1500,(R (R Z7429 u44 44) u108 108),Z1500,Z1500⟩,Z2769,(R (R Z4852 u32 32) u96 96)⟩,⟨⟨(R u79 Z648 79),(R Z6668 u118 118),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1927,(R (R Z7685 u116 116) u118 118),Z1927,Z1927⟩,Z3213,(R (R (R Z5145 u32 32) u96 96) u120 120)⟩,⟨⟨(R u82 Z902 82),(R Z6878 u116 116),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z2107,(R (R (R Z7834 u44 44) u108 108) u116 116),Z2107,Z2107⟩,Z3500,(R (R Z5518 u90 90) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5581 u90 90) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z990,Z6971,Z990,Z990⟩,Z2155,Z3635⟩,⟨⟨(R u65 Z237 65),(R Z5780 u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1364,(R (R Z7153 u44 44) u108 108),Z1364,Z1364⟩,(R Z2400 u102 102),Z3868⟩,⟨⟨(R u65 Z449 65),(R Z6348 u122 122),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1733 u50 50),(R Z7576 u118 118),(R Z1733 u50 50),(R Z1733 u50 50)⟩,(R u49 Z2930 49),(R Z4936 u76 76)⟩,⟨⟨Z710,Z6739,Z710,Z710⟩,⟨Z1978,(R (R (R Z7726 u44 44) u108 108) u122 122),Z1978,Z1978⟩,(R u127 Z3260 127),Z5189⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5665,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1080 24),(R Z6994 u98 98),(R u24 Z1080 24),(R u24 Z1080 24)⟩,Z2295,Z3689⟩,⟨⟨Z284,Z5843,Z284,Z284⟩,⟨Z1398,Z7296,Z1398,Z1398⟩,Z2495,(R Z4733 u76 76)⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z6516 u44 44) u108 108),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1819,(R Z7642 u122 122),Z1819,Z1819⟩,(R u127 Z3063 127),(R (R (R Z5004 u32 32) u76 76) u96 96)⟩,⟨⟨(R u15 Z728 15),(R Z6827 u118 118),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2033,(R Z7755 u98 98),Z2033,Z2033⟩,Z3324,(R (R Z5267 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5728 u32 32) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),(R Z7032 u118 118),(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,Z2352,Z3760⟩,⟨⟨(R u79 Z341 79),(R (R Z6012 u44 44) u108 108),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1470,(R (R Z7378 u44 44) u108 108),Z1470,Z1470⟩,(R Z2668 u50 50),(R Z4796 u120 120)⟩,⟨⟨(R Z587 u44 44),(R Z6595 u118 118),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1873,(R Z7670 u116 116),Z1873,Z1873⟩,(R u63 Z3128 63),(R (R (R Z5104 u32 32) u90 90) u96 96)⟩,⟨⟨(R u15 Z759 15),Z6849,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2061,(R (R Z7808 u44 44) u108 108),Z2061,Z2061⟩,Z3420,(R (R Z5372 u32 32) u96 96)⟩⟩,⟨⟨⟨Z186,(R (R (R Z5750 u32 32) u96 96) u120 120),Z186,Z186⟩,⟨(R (R (R Z1285 u81 81) u90 90) u121 121),(R (R Z7123 u44 44) u108 108),(R (R (R Z1285 u81 81) u90 90) u121 121),(R (R (R Z1285 u81 81) u90 90) u121 121)⟩,Z2368,Z3811⟩,⟨⟨Z397,Z6140,Z397,Z397⟩,⟨Z1518,Z7436,Z1518,Z1518⟩,(R Z2776 u50 50),(R (R Z4858 u32 32) u96 96)⟩,⟨⟨(R u79 Z659 79),(R (R (R Z6679 u44 44) u108 108) u116 116),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1931,(R Z7690 u98 98),Z1931,Z1931⟩,(R Z3226 u122 122),Z5150⟩,⟨⟨Z917,Z6889,Z917,Z917⟩,⟨Z2116,(R (R Z7841 u116 116) u122 122),Z2116,Z2116⟩,Z3519,(R (R (R (R Z5533 u32 32) u90 90) u96 96) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5605 u32 32) u96 96) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u82 Z1010 82),(R (R Z6977 u44 44) u108 108),(R u82 Z1010 82),(R u82 Z1010 82)⟩,(R (R (R Z2186 u98 98) u108 108) u122 122),Z3642⟩,⟨⟨Z247,(R (R Z5793 u102 102) u120 120),Z247,Z247⟩,⟨Z1375,Z7159,Z1375,Z1375⟩,(R u63 (R u15 Z2420 15) 63),Z3878⟩,⟨⟨Z459,(R Z6444 u118 118),Z459,Z459⟩,⟨(R Z1737 u50 50),(R Z7587 u122 122),(R Z1737 u50 50),(R Z1737 u50 50)⟩,Z2984,(R (R Z4969 u76 76) u90 90)⟩,⟨⟨Z714,(R Z6746 u118 118),Z714,Z714⟩,⟨Z2004,(R (R Z7732 u118 118) u122 122),Z2004,Z2004⟩,(R u63 Z3267 63),(R Z5205 u120 120)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z5713 u32 32) u96 96),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u24 Z1091 24),(R Z7007 u118 118),(R u24 Z1091 24),(R u24 Z1091 24)⟩,Z2326,Z3703⟩,⟨⟨Z294,Z5849,Z294,Z294⟩,⟨Z1408,(R Z7330 u118 118),Z1408,Z1408⟩,(R u49 Z2515 49),(R (R Z4748 u76 76) u120 120)⟩,⟨⟨Z512,(R Z6528 u118 118),Z512,Z512⟩,⟨Z1825,(R Z7648 u98 98),Z1825,Z1825⟩,(R Z3094 u44 44),(R (R (R (R Z5009 u32 32) u76 76) u96 96) u120 120)⟩,⟨⟨(R u15 Z741 15),(R Z6836 u116 116),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2038,(R (R (R (R Z7760 u44 44) u98 98) u108 108) u116 116),Z2038,Z2038⟩,Z3341,(R (R Z5337 u90 90) u120 120)⟩⟩,⟨⟨⟨Z141,(R (R Z5733 u32 32) u96 96),Z141,Z141⟩,⟨(R u24 Z1194 24),(R (R Z7063 u44 44) u108 108),(R u24 Z1194 24),(R u24 Z1194 24)⟩,Z2356,Z3764⟩,⟨⟨Z360,Z6052,Z360,Z360⟩,⟨Z1481,(R (R (R Z7389 u44 44) u108 108) u116 116),Z1481,Z1481⟩,(R Z2673 u50 50),(R (R (R Z4815 u32 32) u90 90) u96 96)⟩,⟨⟨(R Z591 u44 44),(R Z6623 u118 118),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1894,(R Z7675 u116 116),Z1894,Z1894⟩,(R u127 Z3166 127),(R (R Z5127 u32 32) u96 96)⟩,⟨⟨(R u15 Z765 15),(R Z6860 u116 116),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z2077 u102 102) u120 120),(R (R Z7815 u116 116) u118 118),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,Z3451,(R (R Z5387 u102 102) u120 120)⟩⟩,⟨⟨⟨(R Z191 u76 76),(R Z5754 u102 102),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1292,(R Z7129 u98 98),Z1292,Z1292⟩,Z2380,Z3823⟩,⟨⟨(R Z404 u88 88),(R (R Z6152 u44 44) u108 108),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1536,(R (R Z7451 u98 98) u118 118),Z1536,Z1536⟩,(R u63 Z2811 63),(R Z4902 u120 120)⟩,⟨⟨Z688,(R (R (R Z6687 u44 44) u108 108) u122 122),Z688,Z688⟩,⟨Z1935,(R (R Z7695 u98 98) u118 118),Z1935,Z1935⟩,(R u63 Z3238 63),(R Z5160 u102 102)⟩,⟨⟨(R u87 Z949 87),Z6897,(R u87 Z949 87),(R u87 Z949 87)⟩,⟨(R (R Z2133 u97 97) u121 121),(R (R (R (R Z7847 u44 44) u108 108) u116 116) u122 122),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,Z3547,(R (R (R Z5537 u32 32) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R Z5654 u32 32) u96 96) u102 102),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1048,(R Z6981 u122 122),Z1048,Z1048⟩,Z2204,Z3661⟩,⟨⟨Z269,(R Z5801 u102 102),Z269,Z269⟩,⟨(R Z1388 u95 95),(R (R (R Z7165 u44 44) u108 108) u118 118),(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R u127 (R u79 Z2446 79) 127),Z3886⟩,⟨⟨Z478,(R (R Z6476 u44 44) u108 108),Z478,Z478⟩,⟨Z1788,(R (R (R Z7626 u44 44) u108 108) u122 122),Z1788,Z1788⟩,(R Z2991 u50 50),(R (R (R Z4976 u76 76) u90 90) u120 120)⟩,⟨⟨Z718,(R Z6777 u118 118),Z718,Z718⟩,⟨Z2010,(R Z7741 u98 98),Z2010,Z2010⟩,(R u127 Z3291 127),(R (R Z5247 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z5717 u32 32) u96 96) u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u82 Z1108 82),(R Z7014 u118 118),(R u82 Z1108 82),(R u82 Z1108 82)⟩,Z2339,Z3735⟩,⟨⟨(R Z298 u102 102),Z5865,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1429,Z7345,Z1429,Z1429⟩,(R (R u49 Z2524 49) u50 50),(R Z4765 u120 120)⟩,⟨⟨(R u15 Z531 15),(R Z6548 u98 98),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1834,(R (R Z7655 u44 44) u108 108),Z1834,Z1834⟩,(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R Z5018 u76 76) u120 120)⟩,⟨⟨(R u79 Z746 79),(R Z6840 u98 98),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2044,(R (R Z7765 u98 98) u122 122),Z2044,Z2044⟩,Z3359,(R (R (R Z5364 u32 32) u96 96) u102 102)⟩⟩,⟨⟨⟨Z163,(R (R Z5737 u32 32) u96 96),Z163,Z163⟩,⟨(R u24 (R Z1205 u23 23) 24),Z7096,(R u24 (R Z1205 u23 23) 24),(R u24 (R Z1205 u23 23) 24)⟩,Z2360,Z3771⟩,⟨⟨(R u24 Z372 24),Z6088,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R Z1495 u95 95),(R (R Z7395 u116 116) u118 118),(R Z1495 u95 95),(R Z1495 u95 95)⟩,Z2756,(R (R Z4838 u32 32) u96 96)⟩,⟨⟨(R u15 Z634 15),(R (R Z6636 u44 44) u108 108),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R (R Z1920 u97 97) u102 102) u117 117),(R (R (R Z7681 u44 44) u108 108) u122 122),(R (R (R Z1920 u97 97) u102 102) u117 117),(R (R (R Z1920 u97 97) u102 102) u117 117)⟩,Z3196,(R (R Z5141 u32 32) u96 96)⟩,⟨⟨(R u79 Z793 79),(R Z6867 u118 118),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2081 u120 120),(R (R Z7830 u116 116) u118 118),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3458,(R Z5412 u120 120)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5760 u102 102),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1300,(R (R Z7134 u98 98) u116 116),Z1300,Z1300⟩,Z2387,Z3845⟩,⟨⟨(R u1 Z424 1),(R Z6168 u122 122),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z7476 u116 116),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,Z2871,(R (R Z4912 u76 76) u102 102)⟩,⟨⟨Z696,(R Z6700 u122 122),Z696,Z696⟩,⟨Z1940,Z7708,Z1940,Z1940⟩,(R u127 Z3249 127),Z5173⟩,⟨⟨Z970,(R Z6929 u116 116),Z970,Z970⟩,⟨Z2141,(R (R (R Z7852 u116 116) u118 118) u122 122),Z2141,Z2141⟩,Z3579,(R (R (R Z5541 u32 32) u90 90) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18063 ok18063)
