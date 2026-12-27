import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s21173 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 100066832859176) (lf 90117) (lf 90117)) (node (lf 2751766537) (lf 765693303332306964) (lf 2751766537) (lf 2751766537)) (lf 50033618214931) (lf 2056315)) (node (node (lf 11476770955) (lf 1835104) (lf 11476770955) (lf 11476770955)) (node (lf 102816619585683) (lf 11945787428) (lf 102816619585683) (lf 102816619585683)) (lf 9224371956933029609626) (lf 3187075)) (node (node (lf 14161191059) (lf 14966636582) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124557991190806554) (lf 8117414167024857743410) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 7047258181) (lf 3547567)) (node (node (lf 121508719730843) (lf 7231970428395444469768) (lf 121508719730843) (lf 121508719730843)) (node (lf 57729796874311) (lf 115461874925636) (lf 57729796874311) (lf 57729796874311)) (lf 860241) (lf 3416479))) (node (node (node (lf 4630618117) (lf 119858042454056) (lf 4630618117) (lf 4630618117)) (node (lf 11611234443) (lf 765693307493105684) (lf 11611234443) (lf 11611234443)) (lf 1089990970954113170) (lf 114852675792889672658419772)) (node (node (lf 95118293082253) (lf 116561655005256) (lf 95118293082253) (lf 95118293082253)) (node (lf 7852154917) (lf 936856480001851428) (lf 7852154917) (lf 7852154917)) (lf 123709890977949) (lf 3293453)) (node (node (lf 116558702747794) (lf 1004423675799896124) (lf 116558702747794) (lf 116558702747794)) (node (lf 4094009373) (lf 8117414170323392626744) (lf 4094009373) (lf 4094009373)) (lf 16040911015) (lf 3342667)) (node (node (lf 8117414157133615890572) (lf 114358336749576) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 114362699792520) (lf 120960238452816) (lf 114362699792520) (lf 114362699792520)) (lf 16309182643) (lf 94567664025616))) (node (node (node (lf 10134560903) (lf 8265042159511796252716) (lf 10134560903) (lf 10134560903)) (node (lf 3020201997) (lf 882786897804951572) (lf 3020201997) (lf 3020201997)) (lf 134704470319301) (lf 9445872513900345131196)) (node (node (lf 1171595) (lf 138553095848026) (lf 1171595) (lf 1171595)) (node (lf 1499191) (lf 990907372917112868) (lf 1499191) (lf 1499191)) (lf 778327) (lf 3440927)) (node (node (lf 2214764553) (lf 1099000918718709842) (lf 2214764553) (lf 2214764553)) (node (lf 1459212463588810756) (lf 8707800052675719594040) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 16846266603) (lf 3244381)) (node (node (lf 999887088542466190) (lf 846753699786424332) (lf 999887088542466190) (lf 999887088542466190)) (lf 43435743043599) (lf 139104664461525) (lf 9298086833846011674640))) (node (node (node (lf 110510650499205) (lf 116560715481146) (lf 110510650499205) (lf 110510650499205)) (node (lf 1062952877763674252) (lf 11140382756) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 118211661586583) (lf 2023663)) (node (node (lf 114908697043081) (lf 14966423564) (lf 114908697043081) (lf 114908697043081)) (node (lf 3825655849) (lf 8707709972986590625834) (lf 3825655849) (lf 3825655849)) (lf 1153045214564843680) (lf 3506477)) (node (node (lf 12550627475) (lf 747672307484622856) (lf 12550627475) (lf 12550627475)) (node (lf 47834057990151) (lf 936852083566051388) (lf 47834057990151) (lf 47834057990151)) (lf 130307833233580) (lf 3244397)) (node (node (lf 10847144912192706764806) (lf 9002839847275296391180) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 53331750412305) (lf 16577781943) (lf 116558702215196)))) (node (node (node (node (lf 1204357) (lf 1376296) (lf 1204357) (lf 1204357)) (node (lf 7046897705) (lf 891794094777729044) (lf 7046897705) (lf 7046897705)) (lf 133605092925651) (lf 16980599027)) (node (node (lf 13624500363) (lf 117661569302606) (lf 13624500363) (lf 13624500363)) (node (lf 102266796662930) (lf 846777889042399268) (lf 102266796662930) (lf 102266796662930)) (lf 68725987057755) (lf 3285391)) (node (node (lf 14161240211) (lf 828760194346844210) (lf 14161240211) (lf 14161240211)) (node (lf 138001394393259) (lf 9002893911361545863218) (lf 138001394393259) (lf 138001394393259)) (lf 7852564549) (lf 3260741)) (node (node (lf 103914654638221) (lf 846751503716155400) (lf 103914654638221) (lf 103914654638221)) (node (lf 44535120437257) (lf 134153572876356) (lf 44535120437257) (lf 44535120437257)) (lf 7852679219) (lf 3408255))) (node (node (node (lf 9463472261) (lf 102266124582956) (lf 9463472261) (lf 9463472261)) (node (lf 15772115115) (lf 7305712375291212873748) (lf 15772115115) (lf 15772115115)) (lf 51132995624981) (lf 139105067245805)) (node (node (lf 774698310208405636) (lf 138551887888456) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7852236857) (lf 1062957271447273508) (lf 7852236857) (lf 7852236857)) (lf 139103322218709) (lf 3424537)) (node (node (lf 1237015) (lf 14966882372) (lf 1237015) (lf 1237015)) (node (lf 139100906021037) (lf 7305793459875714990136) (lf 139100906021037) (lf 139100906021037)) (lf 1108016365720617126) (lf 3162451)) (node (node (lf 188431) (lf 129751499767816) (lf 188431) (lf 188431)) (node (lf 1486246157188972619) (lf 1062963868517335120) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 68727597867093) (lf 1179664))) (node (node (node (lf 13355835527) (lf 8265069181109560524844) (lf 13355835527) (lf 13355835527)) (node (lf 7315234829) (lf 114359142055956) (lf 7315234829) (lf 7315234829)) (lf 121510330671253) (lf 9445872510601273245884)) (node (node (lf 1187857) (lf 9298167932724164952142) (lf 1187857) (lf 1187857)) (node (lf 101717107957927) (lf 16375513124) (lf 101717107957927) (lf 101717107957927)) (lf 1827031) (lf 3195173)) (node (node (lf 1261038683465875464) (lf 16376389748) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 125908377215173) (lf 12348883000) (lf 125908377215173) (lf 125908377215173)) (lf 16040943787) (lf 3408225)) (node (node (lf 6509830173) (lf 76972793561100) (lf 6509830173) (lf 6509830173)) (lf 131405666967755) (lf 1135041812513980628) (lf 8265123208911926280208))) (node (node (node (lf 900799099506311300) (lf 138550948364346) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040419471) (lf 891806189405683748) (lf 16040419471) (lf 16040419471)) (lf 999917328870719638) (lf 2105473)) (node (node (lf 7674566190327676371080) (lf 81370840555540) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8120639529) (lf 936842187961401386) (lf 8120639529) (lf 8120639529)) (lf 942187) (lf 3391797)) (node (node (lf 14698373275) (lf 936823494652755976) (lf 14698373275) (lf 14698373275)) (node (lf 113812943986823) (lf 12617318460) (lf 113812943986823) (lf 113812943986823)) (lf 1957999) (lf 3482023)) (node (node (lf 127005875314855) (lf 8707709956493916209164) (lf 127005875314855) (lf 127005875314855)) (lf 6510223377) (lf 70926621122665) (lf 138548935098396)))) (node (node (node (node (lf 80273610948740) (lf 119858042454056) (lf 80273610948740) (lf 80273610948740)) (node (lf 12349415590) (lf 9932406804) (lf 12349415590) (lf 12349415590)) (lf 133604958691475) (lf 16846315739)) (node (node (lf 9887580933094851559428) (lf 123159530176596) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1089973376620322962) (lf 1098979471933243428) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 68725718605853) (lf 3350935)) (node (node (lf 237589) (lf 1004418177570586674) (lf 237589) (lf 237589)) (node (lf 1126003273486450858) (lf 11946229810) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 15906676933) (lf 3211591)) (node (node (lf 121506572181645) (lf 882780300735184904) (lf 121506572181645) (lf 121506572181645)) (node (lf 12101532530700077006856) (lf 114362497499206) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 16577896691) (lf 85771570872336))) (node (node (node (lf 13221601413) (lf 116559775957036) (lf 13221601413) (lf 13221601413)) (node (lf 3020251173) (lf 9002812830075578630164) (lf 3020251173) (lf 3020251173)) (lf 64327672045637) (lf 141304224719085)) (node (node (lf 1171471) (lf 123159127523406) (lf 1171471) (lf 1171471)) (node (lf 4093943829) (lf 1062958370958917668) (lf 4093943829) (lf 4093943829)) (lf 1135030266232520916) (lf 3244315)) (node (node (lf 712727) (lf 14966898758) (lf 712727) (lf 712727)) (node (lf 138551150198956) (lf 7674737348549831868472) (lf 138551150198956) (lf 138551150198956)) (lf 7047028777) (lf 3293523)) (node (node (lf 1319055) (lf 6272559594774731063308) (lf 1319055) (lf 1319055)) (node (lf 129207314800843) (lf 14764802140) (lf 129207314800843) (lf 129207314800843)) (lf 8389566549) (lf 123154966773776))) (node (node (node (lf 1122313) (lf 117659958689846) (lf 1122313) (lf 1122313)) (node (lf 90673421238057828838834188) (lf 115458653700116) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 990909030104334484) (lf 115457138689183988937637950)) (node (node (lf 44531361882121) (lf 9298167939321234718810) (lf 44531361882121) (lf 44531361882121)) (node (lf 828762948696850582) (lf 101166210285606) (lf 828762948696850582) (lf 828762948696850582)) (lf 12986944728738600452128) (lf 3162407)) (node (node (lf 3959660571) (lf 7231754255613330292744) (lf 3959660571) (lf 3959660571)) (node (lf 125357748953220) (lf 7305793462074738245692) (lf 125357748953220) (lf 125357748953220)) (lf 9224444023324234301610) (lf 3514795)) (node (node (lf 10805813393) (lf 8707610877302113878028) (lf 10805813393) (lf 10805813393)) (lf 8191291231262545068174) (lf 7986667575) (lf 7379454319987958022172))) (node (node (node (lf 900812294115631236) (lf 117661166649416) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 15973302414) (lf 1062942977795899428) (lf 15973302414) (lf 15973302414)) (lf 51133398278219) (lf 1056889)) (node (node (lf 1812111379) (lf 122608700391460) (lf 1812111379) (lf 1812111379)) (node (lf 136351858475176) (lf 990885383489945642) (lf 136351858475176) (lf 136351858475176)) (lf 1990885) (lf 3506487)) (node (node (lf 51131384569869) (lf 1098953083654012936) (lf 51131384569869) (lf 51131384569869)) (node (lf 963883583378350214) (lf 9003002003250161090620) (lf 963883583378350214) (lf 963883583378350214)) (lf 16040911055) (lf 3375481)) (node (node (lf 1384489) (lf 114358605185036) (lf 1384489) (lf 1384489)) (lf 123709085524113) (lf 136905775554745) (lf 119857237147676)))) (node (node (node (node (lf 2483101701) (lf 109962437656616) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 1098959680723779604) (lf 1400875) (lf 1400875)) (lf 1089990970954121427) (lf 16846119099)) (node (node (lf 95117487743115) (lf 123159932829786) (lf 95117487743115) (lf 95117487743115)) (node (lf 4094058533) (lf 12616957988) (lf 4094058533) (lf 4094058533)) (lf 68725718556701) (lf 3293449)) (node (node (lf 117108525670547) (lf 14966784056) (lf 117108525670547) (lf 117108525670547)) (node (lf 1548349) (lf 1098976173398753330) (lf 1548349) (lf 1548349)) (lf 7047274567) (lf 3539273)) (node (node (lf 8117288054694580748428) (lf 891787499989942280) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 114912455598217) (lf 936859780147445834) (lf 114912455598217) (lf 114912455598217)) (lf 16577880275) (lf 6715371526736136437776))) (node (node (node (lf 2617319431) (lf 136350985551916) (lf 2617319431) (lf 2617319431)) (node (lf 24741897609229) (lf 103364025614356) (lf 24741897609229) (lf 24741897609229)) (lf 12544308438262509764628) (lf 139104664527037)) (node (node (lf 9731956875) (lf 138552693194836) (lf 9731956875) (lf 9731956875)) (node (lf 11363464596172407341076) (lf 13959299108) (lf 11363464596172407341076) (lf 11363464596172407341076)) (lf 1135030266232471708) (lf 3490077)) (node (node (lf 12282159239) (lf 1062972121162809418) (lf 12282159239) (lf 12282159239)) (node (lf 516155) (lf 7748569360841078079544) (lf 516155) (lf 516155)) (lf 7315742763) (lf 3473751)) (node (node (lf 1826971) (lf 9002677717688710758412) (lf 1826971) (lf 1826971)) (lf 128657491845258) (lf 139104664576213) (lf 113259361976336))) (node (node (node (lf 92918464454791) (lf 123157516910646) (lf 92918464454791) (lf 92918464454791)) (node (lf 130304812884109) (lf 134150351650836) (lf 130304812884109) (lf 130304812884109)) (lf 1098999269653250196) (lf 2105567)) (node (node (lf 79724190736521) (lf 14966390792) (lf 79724190736521) (lf 79724190736521)) (node (lf 1107986125593821334) (lf 11140923430) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 123709890896033) (lf 3195179)) (node (node (lf 10537361555) (lf 6567707497755597504520) (lf 10537361555) (lf 10537361555)) (node (lf 47834058006599) (lf 882808888037507132) (lf 47834058006599) (lf 47834058006599)) (lf 139104127639725) (lf 3309923)) (node (node (lf 10773348923201055662084) (lf 9002776796880513089548) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 1712209) (lf 16712130743) (lf 102265050841116))) (node (node (node (lf 5033385995) (lf 1687630) (lf 5033385995) (lf 5033385995)) (node (lf 335889) (lf 882803388063301668) (lf 335889) (lf 335889)) (lf 138003542139083) (lf 17249050849)) (node (node (lf 5570453523) (lf 122610311200804) (lf 5570453523) (lf 5570453523)) (node (lf 94902964506261946789871642) (lf 101167015591986) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 133056612319460) (lf 3440955)) (node (node (lf 103914386186389) (lf 765686710423339016) (lf 103914386186389) (lf 103914386186389)) (node (lf 1646665) (lf 891820485338775620) (lf 1646665) (lf 1646665)) (lf 7315726417) (lf 3187075)) (node (node (lf 2751782921) (lf 134149814779916) (lf 2751782921) (lf 2751782921)) (lf 123159329751184) (lf 1153058410315284664) (lf 8265069172313467502620))))) (node (node (node (node (node (lf 1161938600137375748) (lf 102265856147496) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 7046766629) (lf 801722100888141844) (lf 7046766629) (lf 7046766629)) (lf 12470404365078758055954) (lf 8389615707)) (node (node (lf 13624254603) (lf 2031736) (lf 13624254603) (lf 13624254603)) (node (lf 133603213631667) (lf 990889780730806308) (lf 133603213631667) (lf 133603213631667)) (lf 9224371956382669815962) (lf 3219847)) (node (node (lf 12013723795) (lf 1004423674323501094) (lf 12013723795) (lf 12013723795)) (node (lf 103916399648939) (lf 9002857882564526833714) (lf 103916399648939) (lf 103916399648939)) (lf 7047258149) (lf 3178821)) (node (node (lf 88521223348365) (lf 7674692286165279014920) (lf 88521223348365) (lf 88521223348365)) (node (lf 44535120453641) (lf 120959433146436) (lf 44535120453641) (lf 44535120453641)) (lf 13577380159482921549904) (lf 3539325))) (node (node (node (lf 2483200005) (lf 123156577386536) (lf 2483200005) (lf 2483200005)) (node (lf 15772000427) (lf 9002776801278559600660) (lf 15772000427) (lf 15772000427)) (lf 1744981) (lf 114852675792889672658288700)) (node (node (lf 95118293049477) (lf 119860189937736) (lf 95118293049477) (lf 95118293049477)) (node (lf 7852154901) (lf 945863679390810148) (lf 7852154901) (lf 7852154901)) (lf 139103053766869) (lf 3326221)) (node (node (lf 116558232961156) (lf 1004411581708681284) (lf 116558232961156) (lf 116558232961156)) (node (lf 8389107757) (lf 846777891995222072) (lf 8389107757) (lf 8389107757)) (lf 16577781959) (lf 3359055)) (node (node (lf 270359) (lf 936823496263729160) (lf 270359) (lf 270359)) (node (lf 114362699776136) (lf 13959495760) (lf 114362699776136) (lf 114362699776136)) (lf 9224480056519836713138) (lf 7379472327789397770256))) (node (node (node (lf 11208302727) (lf 116559775957036) (lf 11208302727) (lf 11208302727)) (node (lf 7315234853) (lf 9002893894868871446548) (lf 7315234853) (lf 7315234853)) (lf 117112149942421) (lf 9445872513900345000124)) (node (node (lf 13892706443) (lf 136354475212896) (lf 13892706443) (lf 13892706443)) (node (lf 93694038668630720082395158) (lf 14764703780) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 778319) (lf 3490079)) (node (node (lf 3825377289) (lf 14967079004) (lf 3825377289) (lf 3825377289)) (node (lf 1459221259681832964) (lf 9002947957855609290808) (lf 1459221259681832964) (lf 1459221259681832964)) (lf 15906726091) (lf 3277149)) (node (node (lf 1318945) (lf 882782497342259212) (lf 1318945) (lf 1318945)) (lf 100949364644900102929465358) (lf 1135043461982863588) (lf 8043735258429244735504))) (node (node (node (lf 110512261111941) (lf 117660227125306) (lf 110512261111941) (lf 110512261111941)) (node (lf 129754989961356) (lf 91266444738596) (lf 129754989961356) (lf 129754989961356)) (lf 135804116164759) (lf 2023647)) (node (node (lf 114909770817677) (lf 801722103908155412) (lf 114909770817677) (lf 114909770817677)) (node (lf 8120639543) (lf 7674728333653995716650) (lf 8120639543) (lf 8120639543)) (lf 876645) (lf 3178801)) (node (node (lf 14698111123) (lf 765686706262540296) (lf 14698111123) (lf 14698111123)) (node (lf 12027736546106405347334) (lf 8707800054874742849596) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 138554371817644) (lf 3285391)) (node (node (lf 12282306727) (lf 7231970430594467725324) (lf 12282306727) (lf 12282306727)) (lf 5436465169) (lf 16577650871) (lf 117658213859356)))) (node (node (node (node (lf 1138823) (lf 113260972589096) (lf 1138823) (lf 1138823)) (node (lf 7046766601) (lf 909808493555646484) (lf 7046766601) (lf 7046766601)) (lf 118211795902611) (lf 16980599019)) (node (node (lf 7453250302387237781643) (lf 119860592590926) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133053390700723) (lf 936849882931986468) (lf 133053390700723) (lf 133053390700723)) (lf 53332555816989) (lf 3293443)) (node (node (lf 14161436819) (lf 846774592856358962) (lf 14161436819) (lf 14161436819)) (node (lf 102816351084699) (lf 9002902918560800620594) (lf 102816351084699) (lf 102816351084699)) (lf 7852564517) (lf 3293509)) (node (node (lf 121506840682637) (lf 7305793433487435923464) (lf 121506840682637) (lf 121506840682637)) (node (lf 57729259970569) (lf 990899677141106756) (lf 57729259970569) (lf 57729259970569)) (lf 7986896979) (lf 3441023))) (node (node (node (lf 10000343173) (lf 109962706092076) (lf 10000343173) (lf 10000343173)) (node (lf 15771984011) (lf 7674647256766074994708) (lf 15771984011) (lf 15771984011)) (lf 64327135158341) (lf 139105067245757)) (node (node (lf 774704907479523466) (lf 8043708267617806041160) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3825508373) (lf 1098986069003108388) (lf 3825508373) (lf 3825508373)) (lf 123709890928797) (lf 3473689)) (node (node (lf 188435) (lf 1062972120760156228) (lf 188435) (lf 188435)) (node (lf 139100906021021) (lf 7674728341350577111096) (lf 139100906021021) (lf 139100906021021)) (lf 8121032807) (lf 3195219)) (node (node (lf 86441664369572614215221262) (lf 1062924286098735112) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1486237360290619402) (lf 1098992666073170000) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 8389599349) (lf 113259361976336))) (node (node (node (lf 11208417415) (lf 109963377180726) (lf 11208417415) (lf 11208417415)) (node (lf 33538124849165) (lf 936830093333495828) (lf 33538124849165) (lf 33538124849165)) (lf 134705007206549) (lf 1056887)) (node (node (lf 1140973581) (lf 9150566961834990714964) (lf 1140973581) (lf 1140973581)) (node (lf 101717107859607) (lf 1098999263142838308) (lf 101717107859607) (lf 101717107859607)) (lf 1827023) (lf 3227941)) (node (node (lf 1261038684136980488) (lf 5460866824533992112136) (lf 1261038684136980488) (lf 1261038684136980488)) (node (lf 117111478853765) (lf 129754720993336) (lf 117111478853765) (lf 117111478853765)) (lf 16846250187) (lf 3440993)) (node (node (lf 270353) (lf 1062926485121433612) (lf 270353) (lf 270353)) (lf 131405666967751) (lf 1135043461982748884) (lf 9298140877041540218896))) (node (node (node (lf 7379454313395251101828) (lf 1638472) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16040386703) (lf 936842186350477348) (lf 16040386703) (lf 16040386703)) (lf 1108007568553951382) (lf 8658067577)) (node (node (lf 936828446616682632) (lf 1062930883168428052) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 136901614297257) (lf 8707800044979138199594) (lf 136901614297257) (lf 136901614297257)) (lf 1594336947366314084) (lf 3424565)) (node (node (lf 8043618171440365453450) (lf 9127100424) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 127008023060679) (lf 129754989428796) (lf 127008023060679) (lf 127008023060679)) (lf 909391) (lf 3506545)) (node (node (lf 12282290311) (lf 8707745985290935238668) (lf 12282290311) (lf 12282290311)) (lf 123709085573321) (lf 66528306077753) (lf 113260167282716)))) (node (node (node (node (lf 1089541) (lf 123156577386536) (lf 1089541) (lf 1089541)) (node (lf 11342758024) (lf 990873288056274964) (lf 11342758024) (lf 11342758024)) (lf 133605361377491) (lf 16846315707)) (node (node (lf 9887652990688889487364) (lf 138552693194836) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4094107699) (lf 882808885621522468) (lf 4094107699) (lf 4094107699)) (lf 68725987057749) (lf 3449251)) (node (node (lf 5704491029) (lf 14966734898) (lf 5704491029) (lf 5704491029)) (node (lf 1126003273486450842) (lf 129754318340146) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 16443547845) (lf 3342663)) (node (node (lf 121508719730837) (lf 8707745983091911983112) (lf 121508719730837) (lf 121508719730837)) (node (lf 114912455614661) (lf 936857581124190278) (lf 114912455614661) (lf 114912455614661)) (lf 16846332147) (lf 7600761199080276983824))) (node (node (node (lf 13221666949) (lf 117659287601196) (lf 13221666949) (lf 13221666949)) (node (lf 4094009387) (lf 7674674278363839266836) (lf 4094009387) (lf 4094009387)) (lf 51132995510293) (lf 141304224653533)) (node (node (lf 5301739535) (lf 119860995244116) (lf 5301739535) (lf 5301739535)) (node (lf 7852236837) (lf 1098987168514752548) (lf 7852236837) (lf 7852236837)) (lf 1008927827197329564) (lf 3375389)) (node (node (lf 5838921751) (lf 1004418179181199434) (lf 5838921751) (lf 5838921751)) (node (lf 138551150198940) (lf 108863999754296) (lf 138551150198940) (lf 138551150198940)) (lf 108807751456828358694338600) (lf 3391829)) (node (node (lf 1826977) (lf 7674512144379207122956) (lf 1826977) (lf 1826977)) (node (lf 128657491869899) (lf 134155183489116) (lf 128657491869899) (lf 128657491869899)) (lf 112434676557187077582389332) (lf 136349106503696))) (node (node (node (lf 1140924423) (lf 123157516910646) (lf 1140924423) (lf 1140924423)) (node (lf 103915460059277) (lf 120956211920916) (lf 103915460059277) (lf 103915460059277)) (lf 1098999269653364884) (lf 2105595)) (node (node (lf 5435957261) (lf 122608163479612) (lf 5435957261) (lf 5435957261)) (node (lf 1107986675685277862) (lf 828753597881057318) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 12987084341976450695200) (lf 3211559)) (node (node (lf 6107144219) (lf 76974940848136) (lf 6107144219) (lf 6107144219)) (node (lf 1026937276696404100) (lf 7674728343549600366652) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 1941613) (lf 3539297)) (node (node (lf 15100813469) (lf 6789167508031340363788) (lf 15100813469) (lf 15100813469)) (lf 8781650092566125297806) (lf 16712130803) (lf 92369446043676))) (node (node (node (lf 1138699) (lf 123158724870216) (lf 1138699) (lf 1138699)) (node (lf 15973269646) (lf 1098971775351734308) (lf 15973269646) (lf 15973269646)) (lf 104576584825608357357961242) (lf 8658034785)) (node (node (lf 5570207763) (lf 122609103093796) (lf 5570207763) (lf 5570207763)) (node (lf 136351858475176) (lf 1062942977796407338) (lf 136351858475176) (lf 136351858475176)) (lf 1925351) (lf 3522871)) (node (node (lf 85835946946058649289785356) (lf 747672311913824264) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1035941177416278150) (lf 1062952873401057340) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 1958119) (lf 3424633)) (node (node (lf 2751782949) (lf 8707800028486463782924) (lf 2751782949) (lf 2751782949)) (lf 123159329751240) (lf 141303956283577) (lf 123155772080156)))) (node (node (node (node (lf 4630585349) (lf 8265042157312772997160) (lf 4630585349) (lf 4630585349)) (node (lf 1342130966025822218) (lf 91269397528596) (lf 1342130966025822218) (lf 1342130966025822218)) (lf 981902380739747986) (lf 9298289549712696230074)) (node (node (lf 95118293049483) (lf 136354072559706) (lf 95118293049483) (lf 95118293049483)) (node (lf 4094058517) (lf 990895278289027108) (lf 4094058517) (lf 4094058517)) (lf 12839492372788973043740) (lf 3326217)) (node (node (lf 117108525670533) (lf 1004413780195098684) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094124061) (lf 7231970454783723536440) (lf 4094124061) (lf 4094124061)) (lf 7047274535) (lf 3162443)) (node (node (lf 8117414157133615939732) (lf 8707754990291166740488) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 114362699792580) (lf 13556842570) (lf 114362699792580) (lf 114362699792580)) (lf 16577880243) (lf 92368640737296))) (node (node (node (lf 4764803079) (lf 138550008840236) (lf 4764803079) (lf 4764803079)) (node (lf 59926403964965) (lf 9002857866071852417044) (lf 59926403964965) (lf 59926403964965)) (lf 121510330785989) (lf 139104664395965)) (node (node (lf 9731956871) (lf 119861129461846) (lf 9731956871) (lf 9731956871)) (node (lf 11363716799950966112276) (lf 114356189265956) (lf 11363716799950966112276) (lf 11363716799950966112276)) (lf 1826911) (lf 3522845)) (node (node (lf 14429642887) (lf 1099000918181838922) (lf 14429642887) (lf 14429642887)) (node (lf 516151) (lf 114361557975096) (lf 516151) (lf 516151)) (lf 8255266891) (lf 3539287)) (node (node (lf 1237135) (lf 765688905285795852) (lf 1237135) (lf 1237135)) (lf 1053962173398212746) (lf 139104933028069) (lf 119856431841296))) (node (node (node (lf 110510650499207) (lf 136351656640566) (lf 110510650499207) (lf 110510650499207)) (node (lf 103365704237196) (lf 1062930883168501780) (lf 103365704237196) (lf 103365704237196)) (lf 12618104422856248672278) (lf 2056439)) (node (node (lf 114908697059469) (lf 1004423672310235144) (lf 114908697059469) (lf 114908697059469)) (node (lf 1515577) (lf 9002812842170206535722) (lf 1515577) (lf 1515577)) (lf 1153045214564942032) (lf 3244331)) (node (node (lf 10537361547) (lf 81372987424776) (lf 10537361547) (lf 10537361547)) (node (lf 56630151028807) (lf 9002893916859104002108) (lf 56630151028807) (lf 56630151028807)) (lf 139104127590573) (lf 3211625)) (node (node (lf 1368103) (lf 97865930522636) (lf 1368103) (lf 1368103)) (lf 53331750412361) (lf 16577880279) (lf 109961632350236))) (node (node (node (lf 5033517067) (lf 1736788) (lf 5033517067) (lf 5033517067)) (node (lf 167128720539664) (lf 891810587452260388) (lf 167128720539664) (lf 167128720539664)) (lf 138003407855819) (lf 17249018081)) (node (node (lf 10134659219) (lf 1004410480183771174) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550665770) (lf 9002839868166017318962) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1876069) (lf 3506491)) (node (node (lf 121506572230805) (lf 8707628889501600137224) (lf 121506572230805) (lf 121506572230805)) (node (lf 44535120453701) (lf 114362363281476) (lf 44535120453701) (lf 44535120453701)) (lf 893033) (lf 3219847)) (node (node (lf 7046766631) (lf 990868890815528972) (lf 7046766631) (lf 7046766631)) (lf 1008921229322158224) (lf 136905708437688) (lf 9150539909450900865052))))) (node (node (node (node (node (lf 1106053) (lf 7379535391378320605224) (lf 1106053) (lf 1106053)) (node (lf 57728185999397) (lf 846758097832935444) (lf 57728185999397) (lf 57728185999397)) (lf 12470512453668838203410) (lf 8389615675)) (node (node (lf 11476787339) (lf 2064508) (lf 11476787339) (lf 11476787339)) (node (lf 133602945163411) (lf 97863514603556) (lf 133602945163411) (lf 133602945163411)) (lf 1810525) (lf 3227907)) (node (node (lf 14161207443) (lf 1004413778987139114) (lf 14161207443) (lf 14161207443)) (node (lf 103916399648923) (lf 7674728338052042227762) (lf 103916399648923) (lf 103916399648923)) (lf 7315693637) (lf 3195205)) (node (node (lf 103914654638229) (lf 103363220307976) (lf 103914654638229) (lf 103914654638229)) (node (lf 57729259986953) (lf 13154189380) (lf 57729259986953) (lf 57729259986953)) (lf 1990771) (lf 3359103))) (node (node (node (lf 4630683653) (lf 136350717116456) (lf 4630683653) (lf 4630683653)) (node (lf 129205167038635) (lf 6936777493816350752788) (lf 129205167038635) (lf 129205167038635)) (lf 51132995625029) (lf 114852675792889672121417788)) (node (node (lf 6346382602072256233604) (lf 123158724870216) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4094107685) (lf 13153894436) (lf 4094107685) (lf 4094107685)) (lf 121510733455517) (lf 3457297)) (node (node (lf 954848892909928580) (lf 1004413780731969604) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8389107741) (lf 8707709980683172020280) (lf 8389107741) (lf 8389107741)) (lf 16577781927) (lf 3457359)) (node (node (lf 270351) (lf 8707800026287440527368) (lf 270351) (lf 270351)) (node (lf 1663051) (lf 129756331606096) (lf 1663051) (lf 1663051)) (lf 2007157) (lf 100065222246416))) (node (node (node (lf 13355786375) (lf 119858310889516) (lf 13355786375) (lf 13355786375)) (node (lf 4094009357) (lf 108861583835156) (lf 4094009357) (lf 4094009357)) (lf 134704470319253) (lf 9445872513899808129212)) (node (node (lf 1171591) (lf 138553498501216) (lf 1171591) (lf 1171591)) (node (lf 93696104730989123407855638) (lf 852004) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1843423) (lf 3522847)) (node (node (lf 10330428900450144256008) (lf 1826920) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 11953940565910847266820) (lf 115461069619256) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 15906726059) (lf 3318163)) (node (node (lf 270365) (lf 936825693676011532) (lf 270365) (lf 270365)) (lf 100949364644900102929432590) (lf 1135043461982863572) (lf 8265096187314162008080))) (node (node (node (lf 110512261177481) (lf 123157785346106) (lf 110512261177481) (lf 110512261177481)) (node (lf 11476983951) (lf 801734195516096548) (lf 11476983951) (lf 11476983951)) (lf 135804116066455) (lf 1958111)) (node (node (lf 114909770817673) (lf 828743701672427540) (lf 114909770817673) (lf 114909770817673)) (node (lf 466985) (lf 7674737340853250474026) (lf 466985) (lf 466985)) (lf 942181) (lf 3211569)) (node (node (lf 12550627467) (lf 801715503818375176) (lf 12550627467) (lf 12550627467)) (node (lf 12027736550504451858438) (lf 9002947960054632546364) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 1135037413930598572) (lf 3441009)) (node (node (lf 11342766215) (lf 7674692288364302270476) (lf 11342766215) (lf 11342766215)) (lf 6510223433) (lf 9150697582724241866934) (lf 123155772080156)))) (node (node (node (node (lf 1204359) (lf 116559507521576) (lf 1204359) (lf 1204359)) (node (lf 101716168335497) (lf 936830091722522644) (lf 101716168335497) (lf 101716168335497)) (lf 133605361361107) (lf 16980599003)) (node (node (lf 1155085) (lf 123159127523406) (lf 1155085) (lf 1155085)) (node (lf 133053122240658) (lf 12348489764) (lf 133053122240658) (lf 133053122240658)) (lf 68725718605909) (lf 3318163)) (node (node (lf 7748434236364146507923) (lf 1004410480989077554) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001260044443) (lf 8707800049377184710706) (lf 138001260044443) (lf 138001260044443)) (lf 6778560549) (lf 3342661)) (node (node (lf 121508719763613) (lf 7674728314962298044424) (lf 121508719763613) (lf 121508719763613)) (node (lf 57729796874249) (lf 1098986069003403332) (lf 57729796874249) (lf 57729796874249)) (lf 8255332435) (lf 3506559))) (node (node (node (lf 13221568645) (lf 1409068) (lf 13221568645) (lf 13221568645)) (node (lf 1053944578930204810) (lf 97866467393556) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 46734814781461) (lf 139105067180253)) (node (node (lf 774704907278172292) (lf 8265123239698251857992) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7852204069) (lf 936857579513495588) (lf 7852204069) (lf 7852204069)) (lf 139103322218653) (lf 3490073)) (node (node (lf 188423) (lf 1099000917779185732) (lf 188423) (lf 188423)) (node (lf 139100905906333) (lf 107764488110136) (lf 139100905906333) (lf 139100905906333)) (lf 8121032777) (lf 3227987)) (node (node (lf 1319067) (lf 9003074032256896827400) (lf 1319067) (lf 1319067)) (node (lf 1486246156383641610) (lf 120960372670546) (lf 1486246156383641610) (lf 1486246156383641610)) (lf 8121131109) (lf 116557896908816))) (node (node (node (lf 13355901063) (lf 1490998) (lf 13355901063) (lf 13355901063)) (node (lf 59927477723173) (lf 8707800032884510294036) (lf 59927477723173) (lf 59927477723173)) (lf 134704470204565) (lf 1007735)) (node (node (lf 1140973577) (lf 9150593983432754987092) (lf 1140973577) (lf 1140973577)) (node (lf 135802102669479) (lf 129749620686884) (lf 135802102669479) (lf 135802102669479)) (lf 1843297) (lf 3309861)) (node (node (lf 1261038684136964104) (lf 630578717038575624) (lf 1261038684136964104) (lf 1261038684136964104)) (node (lf 125358554284229) (lf 134152767569976) (lf 125358554284229) (lf 125358554284229)) (lf 16846250155) (lf 3473761)) (node (node (lf 794657) (lf 1098955282677268492) (lf 794657) (lf 794657)) (lf 114912858267791) (lf 8121147479) (lf 9298167898639304491024))) (node (node (node (lf 900812293645844612) (lf 113263120072776) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11409866894) (lf 11408850980) (lf 11409866894) (lf 11409866894)) (lf 1108007568553853078) (lf 1056893)) (node (node (lf 936836693155233932) (lf 122607492284452) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 12416630952) (lf 11409358890) (lf 12416630952) (lf 12416630952)) (lf 1892581) (lf 3359031)) (node (node (lf 1286173) (lf 74773770305544) (lf 1286173) (lf 1286173)) (node (lf 118210990497927) (lf 134153036005436) (lf 118210990497927) (lf 118210990497927)) (lf 16040943823) (lf 3277173)) (node (node (lf 15503646887) (lf 891789699013197836) (lf 15503646887) (lf 15503646887)) (lf 114912858284177) (lf 13872528070710259515448) (lf 116558702215196)))) (node (node (node (node (lf 872488965) (lf 136350717116456) (lf 872488965) (lf 872488965)) (node (lf 101166412513416) (lf 81370840072212) (lf 101166412513416) (lf 101166412513416)) (lf 133605092909203) (lf 16846250203)) (node (node (lf 9887652997285959254020) (lf 123159664394326) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 3825623077) (lf 891816085010481188) (lf 3825623077) (lf 3825623077)) (lf 53332555767837) (lf 3178761)) (node (node (lf 172037) (lf 1004413779926663224) (lf 172037) (lf 172037)) (node (lf 1126003273486385306) (lf 134152364916786) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 134156258156740) (lf 3375433)) (node (node (lf 121508719730829) (lf 7674737322161552801800) (lf 121508719730829) (lf 121508719730829)) (node (lf 110514274869385) (lf 8707800060372300988486) (lf 110514274869385) (lf 110514274869385)) (lf 16443662547) (lf 7822122127965194256400))) (node (node (node (lf 882786900221427845) (lf 119858310889516) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 3020251149) (lf 101165002326036) (lf 3020251149) (lf 3020251149)) (lf 64327672045589) (lf 141304224653501)) (node (node (lf 5301723147) (lf 123159530176596) (lf 5301723147) (lf 5301723147)) (node (lf 7852236821) (lf 13556596772) (lf 7852236821) (lf 7852236821)) (lf 9298167940976811344028) (lf 3391773)) (node (node (lf 12282159251) (lf 14966931530) (lf 12282159251) (lf 12282159251)) (node (lf 1135011022429847708) (lf 891813888269008952) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 1925227) (lf 3359063)) (node (node (lf 1269911) (lf 81373255860236) (lf 1269911) (lf 1269911)) (node (lf 119860593516682) (lf 15838576744) (lf 119860593516682) (lf 119860593516682)) (lf 139104933028083) (lf 138548129792016))) (node (node (node (lf 4899086345) (lf 136351656640566) (lf 4899086345) (lf 4899086345)) (node (lf 130304812884139) (lf 9932963860) (lf 130304812884139) (lf 130304812884139)) (lf 1098995421161226388) (lf 2105591)) (node (node (lf 5435957257) (lf 1826879) (lf 5435957257) (lf 5435957257)) (node (lf 1107986675685277846) (lf 7231970444888118886438) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 106390194929471084095471648) (lf 3326247)) (node (node (lf 6107389979) (lf 8707493781512778776584) (lf 6107389979) (lf 6107389979)) (node (lf 125358554259588) (lf 107764756545596) (lf 125358554259588) (lf 125358554259588)) (lf 8389500973) (lf 3162467)) (node (node (lf 15100813457) (lf 7674611223571009454092) (lf 15100813457) (lf 15100813457)) (lf 8781650092566125265038) (lf 16712130791) (lf 94568469331996))) (node (node (node (lf 2885787659) (lf 136352864600136) (lf 2885787659) (lf 2885787659)) (node (lf 368681) (lf 828760191729549348) (lf 368681) (lf 368681)) (lf 121510733439179) (lf 1056865)) (node (node (lf 5570224147) (lf 122609640030244) (lf 5570224147) (lf 5570224147)) (node (lf 16644513960) (lf 6936804531906789441586) (lf 16644513960) (lf 16644513960)) (lf 1990887) (lf 3359035)) (node (node (lf 85837127663781805736280084) (lf 8707610875103090622472) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1035945575462789254) (lf 7674737355146901635140) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 1958095) (lf 3449251)) (node (node (lf 57727112241189) (lf 9396092940) (lf 57727112241189) (lf 57727112241189)) (lf 1008921229322158224) (lf 140754200477940) (lf 136349911810076)))) (node (node (node (node (lf 1409392645) (lf 9298059825442386935848) (lf 1409392645) (lf 1409392645)) (node (lf 10994736881380184383498) (lf 6567806583544469602324) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 1089988771796639890) (lf 2072701)) (node (node (lf 86321394720901) (lf 136354475212896) (lf 86321394720901) (lf 86321394720901)) (node (lf 7852236851) (lf 103361072824356) (lf 7852236851) (lf 7852236851)) (lf 123709890978005) (lf 3178765)) (node (node (lf 85771907383428) (lf 1004418178241675324) (lf 85771907383428) (lf 85771907383428)) (node (lf 8389107771) (lf 7674692312553558081592) (lf 8389107771) (lf 8389107771)) (lf 6912794663) (lf 3260747)) (node (node (lf 8117414157133615939724) (lf 909801898499457032) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 936859236700815496) (lf 1062960569982451786) (lf 936859236700815496) (lf 936859236700815496)) (lf 16846315731) (lf 7379454313390888255504))) (node (node (node (lf 4765048839) (lf 109962706092076) (lf 4765048839) (lf 4765048839)) (node (lf 59926403964941) (lf 7674728321559367811092) (lf 59926403964941) (lf 59926403964941)) (lf 134705007206611) (lf 139104127525053)) (node (node (lf 1187983) (lf 123159932829786) (lf 1187983) (lf 1187983)) (node (lf 11363716797751540088852) (lf 1062963868517138468) (lf 11363716797751540088852) (lf 11363716797751540088852)) (lf 794719) (lf 3359007)) (node (node (lf 14429905047) (lf 14966980688) (lf 14429905047) (lf 14429905047)) (node (lf 1613893) (lf 8117504242315940200504) (lf 1613893) (lf 1613893)) (lf 7181262891) (lf 3359067)) (node (node (lf 1826967) (lf 801717702841630732) (lf 1826967) (lf 1826967)) (lf 1695823) (lf 139104933028053) (lf 123154966773776))) (node (node (node (lf 110512261111943) (lf 109963645616186) (lf 110512261111943) (lf 110512261111943)) (node (lf 129754989961386) (lf 1098959680724336660) (lf 129754989961386) (lf 129754989961386)) (lf 12618104422856248573974) (lf 2056431)) (node (node (lf 114908697059465) (lf 122604942032908) (lf 114908697059465) (lf 114908697059465)) (node (lf 466999) (lf 101166478721066) (lf 466999) (lf 466999)) (lf 1153045214564941984) (lf 3309867)) (node (node (lf 12550643867) (lf 666607518621007880) (lf 12550643867) (lf 12550643867)) (node (lf 43435608825863) (lf 7674737350748855124028) (lf 43435608825863) (lf 43435608825863)) (lf 138554371817700) (lf 3309929)) (node (node (lf 1324114369164148775) (lf 8707664920497642422284) (lf 1324114369164148775) (lf 1324114369164148775)) (lf 5436465225) (lf 16577880247) (lf 1277980))) (node (node (node (lf 9597722763) (lf 1753174) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 909824986230177828) (lf 1466419) (lf 1466419)) (lf 9224371956933029675210) (lf 141304157634784)) (node (node (lf 10403094675) (lf 1004413778718703654) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550665754) (lf 7674692309255023198258) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7315726437) (lf 3522875)) (node (node (lf 103914386186381) (lf 9002812823478508863496) (lf 103914386186381) (lf 103914386186381)) (node (lf 57729259987013) (lf 936856481612562500) (lf 57729259987013) (lf 57729259987013)) (lf 893009) (lf 3375485)) (node (node (lf 57727112241161) (lf 1062926485121990668) (lf 57727112241161) (lf 57727112241161)) (lf 123159329702032) (lf 140754200477880) (lf 94569274638376))))) (node (node (node (node (node (lf 1138821) (lf 109962437656616) (lf 1138821) (lf 1138821)) (node (lf 57727112224777) (lf 882786895388770324) (lf 57727112224777) (lf 57727112224777)) (lf 120410953392339) (lf 8255135803)) (node (node (lf 11476885643) (lf 116562057658446) (lf 11476885643) (lf 11476885643)) (node (lf 133603213598867) (lf 1098976173398310948) (lf 133603213598867) (lf 133603213598867)) (lf 53332555817045) (lf 3252619)) (node (node (lf 12013756563) (lf 14966669354) (lf 12013756563) (lf 12013756563)) (node (lf 103916399583387) (lf 107764085456946) (lf 103916399583387) (lf 103916399583387)) (lf 7315693605) (lf 3227973)) (node (node (lf 121506840682645) (lf 8117414143935113560072) (lf 121506840682645) (lf 121506840682645)) (node (lf 57729796874309) (lf 129755526299716) (lf 57729796874309) (lf 57729796874309)) (lf 7852679251) (lf 3383707))) (node (node (node (lf 4630814725) (lf 100067101294636) (lf 4630814725) (lf 4630814725)) (node (lf 12550758539) (lf 7231925398996240449556) (lf 12550758539) (lf 12550758539)) (lf 64327672045651) (lf 114852675792886373586534460)) (node (node (lf 702640716170477700) (lf 136352864600136) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4094107669) (lf 990899676335603748) (lf 4094107669) (lf 4094107669)) (lf 139103053766813) (lf 3375385)) (node (node (lf 116558702747780) (lf 1004418178778546244) (lf 116558702747780) (lf 116558702747780)) (node (lf 103916399599773) (lf 9002857885863061717048) (lf 103916399599773) (lf 103916399599773)) (lf 15503777959) (lf 3490127)) (node (node (lf 221207) (lf 9127657480) (lf 221207) (lf 221207)) (node (lf 58829979607051) (lf 134154378182736) (lf 58829979607051) (lf 58829979607051)) (lf 8121131123) (lf 109960827043856))) (node (node (node (lf 11208351879) (lf 123156845821996) (lf 11208351879) (lf 11208351879)) (node (lf 7315365933) (lf 9002902902068126203924) (lf 7315365933) (lf 7315365933)) (lf 134705007206597) (lf 9335178535360133824700)) (node (node (lf 1695887) (lf 138555109113976) (lf 1695887) (lf 1695887)) (node (lf 93696104730989123407757334) (lf 15838576676) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1827035) (lf 3178789)) (node (node (lf 1261038684136980500) (lf 15839518828) (lf 1261038684136980500) (lf 1261038684136980500)) (node (lf 1459221260487139332) (lf 120958627840056) (lf 1459221260487139332) (lf 1459221260487139332)) (lf 16040943819) (lf 3375457)) (node (node (lf 2214830097) (lf 9395535884) (lf 2214830097) (lf 2214830097)) (lf 114912858300615) (lf 1117027414004498644) (lf 9298113855443775946768))) (node (node (node (lf 756683911430455428) (lf 136351925076026) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 16040419495) (lf 828755793682972708) (lf 16040419495) (lf 16040419495)) (lf 1108007568553951430) (lf 1153058960071049438)) (node (node (lf 720655664502898824) (lf 14966489108) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 991289) (lf 8707755008982864412714) (lf 991289) (lf 991289)) (lf 942183) (lf 3244337)) (node (node (lf 14698111115) (lf 846751500763168776) (lf 14698111115) (lf 14698111115)) (node (lf 118211393167559) (lf 120958896275516) (lf 118211393167559) (lf 118211393167559)) (lf 138554371768492) (lf 3457393)) (node (node (lf 15503532199) (lf 103363488743436) (lf 15503532199) (lf 15503532199)) (lf 5436416017) (lf 2039929) (lf 136349911810076)))) (node (node (node (node (lf 1204363) (lf 117659019165736) (lf 1204363) (lf 1204363)) (node (lf 101166412513416) (lf 945837291111481364) (lf 101166412513416) (lf 101166412513416)) (lf 120410819158163) (lf 16980598971)) (node (node (lf 80999653353768227677749252) (lf 136353267253326) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 133053390676114) (lf 1062950674377408548) (lf 133053390676114) (lf 133053390676114)) (lf 51133398294557) (lf 3326211)) (node (node (lf 1220629) (lf 1004413779524010034) (lf 1220629) (lf 1220629)) (node (lf 846779546229620890) (lf 9002947954557074407474) (lf 846779546229620890) (lf 846779546229620890)) (lf 16443613413) (lf 3162439)) (node (node (lf 103914386137229) (lf 107761266884616) (lf 103914386137229) (lf 103914386137229)) (node (lf 12101532530700077023240) (lf 8707773038774536716358) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 7718199347) (lf 3539327))) (node (node (node (lf 10000375941) (lf 113261241024556) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 801722104512135188) (lf 1417261) (lf 1417261)) (lf 64327135158293) (lf 139105067180221)) (node (node (lf 774704907479523460) (lf 119860592590926) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 7852204053) (lf 13288128548) (lf 7852204053) (lf 7852204053)) (lf 139103053717661) (lf 3522841)) (node (node (lf 450583) (lf 1004413780866187334) (lf 450583) (lf 450583)) (node (lf 103916332482716) (lf 882806689014251576) (lf 103916332482716) (lf 103916332482716)) (lf 8121032745) (lf 3277139)) (node (node (lf 1319063) (lf 666609713080860684) (lf 1319063) (lf 1319063)) (node (lf 1486246157188947978) (lf 134154512400466) (lf 1486246157188947978) (lf 1486246157188947978)) (lf 8121131093) (lf 117657408552976))) (node (node (node (lf 13356032135) (lf 113261912113206) (lf 13356032135) (lf 13356032135)) (node (lf 59926403915789) (lf 9002947938064399990804) (lf 59926403915789) (lf 59926403915789)) (lf 1098999269653364932) (lf 1007711)) (node (node (lf 1140957193) (lf 9298276022413756923988) (lf 1140957193) (lf 1140957193)) (node (lf 100617327796375) (lf 134148204068900) (lf 100617327796375) (lf 100617327796375)) (lf 12987084341976450695248) (lf 3326245)) (node (node (lf 1269787) (lf 6936606350433440595976) (lf 1269787) (lf 1269787)) (node (lf 116561655931012) (lf 1062950674377801784) (lf 116561655931012) (lf 116561655931012)) (lf 15772246187) (lf 3490145)) (node (node (lf 6509830161) (lf 747674510937079820) (lf 6509830161) (lf 6509830161)) (lf 8781650092566125297862) (lf 8121147447) (lf 92369446043676))) (node (node (node (lf 900812294115631238) (lf 116561655005256) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 15973302438) (lf 93465468026916) (lf 15973302438) (lf 15973302438)) (lf 9076798001593970114710) (lf 8658067553)) (node (node (lf 936836693155233928) (lf 122608163455012) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 16644513974) (lf 129753781469226) (lf 16644513974) (lf 16644513974)) (lf 1925349) (lf 3408183)) (node (node (lf 51129237020685) (lf 1062924286098178056) (lf 51129237020685) (lf 51129237020685)) (node (lf 1035945575865450695) (lf 990895279094595644) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 1958123) (lf 3252619)) (node (node (lf 1035927981128999046) (lf 8707754992490189996044) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 123709085573265) (lf 13872528070710259417144) (lf 117658213859356)))) (node (node (node (node (lf 1409359877) (lf 138549740404776) (lf 1409359877) (lf 1409359877)) (node (lf 12349415560) (lf 1062930883167944724) (lf 12349415560) (lf 12349415560)) (lf 133605361344659) (lf 16846250171)) (node (node (lf 86321394720907) (lf 136353804124246) (lf 86321394720907) (lf 86321394720907)) (node (lf 7852204083) (lf 936852081955274788) (lf 7852204083) (lf 7852204083)) (lf 68725987057693) (lf 3211529)) (node (node (lf 696341) (lf 1004418177973239864) (lf 696341) (lf 696341)) (node (lf 1126002723126591642) (lf 9003001997752602951730) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1892455) (lf 3424585)) (node (node (lf 6936696433977169445004) (lf 108860778528776) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 114912455614601) (lf 13288407110) (lf 114912455614601) (lf 114912455614601)) (lf 16443662515) (lf 8264843985735028801552))) (node (node (node (lf 1105927) (lf 123156845821996) (lf 1105927) (lf 1105927)) (node (lf 7315234859) (lf 7674692292762348781588) (lf 7315234859) (lf 7315234859)) (lf 64327135043605) (lf 139104664527069)) (node (node (lf 5301723143) (lf 136353669906516) (lf 5301723143) (lf 5301723143)) (node (lf 7852040213) (lf 1098989367538040868) (lf 7852040213) (lf 7852040213)) (lf 1135030266232520860) (lf 3440925)) (node (node (lf 14429642899) (lf 1004423676739420234) (lf 14429642899) (lf 14429642899)) (node (lf 138551150084252) (lf 111063023042616) (lf 138551150084252) (lf 138551150084252)) (lf 7315742795) (lf 3424599)) (node (node (lf 1269903) (lf 666609717644263436) (lf 1269903) (lf 1269903)) (node (lf 128656686538890) (lf 16375513192) (lf 128656686538890) (lf 128656686538890)) (lf 136905641320661) (lf 109960827043856))) (node (node (node (lf 79791760605864921497911300) (lf 119858981978166) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130303739125901) (lf 129752305074196) (lf 130303739125901) (lf 130303739125901)) (lf 9003002017000365523092) (lf 2105583)) (node (node (lf 82209907356971112272592904) (lf 666607518017028104) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1107986675685179542) (lf 114360350015526) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 12987084341976450596896) (lf 3162411)) (node (node (lf 85232590957988797898440714) (lf 666607514057605128) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1630279) (lf 8117450201319434911804) (lf 1630279) (lf 1630279)) (lf 13429788191944845590572) (lf 3228003)) (node (node (lf 123156108116112) (lf 8707628891700623392780) (lf 123156108116112) (lf 123156108116112)) (lf 8781650092016033906830) (lf 16712130775) (lf 100066027552796))) (node (node (node (lf 5033271307) (lf 138551887888456) (lf 5033271307) (lf 5033271307)) (node (lf 368657) (lf 846774590507466788) (lf 368657) (lf 368657)) (lf 121510733439131) (lf 17249050873)) (node (node (lf 5570256915) (lf 1826852) (lf 5570256915) (lf 5570256915)) (node (lf 1531963) (lf 7674674294856513683506) (lf 1531963) (lf 1531963)) (lf 1990891) (lf 3391803)) (node (node (lf 86322065875085) (lf 93467615510536) (lf 86322065875085) (lf 86322065875085)) (node (lf 1035945575865442438) (lf 108864805060676) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 909417) (lf 3506553)) (node (node (lf 3825541159) (lf 129751768203276) (lf 3825541159) (lf 3825541159)) (lf 114912791167120) (lf 1153058410315284664) (lf 138548935098396)))) (node (node (node (node (lf 2483134469) (lf 116559507521576) (lf 2483134469) (lf 2483134469)) (node (lf 12550774955) (lf 7674611227969055965204) (lf 12550774955) (lf 12550774955)) (lf 1089990970819895442) (lf 68727329366109)) (node (node (lf 95117487743109) (lf 138553498501216) (lf 95117487743109) (lf 95117487743109)) (node (lf 3422855189) (lf 1098981670956531748) (lf 3422855189) (lf 3422855189)) (lf 139103322218715) (lf 3244301)) (node (node (lf 954848892909928580) (lf 14966816828) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 68723570860061) (lf 103366441533496) (lf 68723570860061) (lf 68723570860061)) (lf 16040911047) (lf 3293515)) (node (node (lf 8117414155484147122316) (lf 8707773004689676255240) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 110514207752328) (lf 945870277937086544) (lf 110514207752328) (lf 110514207752328)) (lf 16846315699) (lf 92368640737296))) (node (node (node (lf 9597689991) (lf 7600959372857044434988) (lf 9597689991) (lf 9597689991)) (node (lf 4094009381) (lf 107762072190996) (lf 4094009381) (lf 4094009381)) (lf 121510330785941) (lf 9445872513900345131228)) (node (node (lf 13892722831) (lf 136354072559706) (lf 13892722831) (lf 13892722831)) (node (lf 11363716799950965997588) (lf 1098992666072973348) (lf 11363716799950965997588) (lf 11363716799950965997588)) (lf 778331) (lf 3408159)) (node (node (lf 963870385950048390) (lf 14966997074) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1459221260487163973) (lf 936849884542795832) (lf 1459221260487163973) (lf 1459221260487163973)) (lf 16040960235) (lf 3391835)) (node (node (lf 1826959) (lf 828739301008506892) (lf 1826959) (lf 1826959)) (lf 44535523139655) (lf 136905641205973) (lf 7822347307946563190800))) (node (node (node (lf 92918464454789) (lf 1523770) (lf 92918464454789) (lf 92918464454789)) (node (lf 129753983303820) (lf 846767993437601828) (lf 129753983303820) (lf 129753983303820)) (lf 135804116164807) (lf 2056415)) (node (node (lf 88520417976457) (lf 1004400582834143244) (lf 88520417976457) (lf 88520417976457)) (node (lf 8120639543) (lf 103365502009386) (lf 8120639543) (lf 8120639543)) (lf 9445746397716005126304) (lf 3326251)) (node (node (lf 14698127515) (lf 9002677715489687502856) (lf 14698127515) (lf 14698127515)) (node (lf 56630687948871) (lf 891816087292264508) (lf 56630687948871) (lf 56630687948871)) (lf 1135037413930598572) (lf 3178861)) (node (node (lf 1324114368224616454) (lf 101164465455116) (lf 1324114368224616454) (lf 1324114368224616454)) (lf 6510223439) (lf 16577781975) (lf 113260167282716))) (node (node (node (lf 10403029131) (lf 1785946) (lf 10403029131) (lf 10403029131)) (node (lf 3959873587) (lf 936846584397053988) (lf 3959873587) (lf 3959873587)) (lf 9224371956933029675162) (lf 3162371)) (node (node (lf 12013707411) (lf 1004418176765280294) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550600218) (lf 103366038880306) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 7852597349) (lf 3350935)) (node (node (lf 121506572230797) (lf 101164197019656) (lf 121506572230797) (lf 121506572230797)) (node (lf 40136939708425) (lf 9002947964452679057476) (lf 40136939708425) (lf 40136939708425)) (lf 1056873) (lf 3391869)) (node (node (lf 3825541157) (lf 9003074034455920082956) (lf 3825541157) (lf 3825541157)) (lf 1728595) (lf 140754200461496) (lf 7379472340983537303592))))))
set_option maxRecDepth 524288 in
private def p21173 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x81c0ec40c3832a0964057406b8c7a158a000c579169614445968a8d17e200041268b4d09f601ac3af870b0d1a1b3406189df01022b74340c20304620762061c4fb049a2d340008511165a01ac3af870b0d1a1b3438386870d3e2a345f8800f09e22f8c59b868115ba080c0ec824b05422c7c0618af88d031c0c34086d7151a01cc11c853d04352f8e039800f000e022456e8239012a0adc0b6811d146915e62bc8a8c8ebf0cfc2118be88c3f13b41cb83728af3154c000824d0a2a1d7c30f83990af11d7e2a9824d0a2a00043af8b4d166e020c4ef801f17c61b5c34086c717da0a8457c4be380022cdc0448add0a72154c12685150ebe01cc10e82f717c52fae03d821a97a3080c54646d181fe0042000ca8d049a2d34000802b075b0adc51a4001951a00041268b4d00220adc1508a3501fe2be2000c3ad17d62c7c2778919151a007c4ef800115ba094c368822c80030eb4546804315a207d45f88b4b008a2ccc28c803717a200025f8c511151a009c5964beb849a2d341598a8c88c302940bb818303810eb61d6846115191b46020803f000a1b4418381c08ec31dbc3b046d18312037c052446180862b44006824d169a13ec27881f503b20acc1508b1f15f20a3c181823115b90eb65468045166614640218ad10d8e1a04368803703ea077a126c4fb0a262a345968027049a0eb41dec6cd0d1a1c2c1a143ad951a144c596802709f62d1c546850f04862d2a126cbeb151a144c59680270a1e2d2c27d84ef09da0de41c3837d07160ef459d8b3312fe28d40228373078e2cdc29b83ad08c22b7410181d9045e093414f822d163e0c0c57c4461847611825f5ca8d0a262cb401384fb17d60d0c035c37900d52fae546850f16961d7c2898b2d004e13ec385868d0d9a2d1e10181d8875b1b34346870b151a144c596802709f60eb451a83bd06851c6e01d8362877b144c5968b4909da24641bc838706fa0e2c59d8b3312fe01141b9802b079a00445ec80e500d10eb6366868d0e161b1c340871b151a144c5968027169213ec2768b47166e0d0c1bc838706fa0e2c59d8b3312fe01141b983bd075a01dc4ef802917d52d1e2898b2d09de2fc45a383b897e32a342898b2d004e13ec1a34b47885a10cc5a3847516892fb65a484fb09e2246415b81d9146a081c0fa82b3006603fc4bf8ad1051e0a3458f8043059e0c1400880c10382061408e4be78bc604f416a40c386060a3a035c06b17da2cda035cb4917ce030c38186810e3613b4039800b06fa2ccc1b983bd075a14f456e808113be2a34120853d15ba02044ef87070d0e1a7c27d807300d6024a5f3c0271519030e27d84ed00e6002c0618b4d0a1e2d2c5a48a8d0a6e0df43af8b3306e60ef41d6871b0d021b1c230c53103b1030e27d834708462f9c218842b146a2d1c5a28bf109e2003c20f8167083a13b4005800712320dcc23080c30382061c0924bed97da2fc6599837d16912fb6276800b06e60f1c59d8387169101ae385868d0d9a2a34064800b000e07640f8806b019e25fa5f1c4f1001e144c5a68a8d05420a3c57c461f8a222d2c5a4861f0af315e459d475f8476093c56e808113bd187e2888b4b151a01cc0038be3146a2fb44ef824f069e14445a585370a262d3427d844908862d1c5a2861f08e22f743af83ae97db2a345f18a350a222d2c29b8b4909f601cc003808117da2b744bf834f047600641038449088607645a38b450d8e11c4340871b075d2f8e2898be297df008411c850d03b12fb6005800717d703840344be997ce28d40078007067e0d0c2188021168e277c0c8811e97cf14240128437068d2f962f1813d08d52f8e15b8b4c97c300c41a84955836206bc139866105ad253619d812f0b9e0b1c2f786ed0f0e1dc2093c60d08fd04860938009024101c6038824304822552038c94d049225ba037c071000a01ba270c4c509c12f7e5ec811c97bb14dc2ab4bdb8a9e02241db4bd981fa03ec0e04001846e00025ebc57507a52eee265857507ad19260bb81830136070407d8bba8c8f191c32986489777029c008817703062eea36ac4cb07a51a4634886d48eb71de438d470f8d021c3a397c7790dad0006000853904351a26344872e8d071a0c3ad44e78a66139c2d947118d061c425eac71f0db91d7e38d87790ebd2f465e881de8da71dec3694bd38a2611341aa471f8d1a1c7a5e8c6d30ef61b6236dc7790da11a963b786da8acf1da4352413b826e04ec00845638ace13bc2b14139827204d40084bcf8c1a057c23f4bcd809e07ba3bec6f50f0e1df25e5c0ff05192f2602c805f0021172e11082708b8b172c27885c4978f0b9c16e885493af090c120823113ad2f165638249138d2d3e2c0857d169d2bde07f82978b2e0a32149c29705262bdc14e8b4285270aa41498b0e852f2bf458e829716c92f0e0d881b70339265e1be838b132d2bee16482ee94eb29d45e18afa977b2ef45e28293054a29fa5e2cafd052a2a5a5e1cbc3153e0a545814a7594ea0aa414982a5150d2f0e14b82ad14ed2bee5e18a7595f60a741598a7495f72a4414c8afa97872a2457a82a1164d2dce2be858116e52f065df88a5914a0fa43db4bbf87ca0f744584bbd95ee2a2c14c8b1c9777012c0e04bb980620d524a5c02f024900565dc894b002a00644d7494b9772255c00f894a9773005c00e80231299) (ReplayFast.packedGroup 6 0x1d2262cc67918b1325632e8c6099271cd43a384d6992307ac1408010989b19e4626415b82b2056c5e44c27843e309a5fbc09d17ed27560a889d4991f05640ad8010991b05840e049d5863e2752645c1590232066a644c4d7189331240a64c878caa196c3224c858bb6199a2cdc59b0ccd320e34186c898fb057463e4c81843e31840db8c2698ff125c33784d498fb087c6308c7b8cba0c524eac60505fd1c4e12089d48007000c389836498f3135c624814a8f0f19d43c38c0c98ef00c41a74c7584da09cc2b7822c98e71b3c386455184461542638c05f013e03aa637c13905ad31b630c848298d7027c04c801098d30d642e8813308b930162b58c0498cf00bc0534c658c260584143831698c702f4630c21f04e1317e3af83168f071ad435f46bb8d761e0a62ec1550c0e0bfa62dc0bd183d0d36288834c98b3074c25684de98af074c2704c5582be1202629c52706e93146330846c989f02f41384c4d895a1e3a602c0b307852fae04180ac94a315ac1ac83c492ff075426e494d87e20754270478f83a613723c6c359071d1e2e2ba82708f131a2438447878c4a1e163b687488f0304c40a3477f8d1e1d1a3bdc03f008207023abc1ab0ead1de600580668eeb030413646fd8dfa1d4a3b7c10b0b420a3a3b4c005001a0492324c02f0c911186017846089ff143c60244e789fe139a3a8c2e312991d162628a5085c330f417047278a7a2faa380c67712fd1a06281868089ab12f426a42c786760b1a161c33b05850bee19c82fa8787130c1e146bd8e021af237ec7010df91bce38086f28d5f1c0435741ab8ea206aa35cc7510d711bfe3a887268d5b1d4435640038dfe000a367c6ff0d9d1a8e37f86a28d371bfc34d468b8e8a1a2a350c7450d411cc63a287308ecf1da43b347258ed21c92375c7750dd51cde3ba87368e2f1dd438b476d8f021dfa39fc7810e7d1cce3c087328def1e0437b46e98f021ba2362c7870d891a3e3c3868e8e7b1e1c39e47358f0e1cd2391c7870e451bd63c386f48ddb1e1c37647638ec61db23a1c7630e85055e3b781568e831dbc3a046e78ede1b9a34fc76f0d3d1b963bd86e48d871de4361467f8ef219fa394c7790e5119463c786508eb31e2432847578f1a19423aac78b0ca11b163c2865089d71d5c27546c38eaa13aa360c75909d506ae36181aa8d7b1b140d546b18d8206aa347c6bd0355055e358815680071a3c001468b8d16000a342c685000519fe33f8002989700cc224835486030ce418042f986720be217ec33905f90bfe19c82fe88e712fc239445b8982116a22ec4c108b90f1626183c489a712f426944cf897a133a268c4bd09a1049e263812697fb149c5fe4c0d839e3032601c5a118052f8e0e98be28c3f011430f4be986722fa2206c4c708192f3e2538bce87af132c1eb447d898e11f21e8c4cb07a10f3e26583ce87ab132c1ea446f899211ba236c4c908d911ae264846a88cf13242334469899211a226ec4c509b9120e263848288ff131c23f4481898e120226dc4c509b5137e26284de97cb13245f24bd380662f4a624c74b0d531dd43544c4783de148413846bf8d7e06aa622c51106a9310e021804f073d09ae333826b03812a9e027852706ed2a8e06280c10021294625484dc941f283c217842b147d283e528843717011aee38086ba8853283c5518a0708522a9a26bc4bd09ad0d4e016835297632e1452a8433176131063a587738eea1dca61fc4bd039212542694c3d85d20b8c4004c3b808600ac0334c378b4230da61cc15b0136065a61bc10b083930d62a784f89867010c03346df8dfe1b7a170c81505c22152618cc29185930be006806685230a44008822702ca0c52616c04303dd30ae26384c9083130a629285210ccd2b0610f83109427183c1894a0f9582283c2128a12958310cc2168ac08d331d1434c4c278c1e0c52612c15d0339308e2a780890459308633585ab0c45307e0e880a101d930762808532983709bc60cc5730ade13e210ec0750439305e60b8b85070a2dda60bc38b06fe2e5a60ac65b0ca617f2609c66d0c4514160108505068d1c2e3a2870a9823143c31c85c28c3713bc278861a979b149c5e64c0f817a03b2606c4bd0cea0fa426a46498142026c32480470021302e30486770ccd302626584c906ed02be0ea80ae980f088411183b8980b13e42da855c9807042c21042c586760b12349c6930e09300600d834297ff0124063837697fb0b245e64bfb802204e414282d497f3020c1da4bf7899204ec008815903811ee61f483df0f711ad63c086b48c13182c30484f8815f02f407740ab8156001c0574bf581060eda5f9c60d094e19125ebc4cb018e2f5a5f8c08307710f4e13983d3009e0dda206c611081a11fa5f7c5430ac103ae05e80ea8e9f1d443a74bed805e2f640084be98c0e055417e4be3898a12ac26e4add80660d424bfc5bd0c851d7e2d0810b051906862c884f90baa171a0cfc19f035a068236bc2e110991a5e02b86c90d271dec34b400180022d221dec02f023909361f884e080030004288857b16950006000897f151a081c1268b4d09e22cb41de82b705660a8451a8b1f15f203fc147830315ba2fbc4ef802f031e04721dec00112fe2cb41c5869309f60ef22ffc51b03fa00e40ef45fb8bfe19542fd469380322a32346c74b0d0f1a4c35481468af3)) (q (ReplayFast.packedGroup 6 0x249c2388d67117a124c24a88c10fe2067431c832d1256211412788f0838f30ac0468933126e249421281c7127213140d981b9098e22cc45a8489091622e41d587ec838f30ac4998937124a109432f8659098a131c2a981c7116622d44218489091622e46bd87ec875718e40ce421d892a22f207ac0f511cd03e623880f881eb250c4a28423089a111407a8907126a14f41d5892708e22594390871d0dbe1a2407c890d04960bdc10e823911e10eae29e850100420d1c381870d0eb61b3c4b2868111e9092e2cb817181fe0a3a07ac445089a108c07a89471252250c28287070ec21c3435187030eb600844a284fd02e224d20e3c24f11e505c603b853712ca0ebc0b8824f11e905c603b869281eb11142268423128a03d447888f911ea23cc2808021068e11c403b87030e1a1c2439486a30e8603e4476859701fe0a3c18188ef02e20254191849a81eb143c4a28d9708461134222824b1252007c2818347003e140c381870d0eb61ca435186cf03b207c410281f5040e03dc03b8095012603244698921123a11c407a40f792360a6407b40f58b4a03e407a80f791fa245448782c915ed03d607c8077075602541d7809309d203240e380b3080a03d407b86bf11a705c446d8c3b12051afe25d88d305761ba435f424b8496247c2878d978c7215926cac4c709962fe26c9c7730ea935ce5dc84c5036606e42638bd31ae512c631d84b09b2304c40e6866f1b1f1a3426943a98a6e11c41d44d8d888230aa6c5c4c90996362a6a2c4ed1a89362e022839506e1362631b84c5098e112c2584c4b8a22312a6c3c3991a5536162218d709b0713dc2104d81898e132c044854f077535fe31d84b4816f165c14740b5816a02dc33f4d7d8992131c6014d7b865a19126bcc3790992132c4a288d907160e14494893106e20dbc00284ed06a135de08084209aeb0b241764d718992131c6b84c2b8b2a30aa6b9c197096535c6080841a9adf131c2658d6d8a860eca6b5c04506e1189e33786269ad318640b4831498a709640554bdd809e314a01ec03d03bd259603b8bdc92b31bdc17e495792b20a84151895692b3256415b89649acf0ffc242847d1acb11c445945658a8a09542b24d638a860eda6b0c54f0771357e19682629abb01dc0494d5b8962057c25c4d3182da34c238dc519070a1c6a6acc51b03c1355e28c83850a653556164828c99f3178c67c4d5386de0ddc02283a292a3007c00c89509aa3003c05647898f120d1a369c6d30d91353e00780a881f303e42c784049a9b143c2e44d4b88e21012348c6910e19352600580a89a8f002400780a697bb11c41d74363871a146401d805707c60d8a349c09509222f7200dc01b068a1a4c02b4d4589e615926a1c4f30ab935062a18bf49a7f143c2ae45c389ee170a69ec5950202111420e4d258d921a0c6924d3b80ea024a69cc54317e134de00580a6878f0f1c5ed4d35808a0dd2699c07b0a7a0eba698c07701292ee62898bb89a5f1bc435681469773111c5dc4d2d8a861572695c02d06a134a600781228d3f1a7c365494b8322252a693c5111a4134961be85191839348e08081229a4300b41aa4d1f86721814362485d863a2172639cc7303b1347627a83731a371054237459b8b3e166a312c6050c4928ce5198b43056e2a2a2e5c0111546172a68cc51317c1345e2dc85c11831345613882730446079c27c4d1387de344632b84e09a1f0fe41d14ccf839e02cc66784d69a1b05a430c847e9a1719dc2de85f88f0b19bc3c240bb817202ec0084d098956341e33d878e858f054430282fc8267174409982c688b704c42e6845a9a0b33a40564d0389ae33f4379c6f30ea5340609d846c97db02045f64cff810202b2084c2e3021133f6171812f0b9e0b1a4e4c2490486272267dcacd048227f25e2cbc5048609044fb4cf9827a11ba67bc1cd029533d62e685ec821304bc6764105821204140e04cf3826233b2678c531071d33be1cc802d00d933b63398c79839a31e2675c005001602b2609c603091a304a674c15d0381339e0ae831499cb15d406383d499c70e541094cbf826632fa670c395042d337e1f288a6984f05745094c0782ba309a3bfc5750f16031c1398c0703ca079c1ba83d68d6f04cc2e881ab0de20b12359c02901491ac6203846a819b12f4098877f09ad032e0a88339038e03340b980cb019e1a3e35886a90289033635b86b30d521a3c066814499bb143c2e141e18072078266dc65d08fd336612a8562998715d46614cd78a9a08b23c3c6050f0d0bfe0d382fe99ab04440e28174996f32dc0ba4cd3805601a2168c13505a13346136822702710a061408aa2999f0f0c666c7250e992fa613f8be8998f04cc6634ccb81fe0a22664c13d08d91e1626987850c45331e26083390ba209fc16286518de61942662caa304e5330e06382729983165c6084cbf8ba20b1265ecbd718461e2a65dc00d023932e60b181c0996f1ae437d4cb5805e0292659c1e304de09b43308cae9963078c1398caf83760b5a656c40717c91e2e063878a99571a0c3824ca980a2076c10a4bc3833e2f0c0ce80e90056016c6474ca780623112652c02b0ef60042651cb6d147210dc5aa4ca18ef6019a64fc78509a532760db80ee849b075433c824c9937148c1ba4c498392044c6248c3e9933057c250819c992f03fc091473f8e7e) (q (ReplayFast.packedGroup 6 0x163429d86c0810700dc22688e70a261a4c5dc89431b2a24d46c6893f08e2020c49e8d8711b200ec68c837900f61d74079842311aa16941fa84bb01221014395820b0e2214cc0a183650b9a19c42f685771b2502466c6893f0b1a162c272844d11ce2ee44a18d95126a11c446a85130b4a0fd425d8d1906f2020c49e8d8711b2082c29986710aee1d543b985ed055623da041c4c70996050203dc0371b1a24fc22688e701e6108c5dc89431b2a24d4238851312021a4c26384cb0e621c7c04180f9080613a404889471a320de403d893d02830efc457407b8d32365449a80311b0e236401d801704161a2c02b807300f603244838257015102464898d95126a11c446a84bb098e0ea41d783bf078201e449e8d8711b205040a186b712320b2442b408381e6352a01bc69307ea1c8449485010122034447380370ff606f447088f7128e24fc48980270b1e020c3618703068506fe5fc8934810714d429b8083126906f604888e70d261c8401b892912022bdc12582c90a0223dc4a38919004e08141a1870d0d9e0764152823b123e0c0c4834091837a24a408b86930e4206fc2598501004a0d1438686a312861604048893d03ba0384470807500ee241c6c08934812300942c0893d03ba032407088e102de02420dfc93f1252043c0df84511286131c2bd8947108635bc49a41bf8cca06fc2bd89470a1e18dc2ae833f8a8a09c20eec4c509960fe20dec69306ae0e7c49481170e42140401283450e1a1a6c381870f004a045c34988d904161afc1b1893c81ef083461640e98db61a5201bc8e701a2251426387fb006e23d446e8d3917a6362447988f111f21404212833f0e061ca407c88ed01d22bdc16488a281d3239c57b85970496034446e802f0cbe06f40dc866305ae03a418a8081192103a632c866301ed00de473803701d103de2fe8c1081d336244a14037928a140c47380d1098e1fd44708d3901d200dc27e8925004e10941a287030e1a1c1436d86cf0d06145c28d80f7123607d414c890f15ee0b040ee451b898e34e428786390d021594482451789fa140c1028295054a14cc487891b0bce3302074c9450a061fec32c8663124e009c1a187030db603a42fe8917052a0a944888cc1123903a6017894501d2063c12c878081d31fec48e829912222bdc16082c911fe146c0fa81dc806f1fd401b83d908e2251407485171146080c23880510cb213142648663098e22ec45e8821041a17f445f82e719e5228e3328845837e09ca28bc9450992131c265839f154e084c101882081d3131c451403788e203443fa88e1128a140c47384c50992131c26588450a2e22b445580e906e2162401b8929127a23641f08207003503a6238893d01d224c22c4c4c9099635aa28bc9450992132c1cd83a306ae354c02284f50a2e211401785030cbe06e44948693004e16240fa87030e0a1ca434180f90a66244c2f380ff049630440088081062921162128928908710946b247fb888a35c23facbd311cd1eee164828a877714445f04083898e132c04183ba8f030f6c056472186fa24a2385c0d111c11a861468316896710f461544b1995630721fac51b0a321a4a1edc00f023903460688d810cca06fc13840d1928a131426380d111ce23dc281801f0f0209042c386cd0d420f6c1fa89391a6212ca1fac9450a06007c120858707ea24d21edc6cd0e1612c4224844b07b50fd629b807709621c84211844908960fd23c0c01f128a140c2c386cd0e16312c2588d8907b51d6e07f811c8b0f007c2818241168d0fd636386cd0e160d1c493892d07ea161c3614721898a131c36686cb0d421d8404a855702da187425a471d805630bc091471b871630022bcc5030af11a260c984c5098e112c6bf45e98a8a08b22c4c343070e24f2258c43f1ae10f6e4948949127e10ac1a3424f898a131c22384b11ae5034606888e681eb1fd424588c281d3131c2658381077e22aa068c0f51286093c49a80d11b0a196433185f5098e24fc23888be81a3250c07a824f126a36144a284c9098e16244a485e9127e11c434481cd01a222ec07484d681a3131c26588af077e0f6c49880d1114503a60e682db0e961aa43c040d1811a06fc0d984c71b160e4c46c893d01d203443dd4689898a131c45e4589929217ac48c44fd8992132c28d851911fa2a9c497440188020d8433f43f58992132c28d851911f62a9c491424f9252198c07a86590bea250c4a284c5099614040108589068e1c0c386870f0d46252427e85eb12321a2438d88d903fa00e41278d790036032406883f51279093e46c89450a020de412783a28e3700ac47b82a1122635f407f844f02451a2649a80770042251426484cb12022a9c344839f041a30ec06480930dbf090447b46898d26240449a868911b21c6c1df893d04161afe01d837d0a02131426583f50192006a349c4c90996240455389308d1300ac10685b3808601b22c4c431129113f627e89488a0b13242638d7689fb0084280865f0cb213142638431068e1c243b184fd089e232c4668489091616cc46787fb0b0a16242c38643065605c448844fd8992131c60188f707570a84489424f898a132c00d80c907f1071e0198c4481eb03d44738bd31286071c32f824f075613f210ec4c5098e123c10e44fd985624fa1d5c4251acd093e615808d0cbe13140d981b9098e) (ReplayFast.packedGroup 6 0x2ea44d28b95003215e41c2803b0d2d274609e82d6939f27f42c089f28da71b4c01e47518ce21d420efc9cf03be27b21aec9d103be27ba1adc00d00d1077e1ae835b03bd2f3e109826715d616045794bc3905a2e6613b87a88d03009c3404ae98af6268c574801903b21b1c397872717ea2e625c9c267042500f628e803c94a31bfc1e24a4d820e29324ffc0e714a203aa340cc730d0125f600f8d3b0d3f1a7c0ec497b95ce0e14579497592f6099c4ba495f905a255e13a880883d7255c4af829f12f9068e05e84ed0cca074404b809d02fa0cac0e081a303d527760ea8d1083d729bc63a41a38cca04e467481c118ea05640f58010829b05340d181488fff069c0ba422d8486275c120822d060627fc15089dc845b13c4277824313ae090411689ff001e0a8414789dc8f3b1ffc13b879c91df285c4774b79954e2ffc1364b7586e603141364b4784ee2c6416f87a4968309dc3d64b1984ee1eca585c16117912bde0ca8336959b0f64028806d07e233b440941f7841207dc5314ab3969e2d042bd8b3e9553013c2ba84fc94f7202c1ef881294df012c0f7496f959a25bc1c58aa892ef305c4bb499784ea2052495c92b132d29a61518a0094132acc50482a314f5270e3c783f88f4f09dc3d342498492270a50bc27504ee1e6a4e5c555115126ee4b58ab907122a924c5c275100d17fe2ff851492db05a418b496192c207ec4b649638096262a3d1ca150af6285a11bc9630f4608dc537838514d1265e5388235139525c605489238182248a4b1c96f046e258a495c249046e26ea362c95712e11a1655e823714d5055e03c82ef05020cc2078c9a7132e263a03cc1b7125609b2029c5ab0cd602cc26181cb0bda1ddc3b886ad0dfe06ac68f86c5028e052c1e180f100f2180c088811500a6055c3424a4d860a0a3a140c28103763342140c6650cc2070414082d88073005c01c4a4b949a292a558c57507e52ab660b89a694c32e8c2bd8ba4949b16042be8a5a949729342bd8a4a94bb0744529c3f301dd0afe08b85af057d29460ea83f2948f195c33085fc945f19ac2d585ec9457001c005806c8eaf173c097875694532b140fd8a609393010c02082d8933319cc0e684d6932b078c17746dd8d321b72052c02f014926362ba83f693170b2c0f74951931615f44a8498b959a160455e49658cae19842fa82ee92a70f2c0278372924f01fc0be80ac8bff00c42ff47a3959a249c4b743c187821e8a4a8c57b157524f63ff82790f4524e64b58aa506fe2aba39ac03b00351c561ac878d08ba1cd438a49379072236c413493387e202ba497c94d106d24ae183808718e9249e1c28ab0924b064c0904923810209b2451c68d09ad0f261e48bdb114524863978726923b06ec07345ff8cba195c0f1826704d618fc0ca832f0bfe02b2350c57507f106260c480aa8bff003c03f86a084d7099c32e86650cae1984198833702ba06242ff826a923712ac1fc40a5831e047400780a48bff17fc18b4917832a02aa48ac1050841241632b86610be9240e2fa82f4919f233c562490183c60b5a47fc0bd01cd23f62e785ee91f700140268d0491f3155413a881691df1e8413c87fc91bb310426b48db8ce2173c2c185ef0ee61d9246ac0bd04d9234e3a687670b05233e2bd8ac6919b02a405688cb817a074407748ad810202a2455c1ad036e039a451c775076d17fe081828c807300e42ff80e900ad222e0708843805202a2410c1d1032d1fd61e48bf48fdf17d441c4781826231e23aac04506e5187e1e5861e8e63074407343d397fe0f4a396cc191a291ade26086b68e57073464440cd839a03321b6c5db06d90ebe21283ae87c30f84667471f939233ea38dc021068d1c461938c7c8e1f0f7452846818a1a1a022bcc0190af107f60fe8d588d9f009c4a846c18bb6346a163c31f058d1afe1948c068d37074c64c4693839231fa345c4c7179d1a0601383428cc706b40db80ec8b1f0cdc0ae83168b1b140438d458b88ea0ee21b6c13b00220db4236412597b204922bbc1d1178515962f18cc882bf12940af453b8b9e0b1229bc21f1ad114d6040807d04e1135626a8ccd0789057e203815f08fd146e0da81af0331145e00681371a3913f628f837289d301240e043e787ca0f9c3de44e589ca0354069895289cb268406789f087eb048c0cc43c184ee20aa1c1c4e507820fd41c28382878313941e0898d07022642272c4e907ea13941c144e98782262a272c3f5071a2dd21c1c38316f90fd61c483f489770df41c38aac88b7116c14f82b7161d116e52782a11455100e20182a1053e291a201ca29056e2c2a200c40116320adc517440185420a7c52e43f587160dfc5c94383871a0e0c5bc43c18782268c1be899487830e1c1bd8998877f166c14743af88e203e424d87410e590ea624a8a5286cb044408b87e086c70d8c24583df0fbd0d8e1ef888a847b09fc15d42058ada13e20eec0b307c615ac1e241bd810208b20a1c6770be905062638cb8812b19cc67a407b8ce60734649845a806f1a4c0d981b9098e132c01b8d8d00f6238449f80d1003a043c1278199128605bc0418141126a36041da8d6f120e01cc4a3823d012a1fc43f584010d39050623887f081231324263848b1175020e26487ee80f700dc018851306aa01ec28188f680f700dc6ca89351b1a24fc03d83f50106)))) (q (q (ReplayFast.packedGroup 6 0x4ac10888d505b62f6c096864301ae01e432586710afe070444b81290e2904b625484ad06ca048451f8a4506fa295206bc8d5043202f40ea80510a1e154c32e86650cae15a426f864301c20c6403c82810382120419781290a36043c0a486a70d561bd43b385830a5a219c62e889a80ef13b403287550aa615a4330888f0ce214b42c187650ee601dc2f785cf0b9a213c095888880ef0b6c171821103c6213a01ec4ed00ca1d5406481f10a1e195c330882f04f61b8c36d87ef00ca20ac0f880510aa615a433086710a5a160c3b28717071e1e3401e8833045a04ac41340038346006428786570cc2000c06b80770bea2c6203bc2770f6215d43d580510ad20f7c13b81cd02121a943d2874703c61c8c10882db19da06a409883c500ee1eba06bc1a300ca035c34b887307ba15d444640d78346006428786570cc2035c2fa8575111a13b4032875510e601442a985690cc22274338852d0b061d9438b878d112a04ac42982e31081035e0d1800300321d44032805109da15d43aa80d709da01942ba87550cea01442a986610d9a31e409781310e321fd4095c1e303be084206bc57505b6084413381e30aa61b3406b88750212212a06bc51107e612ec1188ae506fa2b8a001c1a300a20064287855310a2000c1c8407786ae1592001c3790aea20bc02886570ad2198441b87ef0f4202cc0e783e90cea042429986a507c2209c29587470e9a078c39185670422077406b82db00ee33b43958131025604b408a8002897712ec55048518032154c28781a300a201941c841df83be2352424c52d17450e4632b85690cc220dc415867507ca0734299852d107217dc17582db07211b6609886d88ed7234c105820312d1133e097853a84d717d44cb41a3834609d413588088347006428786570cc217d413588ef099e235405e85750032144427784ed0cca068c0ea893311fe248c0de884911f60dca0d1c26b107219c43fe852f0aea20bc47780190a1e154c2b481a3106d133e00c850f0cae19842fa826b12ae133a23ec48108fa058c20e44cf84d623bc42889330aea006428785530ad21ff441c882f106e14bc33881a387be160c3b5874f0ac615d441783df0cba195c2b48533099e070c0e4848511fe1f540d1864291a72aec10089a290a32aa413580190a22255c424c7fd105614c4556483f8ce61b2a3a8c50f12091b661ac85cd08b91b2e0e68d028d4b19d426b44cf8cea133a2ffc4011429100e2018a0884d7006410981e30a1e195c33085f505de085a078cc1701e108b6296875082af0fb41d14019919e006411882431786257c0ab8065045a084a0abc8cf0032090412186cb0db2055c4fb895f1786233c00c826b041a235402c80bd0aea090c277866501c2037c49181bd0d4a27745e48873111a058414f83dd0382040c586426b8462090c11f84f1042609ac13385bb13ae17fc57043f597b204fa116c26715dd055e3658019119e257c5e1884905de235405e821300be13bc0ab80df124606f409c883e82af02f4109805f0482090c11f8665139e27a40728079045a055c0e082810b8218ec09a83f5065d21264ca895e9083227446d8852907f199433082d90dcf0c2c0e046d98d960b6c00c88cf12be13b433086750dce0bac34b85750db2084c028875518f204a4097813108da2142373c6cb119e00645e186e712bd1b662ba84cd0db11b9e0e68675099a0b6c12184ed0cc21a5c36684d70e9615d435486e704262354028875519ee04bc098871903be1fd6425852d10a91c6644b852d10e11b9e2ba86d98462090c10683f3179d1b360e685690d2e14ca135c231048608fc13381e313ae09ac57046cb8032233c11882431786257c10b821104ce275c57980e10b022baa34bc3e507be15d443645338cea234c26b40238426265410b40199786257c011806500321b2c29986968d9715f42c089aa8d2f257c5e1802300ca24cc41b453392be2f0c01180650426085c0f182db0cea0e4663c812f104d00664678bc312be03240f884fb0032076436586e704f50e160ea8d1286bb041c0e04023804620aa0efc20d19f204f416c810b0ede089c5e44023870a257c34b820d05b62f0c02c805103e2233c1c882eb104e04bc299883703aa032427d84ed0aea02f446a827b0eaa20bc37186e50db61b240ec8023003e1a940ef857b06b91a9633280e117da292a299c67507ca31e21c8c3850d2e257c16d8bc300a203240f888cf09f620e4296857504f620bc37283dd0d9207640138023072214cc0a646978cae19842fe800112be084441c82e303c6209a2d3c565106514f61ef810889d726541094385870a0f645e18575017a13ac4ff43859786257c46780eb015e0e1429e83dd07ca15d4424453d90820f7c2ba883e8a671abc38c44eb919e257c5e18385842603240f8869701c613bc3fa84ed12a6076c27d86570aea099c1c2857b09d600640ec86c70e5e2bb43938b9a89d725e44ce87270e5e1b1c0ec8013004e008c4c8895d069e0fcc22484dc870b13bc3fa84fb070a1b344ba899b1356267c29e85190e4e1b6439786a50d061b1c27581d9004e264c28985330b4e26b21c2c4ef0fea13ec4d4801903b21b1c39783850e4e25ea1c2cb9d070a2e3a366c01903b21b1c366872f0d32015c01d8ae70e4e2e3a34bc0c9042607c427784fb0aea079413384fd15d2) (ReplayFast.packedGroup 6 0x3ce248887e816b0fc4525407b905a296c12187a280ef14b45da4039807215d403b8cdf039a000c2668573105a198433a807b163221d444780bd09ae1d2c39b80f310aa31a444b810905b605243aa851708da06bc05a80ed010215c425341498aea198405e821503ca13f423681af14a504262ba8cdf039a19d40798855025e02f42668c791146014452e81110fcd03ce2ba8cdf0ade15cc33081a90d5e1b1416d80510f02225a03dc997105901de01c882d0d2e255c084807705b60b8c0d48849109501de0848003105a00e403d89570d2e09d4064856f0ae615d43308c1901e6212403b40f381e61b140288ced174604c438c407780ee212a084c039016b1334558407b807213342ba882d17820fec42487a68073220c05a8675105a09d403d80bd0fde13342ba81cd00720f642c083df14f6213c03282e311fa03bc3bb81ad03a21d3c3ef84d3187e12141b1840d110d00e603d857506f203244168275016a042401c4077839a0e143a587730cea01da084c2ef00ca085a01cc1cd070a1d2c3b986751016200461e853d025e00e205ac07b0d1a02d2079c0bd01de03ac0d78282816b073433a882d04ea1fbc266857500060bd453d838505ce1d2c3a487730d6a1db407987cf052204240a4832b10060af405a880c857b07341c287470dea1d2c3b986eb05ce16bc08b82bf0bda228c118864d05fd052613a881711f20522148c82d0006091c11f8571151d04260018b230af615c459240f3839a0c84088829111461254098880d0812203a03dc82d163201ec416827701e615d450b87ab0f4a0f7c084407b905a09d43f785750ad2198450b81e305ce01ea079c2ef105a2c6433088ef0fde078c0f882db0aea20b42b4807a816b15c4395407b8ce616141bc82770f5607341ef83850e961d1c39b86eb0ee61c8c07987af0b9a04c403d85eb085e02d2079c409027a1eb416c85af022e09f415d823f057902d622e8cf519da228c079869506be0d842d680170e5202d4361867f080a0e9c1e147ef800630623d0cd5307351ce633787388d7703fc4a5417582ea1aec610479d898604bc065478d89461032392c66f02221c923b3c1bb01d91d9618d80ca821319cc08447038cd60724381474d83aa0494017805f13fd1cee0908a388e73073408b84931b1d1cae32e8657095e16e431f4725892e051a38ac53f0abd1c0e19287028e1f0b64354c76f17c9051e0e284d30e961d2435486b50ffe051a381c4970b56159e2b384d2852307340888175034e0a42163c2c7063e054465b45718a7e1582102c57104091b8e2db8904824b199409246d9864a1f52366ca570af6295228bc5750cc2306428b8bc88d970fc403280ae8d8b078c357813d0eaa0b643388cf88507078c16c88d5050606f2357c1e304251aae2db84f880ef04bc03b80398d9600e447e468d83c601941094685827a0b645f286718b4213e2084c6cb19520422328c02900d9192e15a8ac88c4f0a8c5404623839a044c3468c3e8c432f445a4442f826201ec67a842f1145187e303815508e517fe49087028bdf0ddc1cf45d18ba228a22f5c1cd070a1d2c39b86a90b9a04c422e8ced028e0d8400b80568ba3080c0f98ad88b4f16542e345838ade15fe0018560881310245f244a7894e1a122b3c74b0e921dcc3b685ed0c9a3082299c5af118d14ae5d18b7b06fa2e42253c243094d146e08b81cd025e0a4225dc60302a6188c35d8174894f2bac1188abc88b7181417d41498b56052211bc2370462090c577441f840607cc4b944018cde31e21f0cb3f16620df4595420184022b121eec35714a10f1610581f90402298a1c8c9d712550e3e2538c54870b19cc26b435987fe11ba148c68d09a10a0609e82d884d7327c3134245924631d20f5c5af022e286412089b883bf077c2c08a15048226da0efc9b30482283201cc039114506a60f18210834b06942c08079880217fc03c8ace834b116c55f8a0d054629fa0d1c1eb0d890526310864d0bd904b609689bf0462274a096c241046a299a095c93d04ea1e7206bc04507a101e615182b7150901de0978671021233dc2c086ad0eee23f201ec33b0ba219440994019847e09144e34003800623bc2ba81a30032143c32b866100ee01e44a685f504ea2054030805b10160144288850f0aa615a44098a7b0212073401e88010d4a1d1c39180d707361594070880f02622b342f58ac9048227e206bc0510ad20d5c30f83c5174e06a42f58cec80f309d4405850f100e195c330826b04ea154c32b85690a5a01e4095881280ef143c32b8661105e01dc3f787fd0a5e154c32b8569125e01e61ef803c80ef143c2a986570cc217d4417882b0ffa13b43aa8569107214c41ee86710b061d9439b82e90db2169c49b403d839a14ca001cbc30006068c00c83850ac6195c0ea805f00b2143c278865d120a00f41ec84df181e31640a4863d015a08340f1800f052229d201ec03d00ca21aa01ec077007a195c27680650eaa075402884f10cc201e406b812d0a5a21540d2871909ba11b423384a9093e04dc20f41a5825e0d642e8845d0e721cec39286af0e1e06940a5414983aa303c62c8923015904b632b812b83aa138456280e1048227d206bc2db0422099c06b8aed04622b1206bc52d110501e603b8657017a13b4032875503aa017c02885110a1e1974332866103c6)) (q (ReplayFast.packedGroup 6 0x12c42c647f58fea2aaa3b8c617062d152e1118c1a88f31dc455343b98a9611e41dc43b5926e1e2c1da473f889221b2268c2a105660adc512447388e60a7c1588b0288e728ec14c8a308393072424584d10e7e11ca3ecc4ef13111ed640b82790f691d163a287d8929b09fc57a479b899232123c3c4f10ab91d2622c858b08a91c6e09e85e317ce0b6428ec1e305e907e6223851306a90786212871a81d300ec0fc851d00ae03a40f0471b8a1a1c6a399c02b1299134e40b879b10061e1c4094435958610d4564443989a610e4399874880370e2c00d41a7863a069a299c9170b6214ca4d2c5430771268e16e884c93432d645a9838116a10fd61fa81c08feb2474584829f1485140655285010fe9267e2808509176d26765968b45085a28d23b8cbe517990d7609a835d0ddb176416a466f97b2155e01581228a7314e42ab45cf8fda22e424b88b484d719bc13545798a2234b216fc503040e15e46418d56834f0b7c13f85cf0c0a069c3b88a2e834f1bb437a81a68edb1db437c499b818e24ba4cbc84902ba30940cd802f192d119e2eb84668d5716fc35549938ae6199a4c8c1d1014206724bdc679093e136a0b3c16712f5262627b85c882d305a430c8312930b0e6c69083a092d3143c4b4497d80660d524bdc16300210f6e00383da895319e4254461582d231b2308c6110c2a13e24bcc0bf07a925d605f8c1e92e719ec26d49698a8613e24b0c09703a203b24afc4f30ac12576022839500d9256611780aa92a70204008494d820200424a5c5b50b76081249ec5d90ccd24de0448d60925f013c49749338012353a48ec91d056e0a84513492f8a4e0dca495c5df08d924861848cd6923b281c1518a789233166c145459d818a07ba2ccc59d0b32199a237c5db0cce16742374917917216ac45b48fd84b2245a2c9cd6317b6030413845918b26164433348fb8c1e0c5a47cc313021a1864309841891bb24640e048db8baa174c27c46c58ab21b12254c4a909b5234e2eb85f4919f16f40a148b38cee18fa451c9af054626f244eca6914c9226e2da8142912f175c2364417882e120a20fc41f09352256291866690bb217443b438597ba09cc2ba8384911f19ec26e488d80222a8c021827283e707cc0ff8ad291130c7443047a78b2a10621e0c7a70781221e5a0883090732c6441c404989ea0122436c033069d219e2de84af0c8d2156329865b0be900de01b894490a719ec27047af8a221572339c7cf102e0c7c40143e187c21ebc597837b166919ae339866a8e07072c38148518cf625321c7c60d071d213e2f189d08d8304dc36048498656309a1e5c3cb09f9210628f84f885d320241748882906703841cd482780120034036480f81c2098a400c04509f91ffe1bd838716bd1d062888d2a883f1d0438341fb969207ec56843c5878a107c4b046dd8dba015a3fac509159d1fbe0048d508adb19840a143d18ada2fc41e847e78fce26244c0838713051f9e3f3838d07162d4a3f3cb5907122d8211cc50b04710e461c8882c8fbf122c45947af87c20e1c1c08b288ccb1994082841a87532efc1d488728d03143434043a987be21b2089c113075108e611c897c8f57088404c825e8f47042c22a4791843e057419383148dfb087c194825c821302f462d8109074d1a4e34986fd13a91e1635884b68823058c2084777896e11623b9c63709b91db6375823c8ecf0cb45f940958ce6237404a41a78a76069c17e4765894618fa2d4c5a909261e12250c4a10f1d1d5618e885e80a70b9c2e6813100a5133e088812f05c609fc0a88765099e193c4ac86ee829305244ea474d8952190a3a2c31b063a1fa239bc4a118a91cae01480a6816b0c9405a40f381e62212394c2170596084a38cc2b1149d1c0e0e287908db7171452c42c7838a044416346cd8a7e1572365c21100861ad2362c55b09f1189631280108d87351c1de46b5805201a234bc101089d1a560028d36858f09fc163468d86fa100a335c66b113d19fe5998b4906fa2cb2338c63712fd1896332810306b9180e0b28b0a8bdb075405f83ef01d917ae16a820d05b116165f282ee8afb122c43f4567961e0a6455f4555952e2bf41508b64858704bc161453d8242043228bc51f06ed135e5b1857b16c1120636d81fc88231044241445d88ba16042bd89a488bb268c2be89aa87a302fc1e844118902103c25c41258cba19842088124880b233c366829f080910be1738702881b29842c0857d17690dfe49c840303460dfc5c482a1160d10265b48b5507162612202cb110af62c4a1e1c9a116f60e2c5d143a783a2028407341478cea051a1c2c51f06dd0d8e0d7891c842b165c10a436191020f7c43c435f8dea0be217fc547076d0afe05f83f280fb01fc03e81c0809301241b942bd84fe32fa148c17701590a0e0d68c9c842b19c422a407b839a0b9c03d4175835e1d9a0a4c77d0c4904962dc85a2816b180c248815302e901ee2d586730acd01de00580c518e900e632b8077178600e40ea87451106000c416827500ee2f0c01c8571016a31344168575000615c44ab80bd0e9a21ec092857b0fba044c03d41258fba21ac089852d14b502d60ea80bd07e21b2c0578c590f9e20340308125022602d201cc039110101de442888300062f0c416803904ea220438a8555029201dc43541498d962022084c06507e5) (q (ReplayFast.packedGroup 6 0xb3e48e87f483bf0754429401d937a0cfc0ef8045003a330c4dc81430c52143c44d867707a602f4167827287a723bc3628c19108a264a19fc1df003a0cfc3da804503be0074661833f11de17444de839700ce00a401582cf04de09cc12a81b70362065c0d8885311de087c2a988130f9e19cc24b84d2859f198432b853f148e145c2fa850f059e0bb219fc9bd017a203439782730ea20cfa1b5c53f0a82199a171c12f05c633da1a1c4ed1a85077e00e81df072e0b8417989aa8683143440a433f9986011403088d5017a088413980110cc2105428b42e591de00e443641df808a0bd40ef42cf86d609ae2f1868483bf330c427851706ee09cc2918cae80eb16c403a401d803a09e20e4c5950b9105be52c8a11054228b20a3c2ad054a2db208fc265191a17a2047cc19067e13e203ac49304d501ce16786e6803b01142938c09137a0e5c1ca8379019201840328bcd017a20340ef81c9045e0f4c331817501da07540a380110b960884330857501162a9c172811f003a156c209401d88f212d41a1801d1742160457889fb00ea2e2a00ec479096a01cc00e85811762173a00ec9f102de007404786a30e1a2dec219834086870d0c4d98a3d00ea287a1a1c581136e288403a8a4085cb1ac46b64147872e019405e81c907a603b40ea8175008a149c6048061179a077c4de880d0aa60e540078811189e318410c8255068611e45f28bd710620b942278749090a043c07f83b5094620d42fd85d90bea0b6c334814702931d1418d8868828f1f8c0a48147113d05260a488631b2221923f1c7e50fd236443f1483580ca0bd453a483192d217742cb859105aa17cc17a42e580ca0d0c5e689bd03922044627825500c20e5c05e83d302ea198c02285271812077c172883105ea26ac54c82ad16d920c62fd8bfd0a790b960328bcd068626f40e4881100c202f4630839707a605d433180450a4e30240ef8121101a019408682c9050a13e42ad867306ca0b9451a4343937a0e5c4188bd7008a003c39985270686042c0d24831821601140078733137a01941cb8bcd101a2a9c2f184150a1e0692408c065137a2034330865704ce15d423c8aa7021610544d7850f12050ffe5d38a49056e2ae21e9c065179a0114635813512c1072602283970a4e30240308065179a02f40e481df991e07440e080ed012e04e20e4c1df0242077c0e48065179a01844de8397072a011440883ff0072313c1e9808918462fac3998c910c1e198c18986390c7a113a1e9c065179a072440883ff0072077c030804507a520462b189bc87a7149c604839707a61d6c5f341df839226f40328bcd008a149c6048397072a077c2b1880d07fe00e462788111062199c2ee85e309f20f4c28780890e9120c6314862d08b12046318863308b10ffe2ec8d0a83bf07244de8065179a01841cb804507fe077c401c5d90fab19dc2fe41df808a0e5c4de806100ca072440680bd179a149c6048039189e1f5400881390bd2058464881c105aa037c2ee84f90002077c0ff87fc83bf0d940ef47d5979a149c1138089197a0f4c4c4847887ff2f343ea85fb0072313c1ff8be717ca16840858011044e0a3a3eac80d0a1e157a1ffcc4f0a4e302455383d3197a02245f58c91002204e43318830839326f4032880d017a2f34022852718120e5c1ca8bfd12c60b340e4800f07fe313c2f481610382074440183d3102204341a187d50e9220c619b88f8886b2ec41018435142112d623a84b490232f3416682f50242233c2b1480380ca07244de8803101b14fc2a28c4e90072f3416684150a1e158c3eac14305e907260328bcd059a01840228527181226f41cb801104560ffc627808903920f4a1ffc6570072000c38a89d10be907260328bcd17ca01140308011059a149c4b182db017a30241cb8051189e089c4a981d503a21f544188be507fe0d9c13a867510161f3c4018c4907be054440686b103922042418c275102520be54c824113cd20a65b4820315311f565f283ff06ce0b6c3ea8837105e20a433a8c4907be054441886b1039220d24b0c0450a4e302400780bd00ca0e5c06f8141020a25824f9cbd708f1258623c83b517ad047e0088961023d27b666182ff13d909e63d482791011170e27785c2845708ac2b78c4e85030a040858be493df15d428b49ed97b609ba4f4c67b18ad102e20589dd826e1d2a4e9c9d30052275e199826293a70ccc053826293a316d42dd84f8902b009c63983448f67205413c87b2939f330c5ed49c784f22032434c32510d1254e082895301d9135e5b984d6937f08bc05449bd872e10324dcc5230bae0dda4a9c0450052254a209c1750cc6104a208c411096d1cbe13980030e29152e27b854a8d3b14d405445db817e02e41db441386d60d9c27c85db082a11ac05d8011082635b4045441586d604dc235841509f107ce10181f289c714d405643438b2a25a2042c5e9010a09ca10dc5351119024e2a282570abd01d6010807501261a74351872f0e1a086c2718342935f2f343c58be7154d26b631b8d3e93572cec2c08b4884132ae42c08ac483ff08240ff8ac493131dbc5f3494b8cb6050a436c0bd04e51d2e2eb846a8e2f1c5c0a1458d8a8a095c0de41c98c0e07221f2c3e50b1a1a9238bc94b0b76302a2c6c74b0e2e163240bc6ab11a516361f28cf08503178c14044b18716) (ReplayFast.packedGroup 6 0x19ba1aec02706b911be013846e877f009c1df407d804e01f2238c0270b3111860138590885b009c49e441f804e166a1d9c02719d10ebe0138bec820b009c08243ab804e3292186c0270ef50ac60138460849f009c614424b804e30c211dc0270c9107d60138c0a83c3009c5ef41c1804e2f620dcc0270ccd064e01381c081eb009c2cc891481a312bc22c845308420c341c7409191b617e201bc02702ee2f7a013c1b9122600dc47380ff01a2009c4a18193077a1c2a01bc03712920adc47b403791ee2514048823b006e24a41c588d8806f00dc4944091812208ec4944091928a0cf401b83790e4203d201bc037128a07d40f0824b004e250c259893f085a02441a041e183c20342125c0d1004e250c34488e681a3092c013894301a2112c48f824f11ed03460dc8027128623dc15880d111ce244c35d88e085630ac448f424f8562239a125c949123e0acc47b402180420d120dcc1b9053223da0dcc495037108ee013824f1285078601389430c7613142638195096d06e648f81b911cd06fe0028cba8373009c4a1868911ee0a844a441b38056047207ac5891261024636f88e081071f0c24987ca804f131c265865f004e196424281bf0c8a35b432181b30372020c0488c2b132e07840cd824b0fe5020e2428491004e06fc32f86590c86169432284c7099635b426281b303721c041d5823b03361fac04183df0fbe03d21d5c4c9098e132c45d88af07be0eba013c491098e0eac2488027098e0cb407c43af8b4a16f43ef88be875715f43ee434785ce220a11dc7fb126a11c449f41e1836606e465381c70331009e2628881004e131c2be4027804e06fe24884c701f32214244887e804f18743ee81bf090a132426384cb10c6108c1d580f91a7a16f447b8929127e009c28683470e121d0c24d8471126a35bc6c083b3128e08ec48340f9890a06fc3ee886307560464211861d0cbe196426384cb0c7e190c6b68847031e0cac282828f01f223d447688f1075e23ca07cc1e10542250449680f91275078646f8911121e24340f08471083d0eae08c865f0cb22f4c31f8643129223dc423832b051e0eaa431c491098e21ec427c48710fd1fce47b8929122624fc07c89348923131444041bf890a06cc0dc81bf033212443ee47f1841a21b23efc1cd05ce0252248c11111cd122e24588c5117a12443f9448b89161fdc24487f0837f239c3ef81be8917122c24b88c08fbf35f44898495853e23da0dfc495098e132c0df4495927e131c238887e8123131c048884f092a1f7a427c7f1090e1fb2423c4f709e215823f5c4c5098e132c45788b109161faa10ec5110ac1024626287f3098a087445a40838122020a3bcc0070ef11db60148ca08ec3110c0e34469880e11a2274c04d09d11c1e3b68be88b532a7c1518a768a73073c2d445078146026c09d430d8a222fba11dc23b0a0e1c1c3b085390c3a170a148c9a9170e0e245d2416b861a05aa03fc07f0521211633086570bed20de196819e906b00cc0808443024520c628f88948e270c745f44235846a08c4389423594d608d44e2481593620adc4ec421b91462732076c061043603b2409c2670723097c1c847658482090c4f5421589e2085207cc42501f118361948c80827b0c6409e44178c1a1d920b1c163082d1d5e2e9889a8e5f0204397472586761d5a267c31b099d085627a82148977124425d43d187a225e2095c22f025513061928724807b130401e46b786761ada408c5dd17f51fd63c58b788fcb02fc36a47e391f60cba3e7cb7115360a8458047b5884600041aa899c8f5b074c25581988f1317641764785939e235217fc57505fd1e0e2de894a8ea3111c62244998baa14a2247c48f093212544684745938e1eb2379c5b70b7e1cb2284c50906891a36167868d00f104ce37981328e5f094c49047178cba190a386c5d905ad1b9e32d86428d63074405088fe8d47280450e82a114451a160d88c608cd302fc1eb40f9804e14343c480f886f714ac1bd8387172d17b615982b114b117265078b8914b210b45d744d18bee196c320447389a211ca2c5c2cd03dd134e097833b0f06335225ac66104dd104e10f825a880b06d40d7819a87cb2eb45c1842b17650f4e0638bba867f0acc540429b96862afc1528b6484eb2f746618d6a803b0074404413d827a0acc239413d827a286414e8a02827b0a6c15a8a86803b00742c485d1133624bc5ee852715522f343c581fb027a01bc23582750e2e0f4c072871b05ea1b542d0833f18690f4e38d80730edd09d61f2801d0ba22f745e6892f00de0114328806d005628ac554899b04ea03b436a8a4b03a20d9465683b484eb09d45ee81fb125e17b43c5858900a20d5c072840507a6087c4eb43d3908e0f4c41e4405827a33a409e846b0ede10121f2c5d1003a266c2938bdd179a04f40fd846b096a24bc3c5854500de011432885ed00da00ac5158aa90b120f942c58bd701ca134c20985178c6618b43334413827a11ac21a8ce90ede104a269c04500da00ac2fd8bfd10d614c403c44358f0a12e21f2c5d1003a266c2938bdd179a04f40fd846b096a01bc022865100da00b4015805108b224bc2f68357086a0f9225ac5950867143c047441380f214bc29888a687cb224443783d3839a0f9219fc1ff000107ee29185e31a6907de29185d71a6907ce0f981f703f5))))) (q (q (q (ReplayFast.packedGroup 6 0x7c400c822f017a203439880d105de0cdc4e88635120a055a214c6a510e5055e00c80bd0e6208bc19b832f0c1e0bbc2f38c4f03720c0c2eb8bdd02ae09044fc82a113b5055e5628aaf12d62a9428c84b081a3012c00c822f01d6203410981e503c6085c1f685610ac6000c3178635037210a41cf404b845e012c288823f0ef5012e1178583045e012c1e0880d017a084c0f281e7003214d462782830e5e163418380d10ac601ac07184cb0c6a11cc42387ef032606e422c886f0b92118c20e40d1803208bc02583c1101a084c0f380bd050614d410b82db03c602bc46588730fb6212c33a812f0c4621bc19b863d08b200bc466404b8426006411781570866012c3c583a311fa0342025c4330032365c0254433845e1e520abc21303ca078c10b8019045e000c287815711fa012c3c583a301a3158c31a89c318a5012e1178265009603441d14157873e313c3978cd90c6a06e40ab842993720bba026c04d08c90df64d087ff16c20df45ae43b38a521822128c22f05ce20e2076c0ed13c908262b985f68337248c35940ed81a6033c4c140ab8a4a162a054c7e50abd023613b82dd0f4901fe553839e80e719dc320401b801a223200cc45701da0064117801b12460a1c05482088037006411782090b02006a012c1b70362066a00dc01904120f6407683bb0aa60234039822f0b06158c29a861d0152032405e880d189e01fc2148561043228144b38a93153a1c2c27d850f04a200941058a9f0dc210dc284874f00361c24382803b0ec61a0c54a84e7125e26641f788728153158c1fe83f7015202ac0e984ad0f16031c017840507661632214c019045e160c29a82090ac6313c07184290b1908260398208846714d446640ed80e62a642bf823301da08bc143821311dd0a1e05e880d0e0108ce039822f050e08cc11f84328aff01cc337423f901a0872119c233047d01fe071807e846701cc33780731532006414380bd045e160c138858d0ac614d411980e3085310a4239c0bd013a057442483b31922141409d864888530c843ee4287803208bc143842900621d0c054878b015614d41fc865700062f8c1aa44298852115e03984338cde2a62214c22f003202ac14380ed0ac6160c42388ef0a6a079c054802f0852099421980d1908e158c49980ab073e31341e383f9071e0d9c21080d10b92221a214c78b04e20fe40db81b1095a066a025c081009632d2143c019045e08cc01880a90a6a000c01c824798321b8c1aa42458852115a119c3a301db08fc1238233003200a4039822f01da03842c0872081db0064014822f01da248c23980bd00b609140088161050d11ce00c80ed124611ca143c24504e619740018313050e3062076c23f048e0064039822f0d3e01942bf80ed158d15fe34f823f048e08cc039822f14e2313c406857e8d3f0064014822f115a08fc1238233003200a4039822f14e230cc0f3820d0d3a17de3308657000600e429f871513a217da2c0c0e10052158c05588ad189a14763c583f888e700a44df42b18a6a210a141c50f08661f2c2af423f80e62a6203fc02f099601fc282412b8a3a0bba039c243047e01cc5b5404b81020ac40c1804b075d047e09f819281df2ffc1cf40738d3e1514117812b017a1c0400c869f0b1a04ac05e8545045e03bc070856301c61584276850f00e6079410b84cb045e211c23940ef8b02006434f858d025602f411f822f0eda1a2408f828301de085c50981d1108e1fbc6aa411f8102163406f86031792047c0818a128edb0eec3b687e713151db602186508b0304ac05e869f0a8a08bc2c087018afe09ca2c0c69f025602f42a2822f003216342c0806503ca085c38080e30ac2132c423850f08e711cc185819302063552380c1e700ca02f4423851707451b7e14384f88b031a7c00c858d025602f42a2823f045e16042b180e30ac213b428780738dbe06d4537807314251b7e040822f0766064c056830b005e11ca2c0c54501da1c042b0851116b216045a945998b322d92076c0810b1a099c05e802901be03b40b0811f0272040c5378a131a8904ae34f823f045e1db400c83bb0fbe330c1fb86df04261f9c09547e591b607d23efc22f00321a7c2c688ef03c6158c05589331092211c146445788ae221a3e5c63108c11db611780190d3e02042c6876d0ac6222c4778847015624cc42482171aaa084a3e1c3d707f11db611780190d3e02043b683a3045e006436f869e8f2b20342b0477b8eda15c429a476d806202a23a1c03111591c864568a708e172a741c589668d3f08fc34f4701867a0e8a36fc02911591aee1578a9e8d3f08c456f4689845e158a337c247158d006600c882e81af00fc06b41c98a2611040e44667822e04443ca465f8376043232cc16708fd1926081813e8c770aac55c45f9821a0c54145459b8482034c00f869f0b3516a608181928b37007c6ae4599856e28da2c8c41f0519163e0b782b7053e2c522c4c29f05562be2232c465193515f62c783108a4711cc2d48a04844f0b744a64165844e059463d82708a2f1444047450d86061dba282c04b008e064a274c9cb1079132e07183ae8993064c64781e0898f198429187e506e5009e01384e8898b009c3b644b3804e20c224dc0271231047e013811e86d7009c1b54495804e145a039c02700e50fd601383f48927009c4c94491804e) (ReplayFast.packedGroup 6 0xfe2001c00312ad029605e827305da291a049c267085a092a046c2670371021e00e839a810b093c0f7401b8a82184c27c4005800a006a041c79b0bbe13e2040c16f0b1e189c5644075839a01d2038c083090e12243e3406b98ca0c5c30b84f8809712cc5ff4039860e05f419a40238bc2177427c40038006012c5e240198ae615bc3558904802f19dc2f8849313a1000e00b80030032008c1178029148e1a72011c22f002e000c014820d12e100660258bc5045e00e400180170561000e0258bc50426005c025822f0046256400183c100e21d0c11783c10032065468383fd00d5000e00c80170426078c0f2802312b206541178081010a341c00187430a39000e00b821303c6008c0f28081010a00c411788cd0a6a000c1234085803225640ca817d045e341c1cf83a312660fe40638367023d020600b8019045e0622035c9bb04860a4200bc04b178a005c025804d81c2103200bc2130096005c038837903ca085c00c822f009a008c5e28267017a00c4040872f0022015c03581d1031e06541a7810508a501c61bc878b125e08da035c03119fd013600b83790426079410b80bd0096006411780c301ee03c45ee804d0a6a1cbc01180570bae050c19b81d117ed013638f807107161d94124896e802f084c0f280bd0096006411780170cba000c01c82671026306402680310eae0cc419b857d03a201aa026c2130096005c409822f0072000c60c857504ce19740f280bd00320134071875706620cdc2be809d00d7025c312404d894e02bc1d183a8802f012c5e2804d0032313c3978217042607940f181f105de015c29a80310022006462780bd045e01ac07184cb015a249c08281950326114c0818c770726005a035c22f00d5015e2f885f30371005e00c822f006202b40ca85e70192114c1aa84fb0346100c03c803b1aae1d7434c8057002e05ba035c0310465013600c8c4f0426078c10b804b045e0134177872f0cf606e44bf85f1032a1454197822911b5013610981e503c6085c0258019189e1cbc29a82db03b602f411782ef00d610341ec80e3010a175c026408590e60734214884b026621c203bc5d7037101ae05e83a3073e038c1f689b9154e01360dc8bf70cee0cda025c085009a01dc10881e503c6079c035804b06f2021c35a808c810f08bc1048156810b01dc108822f0412079c05e880d050617ec026c0770422078c0ed804b009a08bc0498838809b08bc11f822f003201dc1048c4f010e084405e806b03ca078c02583790d1218bc31a863d03722f1c04280e50326013433f40858372313c1bc83e104ea131c22f8127126d01de035804b06f21d04035820d009600641178085034a0bac344862f0c6a18f431c80a5007e011403b826d06560c0c0df868c814b330c1bc8019045e01a435a800900560294400868d0ebe0a24122830308c90296015800919860de41398591037206c416784dd03ee0fec1bd408580d60834117803904de00640428303061209cc062886d00960de4034802b0d1218d431c81b905de07ec346406b842607940f3804b06f200641178023014a14441dd80a9047e07ac2b8867b04e206c403584dc814b006407b80a50d11030e1bc878b125e030a052c62f0c6a029207bc37904ce15d427e80c3927208c44bb40a586f206e42eb8bdd01e1024e11680c28097012c04985111a56066c0258093072a08bc28880a50ef6006407b868903ea18e42b640f7845e079c0f180f701520236046812c83eb09bc34484990a8a1f92042c08504dd066e11780390032024c28880a50ef61a2431786350372012c128819b041a0bbc13785e10bba05362a284f8814b024c117823e812708bc04983c1029a012c11780bd101a0694108820903ce02920d2c22f041a0a1a0a6c093045e0f0411780390126012c43681e703c603dc0d2822f007202f4406828300322f1c43a814d0b5e16ac43788770c6a18f4227800108e2023a0d2c22f007221b40f380bd101a0a0c0258059189e006407080df0b1a0ebc18181a483d71e2c5e083fb0469066e546824113bd055e2a28265014b0a0c2fd40938096024c05280190d1218e42fd414b801e04fa052c0190d1218e400c8065041a1a2431e80630296029422c8905089e0404662414b845e160c13740a5845e0064344863d120a055c042832b0241024e049804b00ca0144052821103c6052a0a6c9e104822a420a5c1db045e006441c8b47025a021c061812f19fa1bc435682e30336221c0a6814b021e1c0c0e587ad0f61066e08b814c818709dc3d240a5845e00e4025820d04de0064042830304e603040dd8063198a024c02e806510720bbc16c85dd182202940f5888700d61162052c019045e1ccc052844f023218f419b40a5803208bc090832b0ac5024e025806500c608bc0fa809304121a72049c22f00c6019400c80c3041a066c052809308ae09ba049c0190b1a0cac049850f02ad07d6117804b00c6019401c869c809708bc02581f5047e0f020fac04b0a22084c0f281e7003208bc11f80230ac618d431e8639015224140fa44658462090440a41f58f1607d413889b9036213741fc83a08153151413380a888c7054c35b404b80962e6222bc00318321d5c38a44338cf626e42fa4157803208bc22c8887022e1724286816e81a30c1c1974087860e021c2f4404b8096085c10981e303ce)) (q (ReplayFast.packedGroup 6 0x18607280dd06ba018402d85fb148e0044662822b83da08ac35541b3913a29ca0c0c30503020cca096c12d07ad05660ac8827145600741768565072201b404480dd07e615d40d943b18a121aaa0d9c3f303660f5c02b812c82b30224030805b00da037407282ed072217644678159066200642e54159801e04140ac845087230bd4211838185d20d8600e867f070105be174800081130074044816f0bce0d820b7c08902de0ba43a28117146902261c8806f02de17ec523808908460de400e88ef04be088c35581f3090e0e02044c39100da05bc2fd85b7003a23bc1d886ab08ee02241c543b18bf616f41a1439182de01bc211837905d20e065a48a8d06162cb20b7c16f05ea179c00e83618e8a045c101ca3f136a291452a8a110b0e080c692416f85ea00740b788ef05da006402b81f30d560e542a6825e83e707b424c416f85ea0f04482845908aa07cc33d849d11a605bc21041f380da0f043bc801d05da15940f984728547282c55b82a314f90c2e001820306810b9e0e0812285630ac42fd42e388ae2352147c20507e5098607280dd0bb20c8c1288a4d051e0c2c13041f388aa11643a484751b05056609c81410326056425b4107820e16a20f7c4610a6214b441241b387a60ed41dc847a825b1d2422a84f707621082049c70309750226273867b011213cc2638c2c8113143c2ae84ff0a42090a036c09300da04b40448390825b024c295812d0a8e07bc67283b6825b024c036833104be153c0f9406d8a5600b40f7806d0126150c2bc85110e820d542b0812d0702016c60f82e3001e02240d9825b0c6a18e40ab82f505d228ca171c9a51ac60044251840f098904b6096809283e71de429283b6839b0b9c55c412d8ef214946b1406d83e60734295802d025a198c03641f38a5607bc67281f30cc614ac016809305c615e42888d6d06aa1e3460c859283e714ac01681cd01261de4033804303e611945a7406d80da07bc1b08979148e0ba2036c1d505d20c34428806c825b14ac0e681ef005a019c02181f3007e01041748a470e1a0f5440583e3025911962bc89a512f61192295c525010e14ac17180928a8f151c2a78c4e8a5728ac6b180928a4b0074672447b88f61142253c7b9094d125e14282d8839b0bd400e81cd00de077c67283a8839b007417682f5012614941cd802d0a26073424b89850a2616dc198825f08521e1224bc3c1092e23ba292c01d05ea0bb42ec8093010e00b4482814308e225e42bc82e385c60cc20e6c513039a15e2286c5c31a7d134e14e82b314fd035e3ec8d3e8127143406b84d30a4a19dc198825f04c614bc049886d0446241400b8a468a4b035c198850d04be14ac131450d8a1a144401684d30662149433b8559039a055a297c62b10a914ae62d821f06651496286851101ae20342ae45198eae3064121450d803a0e6c27ec1f710d5134e17a82e913550b9e3408b7a83f303fc3d140d789a600b406b81f905cd125e27e849685cf1ecc17a82e71355035e269802d00ce035c0168067008600742e88a7b17462b5c55c89f117221b4c2c3441b8836172219ac1530669134e043806e83f319ec26d81f910aa241426985fa8a1315342a4805689fb0c1c05b44e7920a19ec2fd885509a710b417644cb87d21efa25dc1110975131e2ec836a872b17cc1ca41f598a207d2262c66319b60f52260c66108e112c63ab86c4895b156c1214429844610a2253c7bd07c622c224bc3c10ef2019c4468661139112262128bae890f1b5c404447792d211ce1e983f888e31de41e0888c848719dc12141ff83fe1882237cc1904e511963cf83e91045118640c852f114d117e276895e88af010c05e8c46885307b427c440189ee1e1a1e0c009185d08ce2118232875f1c9c5ea8d32872b17c41b586aa849306bc0cb41bd837a092201cc253007106661298198871713bc2a5421589ee085213dc00304f50e062a185da82cb03040b2437f87c630121bdc3990e810db6031805d00210cd60e284d28663000c416418b831605fc262432b80523524033427782c209da05ac1c501690c8e4e4822c86430acc14e8a828623221424b87dc85ab04e416a42018402269a184c8b50fda130445c430784be0c0c13142e397b6097a167ca8b06822caa0d2c1a50cd631e444042b18a26361a13bc27706290a4644185ab11090a1e0008d86850705846354277844a1b7c189413b827611aa128c0e501ba064a041c0830371092636c883a848f236c467424591b6050a121c8db02ae18a40dc4241812e0274008420b8416080c4b5423f8cba191211bc7e3066d08d60ce819f0056323a103ca9b130e081c5b7408b836a022c09c4233986e1722118c31502c21644188422d827200440c9810705b1058e0088d6302c508a60078d6284131e242fa41fb88b211540c08477096d047e186811e83ef14ac1bd8b7707022e120fac46f125613e20f7c02d12b907ae4e88640839b16f41aa41bd86420c8c3f441a591861004463419b81761cc20ccc303051613dc0de418986da1054360417d88060b3c0d1837f0e6905be230847108a9055e46d85f48297025c5fb41338c3225b2096c2dd0f31002e005814a816b044405a412790ee16ac43a41038fca0bba07bc1d10331030e4dc8142815f038c06d8192810b008c0dc404784de09c40238084800b002c00240a997c6) (q (ReplayFast.packedGroup 6 0xb341998133009a1dda077c0ef078600d4077825b07120ccc17582130032079c1388395036e215418b8401179503be2758035806a0f3417a4035878200d417682f503e61ac400c878b03da0d8413883b7081603ba0f9c2f505da0b2412d838903e50f0612d838905ea0f041e6c01904dd066e08c811b03350f061e083c38232046c1b043c19aea07ce199801904e207cc0db83b8877f115442a8c5e8773215418b43b7900e0fec5e0876a86c30064551827082470d84091813901fe0b621d9cc1b04da06ec24b8aa2876315642ad851905e90e2612d86350c7215642ad838902ae0bba1c4c25b0d5e18e4317863505ea241421641fd91fe14720b8c39519b90086160838902e22a7452f8a9312ce07f4348802082e31b3c186817087570fac03f41f3872a0bb429381f2825b1004150812c87331f7418d885e87230d045bd42a187ce22920b8c1d906821b1c5ac8ad509022602096c12d02e20a821c6c6570e2d0e264e0834113c50e1e32a86e687030f7c3c9422988321074114847c849f093c3624369814a0bba150c2a10aa9064e5e0812c82f7061c0bd819286c3001c694435387f2356c1b48367079a0fd20dcc08303710cfe5be8b9f08562eaa195cba1174e10c45bd42e385c62d9a191cccb1796167c673431d8ab60c72190c84f11010c7e09c82d8863b190c32e83b2861b267c285850317190c1654f868116b50bc60a085cf040f081c173ca9b06822d5a165c2cb07c90b96444889285970b9421882ca85cb12245c442e396da10c45aa429985321f3a170c36b135900864cf802085af143c2ac8d1700cd0b5622a875f010d0a86269856685330c845658299162d0a7615082d5053a0cfa16acb1505322b22150cb6d15fe0a8454c42d18f2e0f8c3fc42cb884e2e02096c12d023d0ace4828591010d04b60968abf056a2832158c81b100a207434987d0850f184424140ed8c121902069c0ed01a603544a7426181fe0efa045c1bb0115009e08c8177004e0042125c5b90b8213e203ec07d014d092608c85ca84872cb43408a8c83170d0458d4147828e062a115c3c30456269c1c3898e84570e341c48b84837306e425985e4840b1414120420393e60e820d9c2b31639051e0a38a9905522b220c5ca8d163e0acc5a64181840a0f3a0bcc755110905be43b83250fb505ae35181b3053e0adc56d41418fc2224c18f8860827b219418e889e825b0acc38c411f8b322a5a070c7a907c621e206fc0df0f9a0f8c46440df87be0fa43e040d981b2224206ecb7f05422c1206cc3df09950296258851f048502662ac84ac810f04f4291406d910a0c943ee406b98321252033c6310c520212026cd3f0cfa0daa020c1b50491002e033800b008201bc1dd804c80cf0104037800b0ca2011407084fc80b7059c241404180da010400580d901be016c04380290662026405285d9045901860b0806a808301b40208a47001600a4238404185da002c3bc8029014e01b4033804100c200fc1e080870bb20b6406e8711016d0376036800b005224142384087801600a4021806701be03641988c6b00da0384043835d08ae095c2438ab2810f0bb402180ab001600a4033833118d601b406f80d9020a070404c80a110a203841658141076a27cc1cd8087194e1032043c12d119e114c42a841080db002c03680d901be016c043839901ba0b9463582f501ea0b84559825705c503d608382d081bb01b4005805b010e0e6419882f501ba0b8407a845681bb002c06f80d918d6041c04c802910220b543308c4f02de10a2036c00b0052019c01f8043010e0e64477826d04ae0bd403682e11565021e06e800b01c2021a06ec0dd05e20ba408f8779001600a405384710cae15d40c589c2823f002c0148067008600fc477826d01eb095c55940dd8016007441982f500db002c01480670086010426082d680c30cac005c06100da002c1bd839919de01bc5158827037e0cc4072880f02f20eaa005c06d01ea039406e806100560b9c08f800b00c200ac2d9815901e9002e08f80f500c2007402d816b0bf61114233815900c201b407a80e501ba00ac0e084c9002208ac005416b81ea016c036811f01ca0374030802b05da13241658159803221b208fc06d01ea039406e806100560bd41748391024603f407d88dc81eb0184015871d08e2108c00c82f5070101860368061073203d41a984f10a2605642fd811e82b301b4677833100820e644138a2b00de00b42d9837b05ea098417640f580da018407a82b1023f0ba414340f580da01841bd839900de33bc198880f01ca00fc0208827145600b42d982f505da0c342ec8261119e0c8c2db85a10302114a044c2f505da19ec2ec85f480c3022400e85e70406045c030887a8113018407a82f101120ba41b080010b4e267207ac061003a159417a82e906c228d45468589186e2672044c2f505d20d845a68b2d086e28d2030c15900c20e44044867b12fe127403683f1104e28ac0728d0901ba007407a85bf0b6e10f423382e308de047c0b5824a81eb19ec22a890511a603d20acc089072201b403085d90cf603742fe85f5025b16dc2df846f183207b41d8827080c305640308423090e0d82030c39100c20224036815901ba16dc2df800308de3064138842903fe1ff2030c06d003a022406e839102b203941ae806114561594422812d07e5) (ReplayFast.packedGroup 6 0x95403a408580ba018c32e865704b609a4110836d010a345c3a6408587d6156c60c865d02c615cc6268657010a137432181ad035e165c3d3853c810b19842ad863709b21994312818c80eb01d4177408380c60ac4360822106d901be2ac855b0c5e0212033c06f003a008404186790016083403382ee80df01bc16ac0210fe2002a037c18905420ff4010822f00de07c40e64189803a0084005806507360fe40c3c20d1985060e33c804d09b50196032800a810715642ad862f0c6a021203bc20d0015007601085590ab60074106807701060b8433c804d0206060c13940838cf2007402285590ab6018c1cb84db0106062416a4083872e15642ad8cc3010501de010801d041a061c170886d00ed0b86661880080ef0a8403b8021003a07c411781cc85ab147c16a422b841a09ba0c3c021003a019403b820d03e2061a0c4c661108208840c489ee830f08bc66184a70399020e3168633010612cc3d04077804200741068045072e0ff41e5886c809b18b43198083096634d2010c22b00ee013412c825500420de4179404d809a01dc0108379030e038c1a28343063a0fbc170836f01e10b8633d85d709ba0b842fa434580ee061c071804d0ab6156418e86770ee6055a18ec18704ae00841bc82f18f160fca0c3c2f104b6061c02642f180ee22ac01086b105e20d12179c0bd0f1627fa178cc63043e31ea03bc02105e201dc1bc825500920e0a178c07704aa00841bc82f283370de418e40678ab2156c0118067033501263c5804880ef01dc115c22b004101de1788077076205c404440c5870a0314063837080ef0bc41a9802106f20c7420083f70f16330c2ba80c704ae087c0f1872d0d36186c3bf82ef0cf601da1a9c02106f20bc418e83f70f16087c1a2c14908110c762ad85590cf20fdc6618575018e079c39686090f96190c041849f0efd0bce3c583f68093012449784ed16e90bc6010837907fa08aa171c28105dd0b5613782070fea198420a41838362137a013c183004d0b3634b8458810b021417742c9873a06243fa42b198361b04103caa304d907ee3e287cd091a1f220cdc4950639012e33d89050bea215413985d70095034e5ff8272804307ec0b880d304b200840f980210336084c044419b804202240cd81e301a609543c583f70042081c4f482ee840f034c12a878b07ee07ec01082ef0666241434288528337034c12a802103ca078c3c582ef08660e7a069c2070336084c069820783f605c20f9c1d511fd034e069819b81120082069c1fb02e200840f182ef01a619ec48284dd0362318424d829c81a700840f182ef03f619ec2fa89050bae066c069878b189e05ee13883f70362214a069c1e303ca095c10f8265093621740bd849d0efe27fc1fb80d30f6d05ee043812102f603ec09f419b87560e8a0acc12b02b22a9415b8b8882b30d041a28ab50bfe29b2095ca11068228fa081ccc310da0fda055cbdb0ee900d63c5893707a5008601a825503e6040c1588021043e21744148806804300d4095810303e60ac410f825504ae08bc2a28d3f01d60fb40cd842306c602ac1e281590ce6008417940ab873e108c6218479154e02ac0a48407086a122c10342b18ab61514124c24705e907ce01a821f02561ac4081825701d60f6412a8219049207cc158885d1051092601a821f02561ac42a28255045e0b2469f8248859300d41cf81030a8a156c1664103806a04ac1648102833722ac0cd8820859302f412a821f0426078c17786f305aa332c14e4103806a095409581030a8a34fc11786b1043e092625c82f102920b8a096c1e704ce1f92081c0350426099c2ad82130a8a078c0f38102825704ac01a8255043e07cc2a2812c83e7013401a81878a8a156c28c412d87fa34fc096412b874600d409583c7073d04ae13c803504260e7c29381870256151412a821f03c60bbc355840105160a7208dc11b0491061e01a82130256151412a84eb05d6087c1cf84011a7e0fe43dd885506ce061c23e8419059621ea0c3c39f010e0d4c0c384b8825704ac1d141b982f61da2095c3f9198600d42ad85450255064e051801082df019c0dc4035859200d40b781f3014209640b883b3076e0ff40c943b7847606440808119059621ba0f9c03502de07cc05083b38a3a0e8a0c9c78b032505be0b782c984260f1440c82c9074505be01a825903f605c420083b302de0edc1df417188020d0c0b880d6877f328c04388a103f235521dbc3bd02421b0c080878b101a313c6a08d3f0cba104422743b387460e7c621851d07da038c06d8c6b154e04144ee858487130ef436180fb01fa02ba0fdc38903e707cc0fd43898ab2156c1cf81f304260b3605282f485931e2c46a83f883f7084c1e2881883e715642ad812b8a3204aa0f6c2c9010d065e430831b0fc101263c5892f18360124136418d8d8a18242d14185895e20da077c1b70362065a03ac4b5076500d603a8389006a03bc02680d7120a09c40d886b10f1607b203ac03504b603bc0c2838906321e2c47f855307f20e8c43988a100ea22a2077c389009a096c01a833301ae241463181d703fa0e8c435404d8256084c17a4035871200d4077804d09d6096c1a1839508b206343c588ff03db07f41d18bc107fd0136077803504b60e2402682eb06660d0c1ca81fb077d013607780350426096c1c482ef0592)))) (q (q (ReplayFast.packedGroup 6 0x1b342ae84010a821514044867b098e0bb40388ca7006210ec4298231035a022a044c0090a2202142ae85450a8210041a185790046007412d8ca7006210ec0448ce702fe022c00485110aba1514200801d00de07b460d408b85d60a2c396865f06c1022634a80d3096d021600485110046156412240758012008c0388ca704ae00c428e84ab1a8e0d82038c0090046144448280990aba151412d406f8aba0d0c200838b0b3a023a013c02707f901ae285859a80cf13943338a1b12b603a4522402385ea019c00e80090a220bbc0f1821307161d04055855d004604d416c810b050a01ac229406785ea00242888355005a13aa022c3930ac900760048045003a019c17a82ed0bb2233c08c80330a2215742a2836080cf019c00e800b001201142218033120a026404482ed023a1d6c0eb85d901f60b6401985790a220d442ae86c3040615140fe4067803a0bd2022c1c7001100fe0f285ca805301c40fd402787261f0a00ec01d04aa0024019851106aa009c2ae840107162654175803f179600a201fc11906c100a608e833301fa1dc2013c5590c6a0cb4123806f023a1d6c0928c18803b0024288801d0aba00cc1aa85450716008612d86c3023208ea00ec009006614441aa8559048e312c1c6876105de008400e80ff198900761c382d9003a06d40d781bb004e06740f0402185de2bec0f48387031900761c683870a520632006c4011a5a060425340098012002c0104009803a05c4006802100ce0834004825511aa09b401f8cd3037609bc330804500520c9c48281f705de17ac3b7846d046611544374029801a01140fb8021041a002412a826f0cba09b40db801d06660c5c006806711aa00fc66981bb0362195c3308cc3008a08bc27081f1178211b41198084801b0084033820d00120954045826e801300841068067001200a412b820711aa0502004c021041a019c022801d045e096c10f800900ea316c0528905001902960028cd3023d00360f881f710ba003203ac20d00ea017c43681750cc205241be890503e20294651812b01cb2db415b8a9880eb01d407282eb02820a2404340e583e205241be800c80eb06fc669400d824e0c12004c021041a330c033810302460fdc4828009001a039403a414180120d6a091c57501160fdc08ac221179103761868500811723544c6406781ba019c00e802100ca011400581f1041a018c055800f0aea14fc69f84010cba195c3308379045e0e6c1668d0107f208a426e878f059606c41368255043e05045aa86811531019e00e80dd0a7e34fc482806680eb003c330807504b5019e010800b041a037429f804507360f24033808b00ca330c055891b1a8d022e06e853f003a0084005820d008a0e6c1e4806704ae1b3427d8d3f0cc20bbc2b28063024607c41bc822f015604d408a40678042007402280dd0a7e34fc36684fb02ae0954033800b00c6083433082ef011617ac0fc80aa80cf0e6c0058063041a07c4330806506f208bc49286a107d609b406080670376340417781158bd608cc0ac81150255055e022839b00420374032825b0d42002c031805d041a198426c822100eb09a403a40dd8042037412a822b0015047e137827304ae03ba06ec0210016047c01080dd003a10041a1820d05d6055c1378401010e087c1454157872a353208fc0210016047c12a822a823f0084005820d04de0084005801d01ba10041758bcb0a8a34fc14e40dd8042002c10680dd003a100466e811f0042002c031820d008a0bbc2b2815702c6100466e8cc503f2021a0b1c40119ba30dc14e415788aa1724137821f05ca245c5b6411f803a100466e8021023e002c031805d01fe172a08fc0210016083414e80dd84aa09ba025c0dd154101160258021008a055a069c167050d0116010800b041a012c29f801d1a7e241402282e30157018c1b680838442081a033c0ab05fd01160258021008a27ba025c021001608344368021003a002c106804b008a0d0c6618372809700740b880210016020c1068067003a034c0258cc304de09cc10f84a704aa095c0778149023d034e00e8343010600840058063041a058c662840b01a5058e010800b00c60834691855713ba034a041c02101060bbc13a8049043e1aa438d408587222ae2013c6c30136009a041c01d0042002c1068063198a0bbc140834301a5019e010839700160834081404d872e0ff200ec085009a00741bc855b0042055c0fb806701061d5c14740678042039403341578aea2002052c2ef0eb617aa042c2d5009b0084005820d003a0de42ac855b009a19e4042865d014a07dc02284b306ea09ac1b440a586f22632042c01d0042002c106804d0cf215642ad809900de066c1bc818303ed01361bc85590ab60ff41f381f7008a0294034802b05c20de402680850c5218c43e5816e810b11641958ba30a5a22da041c6770ce2241200ec01d0cee15642ad81570c52005a03ac22d05dd019e005866102c5007603a8067003a020c32b86610ab2156c0108575010a07540058163817a083402f805911aa0bbc110822c810b0fdc4bd84db09c212a431b81af036207d4437808500d200340dc841a810b0024015841a810701d40338021001615d41f9822f03e20ea40e640758042156c005820d00c6020c12b8074810700840c4801d0736019c0058063041a156c60c8083010a) (q (ReplayFast.packedGroup 6 0x232a039c0c309d60bac04080730fde02ec33b821303ce023c423828d010d02ee3f78213006202ec01881e709c602ac4238516810313ac17580810332039a039c0c30426031c27588550cee1d5c1278072818f094c02740c3818e030c01c81bd0ac6135a063c21301022bec01c89050186318c627814904ae135a061c3370102084c57d8333120a318a057c0c706650276288800880730074198803900e30954027c6af12ca313a01cc0e501c6036c10981f1019200e41f883ef125e013c27582eb00e20274684834f01ba07941208105020e17240be40718cf633ac3f782b3066e24140578c4e809f03942758905189e094c00e4039803a039407180db042601c40618039009e2f740a5833701b213aa01cc0c300e2039407180db042613ac1758855120a079462780af066e2bdc01c8a5d048200d4082847e815f21540a188b30bae065406887ef027e02ba061c07101ca094c178407181ca038c06d821307da03b4038804f0a4e0ddc0a58337018613aa038c0ed01ca038c06d839f0062249c057872905de24146278071010103b607280ed04a6039a076c21315f60202072c01d0426020457d80e5017a1cc4197830301cf241462740e584262bec12f86b1060e0ccc3dd86771726107a06fc25f042602f4111821f066619dc096841711a614541a4807d13fd03662eb814281af0fb42f740cf83a223fa063c3b905dd03161f6839f08be0dda055c6570cba1902038c30300e1026660c8056812312cc1ba408f8a2a03b203ec0c5006901e63c1807280df233c32a865b190e112c320406b81e220aa033c8ab046d017602e80ea80c7082c100405d857e039a023c22504b900b60f18cc280430a745e5801c802f07e42c840138bc2124a006c013001a18e42ac855b0c6a00840488013001a008431a863d04f2095400b814709b61e2c253805c802f0de4117801304f207c40068021008d003613c802d00ce338403580170bf6085c031875112e614445e9800d020626aa035c02d04f2051c033c171002900b613c800903e208bc01681a9134500b61bc8242802f14340098279005200b42bc81f104b2005c05589df151a2cdc0358b4c802f00a400b8b3b174e0ab455c405d81562cea016c029015608bc1bc802904f207c41214017805a005c13c814706f208bc13c81f1008f02ac1214017802e0022016c0290a1a02ac5a683ad151900a600487af0b860052010c6390029005e5e980148027026428780210ab218a43188013005209e402385c70f96005c0ab835504ce00b410740178026026428780210ab218a4318802904f202ac02385c70f9615d42ca81f10c6e08bc1bc805d024231341fc84a7002e0b3a02ec0130132143c01085590c5218c401482790156011c2e38597158216540f88637045e019c031810d06f21ed402e40678026026428780210ab218a4318802904f202ac02385c709ea1f2c2ba81a1041e099c12d8079189a026c05183f9059101760cb808e808f15640ac824a8053274446d8492802f0fe425380288027008404c800917a618a42ac80170c6e143c1bc805d05de0b0416b81e3194e0d540238ce3033e004c016806680bb18a42ac801705e9016e46d87d480532cf4595842516710086037812b0132143c2d281a902c6008419e85790392051c0ac8217042230545238bd700ba018c02d85cb0ea209dc4b9807d1a9a329c2cb825b04ca031c08781c10386033c5b38029177a036408580de819f04f4067802907d22ef2067c1270279031e0cf814901ca046203ec6f304ca1bcc2db8361089a06dc0dd8c150bf1008603781630256085c031821102b2026428784010d9a035c010872d029a033c0d881bb018e096c20587a100fa246c04440218a1e100406b814d0041039608f80e5091e0362037c09901ae0264287806f088e0d2c226840106861b340a6808904b501be00581630132143c2db83430aba01bc0a684c70f1619ec68741638a1a02620acc1e70421055e653825a828f0dec10b412b82e20262093c675174210e406c410d80ba067c2028c8f013604341b6412582922d9a091c533164d047e54d8b01052a2c8208cca37152e0a7c57e410b891a0fa444c41038c76292201bc1ad006d03ce33b81ea81d30c8443d40e585a20fa41c082d081a70fa43d4409981320cc2067caa3183209c2045cb7d15760cfc1a04085810a022c06786bb1409033e15482a7143102ae17481a9178d0296052829b05520ab454b40a5853606cc5454099802a051a047c18b1511006e00d831481170aac15282ad147502165a68b1f056a28d203cc12106ca28d2038c1070511007600e85ed0c962842023c37b042500ee07987dc8047144456e8184803b039451c40158116008c004807104aa0054042878b0a221b340bd40158046022c33d8009010a1ebc26385410a221b342bc837900e2095412c85e7003a0b6c3c5838b04e2011c1b5820d03ca02c40db81f10bae26e4117808f064e126c00a816b00f2068c20182df0076086c15180cf0dba1c9a047c3330ee209f43af84830fba213443e887f0e06118a045c00900e20954042851d011e15e4045408f803a01c412a851d07fd022e5eb84a680eb1564288824480e3002428880750aba15143668071003a096c01880898a6a09c401280a680eb01c4011867710aa190a038c0750012008c00e8511010a) (ReplayFast.packedGroup 6 0xac13381db004a268c2ba800506320cc4001884d10be21e419d812f011609fc26180b30fba0b0c01386f10dde221437f81ab0dee0dfc0aa83af08b500960d4800a801b002c0d487a9066200940138885001a268c00283190006213442f827f0056076c16186f10dde1bfc37b845b17d200ce10c83af0f160dfc43c402b8422002a012c00d1346001418c87dd06661ea4088884d10be04bc13f84cf0196220c47289090cee0982006c9a3000a0cc410f832718c20304030878b06621cac12f800d10d60fdc024874107c100161988061004a1f74088802b000a00cc036860d073100ce51c86c30096334a015c33100c2002c330803303c632cc1698901006a087c09a802b009d00ce2ba80250fba044419887a900c201440e589a310f2213426180b3067604bc347815102a6217c29b887e804b00f4198802700c2002c012802b009a0014019803f023603ec07f808500822bd4376885f04fe2132026c00b0cc219743c8885f006a21346658226806b078c659822118dd009601e87a900c228e408b887b004a195c2b985750ade03840548b1d068e0abc3558b64804b0cc4013805d00a20014044888107d200cc3c08b1d10fa0fe4026802508d200d2019c00b068e00cc4d1403d8662009c02e800b02f2087c388804102ca1e443c58cb300b203bc3af865b0c02197443c89a3109a028c137856b0276076c01e887c81170444005878b196621e44d1879d109902260e984ab1872322c0c9819e810f083c0054085868e17140914083801e020a01fc03f1989018e188888080172024005806281030e9430a407f82da048408885330db501e610f827104da079432e841305060c52020c21f061e06dc0204075843e0972008c55b001200546958010804319dc2fa85d305d60082034c0a100d203da039c3df133101c6224812080df0c94049406b83aa1274447406982b622aa033c01105d900de04e855c8047019c43580230027004c2ad85590491004e0068065002218a431885bd0b720bbc00986c48047019c004886b001a01942ad85590046084c00886390c5218c40ab81a10119008e435800d00460194031402380ce00242ad897d10d6207c00680230fa601941268823022618dc01b406790d600340328061842e07fc404405d8cda221201cc56f0071016e18f82d9013e0d8a02cc15d06460c3a01bc633006d013e05b80848087101c24e8d0c808332545604027804e008c5a5857b1691009e011832d004e2f1c33b84d1004e2f1c01184870b6a16ec39680c1065a306443386770ece0ed401c81a10fa900e63058550804f200c1a340258a0e0102011c32d189a008c012802700720fcc1fe80bf03a202840ad8059046a208425784908073013c01380250046007400486cb009e313401180270072009400e80090ab20cb4021802b033e26b40524043801201a40218210809f313401180270072009400e80090ab20cb4050815b18e2016460f8991104202e44d686d1052500e61ec83a912ea0a82013c00b004b00740048217189a008c012801d001215642ad805b07fa0a840f78ba2804b008c62681d101420172011c00d00ca1ac4006401d865a0074011800d01420094625857713220dec4554025803a008c00680a1065a03bc0c28d27074d00761968d5f003a144c5f08027009e2ee4012803908821a2c2028c8708d6026c1c9801f00c20ed436a4061954e09ca013c32d009e00746af8bb9004a144c01c85b917c2009c1d0872d0015009e00e85131abe00e4220868b065a013c5dc801f0146028401389370111009e6af801d065a013c5dc8025003e02846268026809f2f4c00ec32d04c60cb432381910039008e011834c8097003413140238776008a01cc0a306a900de008820905e900ce2ec8cb0805f0dec004401f8cae08fa00bc01f03b1004600b80eb007213ac0088017119600bc1ed80ad04ae039a00bc0390066033c275803907b6004400b803305d600dc4238bcb006e158c4558a130bd2013a01bc009013a096c2a280750ab900ce06d80e3071205dc0e082050425005e01c8017019e00e400884eb00e2117c19782eb108e2f2c01985630c6a234c0df80c506ea000c0354033843a00cc288854500c2047200bc18f0711004600b80111195005e00884eb007200dc0758121002e01bc00b802f077a03f43ad81df009601cc0a484d68097048416683bc802f0f6c01780ad045e0ef4080875b02420e8c0ef842305d607c412980490706005c33b841707a20ea4025808b0616254200bc3db005e02b41de80fd0eb6005a01bc01101d613ac00880390242077c2248855116620d4019811d01fa11fc245875b07b60bac05680170626049200bc253015d004600b80cf002e074401c802f01b600dc04b81c1002214141094017807213ac0438081002e0e24047812100f2215403383ed012210fc1b182130e9601fa048c03909d6021c0408017011e048403c8855037a019c1f6844f06f2108c0f8800304260b9c03f84070915023e090885500de06f4033840909d22daa033c1bf024220d401984490eb619642458298802f00e427582eb010e02040908389037e0cdc19786770c1e234c31f8417089224140a180170baa035c1f980910cd224dc033408780720e241318039071213ac01c80df024102061c481f280e7284c0b484b6807300e407580730072))) (q (ReplayFast.packedGroup 6 0x6dc42681a710be0c9c00d8046801f001c44285e7000a002c0078017006e1ea4008884d00320092008c5e70012001c442800b005a078c43c826f0ad602cc10c821f02f2217c19c805310fa1c6c13e876f08b633e41ee86fa801f00141ec8c5b0f520354003800b006e03840c3845c8013001c002800b0aea15bc0008037001e220c00b80e10011003e0038885000a19743c8885f0c0a000416d805d0ade15cc32b8569001a21340bc812f198e21f440b887b0e7216c408b88810e0e128443f4009800a001c442865d0f22217c00481a71099002600380091102003c00580050002179c00b87a90cba1e4442f83390aea21e42b785730cae15a444281e302f2014c26b887d07ee02a402285c50a2a09aa007c00b000a00042f380170f52221432e879110be181419c857510f2195c2b483190522069c42681e3004227b439b805310fe21f40aa8be30e3621ec13e8c130efa0bf2004c00b000a00042f380170f52001c442865d0f22217c30282db039e002418c8539052221ec04a887d02be03e403d40098016001400085e7002e1334350865d0f22001c0bc84d6800f00140058c4d065a1afc00e888110be12f419c800100120b6c00886750f52034c0e780070cc215a432b865d0ae615d42b780ab003e1d9c07988790b4a121443f88830166025460684d502aa21f43a3875306ae1af439e812906b2187a003c00b000a313444080010022034c16d801d00120cb4011884d000e009c441867710ce1d9c43d80e90a35001e003800f007d009e0028c4d1102002c00887a9039e009c0ed883e804f001462688810cea1afc42f84bd198627b41398879071e02c42b5887f02aa181c39240238016001462688810002004406987a90cea1afc42f8339005a078c0068879004227b4137888301660e3c10c807310fe1d1c0aa86070dea0334180887d04fa1c6a010c007010500661938074802f02f41d38c5b00be056c01782ef04a21eac09c401380020012008c0bd074e061c084400580260084009884d000a0064008801700ba002c01681e310da15a401186f711060ce4442887910fa181426185cd0eb1008e002800b03c6235410c801700321f744ea8022802f0014005801703c6235410f885e802f004c426401180260064002800b0022005c42f821f11aa078c3eb885b00fe10bc05a88590086215a00bc7dd002e004e3ee81c5003204bc1608027000a002c4d18111002634bc0144013910a1f7442f833300260b1c015803b00d6018a015c1110e7500a610f8c6311aa19740ed81e5058609f418b860302c231ac4554027800a002c18c80270731004600887dc803300643ee40058fba001400cc61d0021001601487a9109a01b400282db0fba0bbc088812f0032194c32e802b0666217c24d827f1216032a015c65d0c32318401d887f016212fc19a4029800a002c175802903c61abc015826d04be0304395402b8442087c4e9402380221fda00cc011064a1874002801502220064011833314721b0c13140238c3a241401140198222004430e8005002a017400683250b4a015c0378019024228e4199821f04be351c14b813310fd008e0028015043e002c630826f036e03040f183170ebe097c6338d47014e16446aa829700620bbc16d867b042a172418440158052027400a86cd00ad0046442802300220ca40b28413014e001401880090df90046008885e80472214008800b10be0ca40134011910a004400b8021801a213200bc84d0016078c08881c5068e07c4001888300461ea413d88d510da1b9410c82210cc21b24010831b02a20be437c86fb0dd61ae415d82b902e616b400b4023801600b443c84c303c6044418d82f7019604a4098887d0bc61c3a010c27d00b6017c18f40118022004e13f831b02a2002c0f881c5022204bc16e80210dde004c37b80cb0c9e0bf2010c53b1105004613f831b02a2002c0f88011000a03240e28111025e0b7400982c50c9a0bf434386f8802709fc18d81510de21bbc35c86e90dee05cc11e82b904720be2008c27f05820c6c0058111025e00840098011004618ac2dd85b50131008e0e282db02a2008c015806700a201dc0a288d50d4e08641af402b85ee21ac3d480550196235c47181410511008e16d80230f52032c475857b11d1008e0328066802318e401183790021004e00581210b7a004c00883db004204842de8677082e0ed401c8013005614bc459402b8b7a1cfc01540138b7a0f6c33b80130f06105c45983b500e200e4015c515048d00860058a39024216f4010400d80160bac0f18955001a0012013c0bd00f1003605e8cb303c603d40134001800a02f400581d1001a00ac0008331074e316c084806500be056c1288575198600fc0f381c1026e041469a806900fa12941a789a300690006626800d0cf634242fd85fd0fb2000446d40358cfe26744504001800a003401589a3000100ae00581d1017a32cc0f1835d0662009e08a8086801b001405e800b001a0cc41d38c5b0e22017c0ad8251004e32cc1108138804f31344268883110a00960d3885e801b001419880bd0016009c1d38c5b00a2056c12883d902520d1c0d2400586620014006865d0aea00944d1802b043e0c9c38187dd02221ea4426887900c20cec09784c3016601440a2868f0d4e053c0a98723062e21fc1bf875f010100ae3d481cb001a) (q (ReplayFast.packedGroup 2 0xb6c004888500060af4161887d03b6330c139826f10f206ec10c845b0df61bfc0ee8357112d000e0008883001a2134002800f0032217c13f8007110a18140bc80030de21bbc37f86f70e2600cc17d400f8026001c01b880d0a820052000c0050002001c44280050016003c27984ef09ee088c1c5872d03c6) (ReplayFast.packedGroup 1 0x19880050016002400980010f5202f43f883a6800300044418013001a2134002800f0032217c13f800702f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21173 : (runProg 6 (evenMask 217) (s21173,get4 s21173 0) p21173).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h24 h32 h38 h44 h76 h82 h87 h88 h90 h96 h102 h108 h116 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4517 u32 32) u38 38) u96 96) u102 102)
  have u81 := (R (R (R (R Z4518 u32 32) u38 38) u96 96) u102 102)
  have u33 := (R (R (R (R Z4519 u32 32) u38 38) u96 96) u102 102)
  have u97 := (R (R (R (R Z4520 u32 32) u38 38) u96 96) u102 102)
  have u12 := (R (R (R (R (R Z5003 u32 32) u38 38) u76 76) u96 96) u102 102)
  have u26 := (R (R (R (R (R Z5533 u32 32) u38 38) u90 90) u96 96) u102 102)
  have u56 := (R (R (R (R (R Z5722 u32 32) u38 38) u96 96) u102 102) u120 120)
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s21173 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5236 u32 32) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z982 24),(R Z7038 u82 82),(R u24 Z982 24),(R u24 Z982 24)⟩,Z2096,Z3124⟩,⟨⟨(R u65 Z226 65),(R (R (R (R Z5721 u32 32) u38 38) u96 96) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1273,(R (R (R Z7222 u44 44) u82 82) u108 108),Z1273,Z1273⟩,Z2345,Z3318⟩,⟨⟨(R u65 Z441 65),(R (R Z6276 u44 44) u108 108),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1473,Z7584,Z1473,Z1473⟩,(R u49 Z2544 49),Z3620⟩,⟨⟨Z707,Z6829,Z707,Z707⟩,⟨Z1824,(R (R Z7754 u44 44) u108 108),Z1824,Z1824⟩,(R u56 (R u24 Z2878 24) 56),Z3875⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5280 u38 38) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z1052 87),(R Z7079 u116 116),(R u87 Z1052 87),(R u87 Z1052 87)⟩,(R Z2135 u97 97),Z3199⟩,⟨⟨Z287,(R (R Z5754 u38 38) u102 102),Z287,Z287⟩,⟨(R u26 Z1297 26),(R Z7250 u82 82),(R u26 Z1297 26),(R u26 Z1297 26)⟩,Z2378,Z3378⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z6520,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u26 Z1517 26),Z7639,(R u26 Z1517 26),(R u26 Z1517 26)⟩,(R u113 Z2633 113),Z3670⟩,⟨⟨Z723,(R (R Z6864 u44 44) u108 108),Z723,Z723⟩,⟨(R (R Z1869 u108 108) u116 116),(R (R Z7823 u44 44) u108 108),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,(R u113 Z2958 113),(R (R Z4788 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5378,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1088 24),(R Z7134 u116 116),(R u24 Z1088 24),(R u24 Z1088 24)⟩,Z2170,Z3225⟩,⟨⟨(R u87 (R u79 Z340 79) 87),(R (R Z5810 u38 38) u102 102),(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨Z1341,(R Z7279 u82 82),Z1341,Z1341⟩,(R u63 (R u15 Z2420 15) 63),Z3463⟩,⟨⟨(R u12 Z576 12),Z6672,(R u12 Z576 12),(R u12 Z576 12)⟩,⟨(R (R Z1734 u33 33) u38 38),Z7671,(R (R Z1734 u33 33) u38 38),(R (R Z1734 u33 33) u38 38)⟩,(R u113 Z2731 113),Z3745⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z6906 u82 82),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,Z1990,Z3008,Z4882⟩⟩,⟨⟨⟨Z180,(R (R Z5656 u32 32) u96 96),Z180,Z180⟩,⟨(R Z1126 u88 88),(R (R (R Z7183 u44 44) u82 82) u108 108),(R Z1126 u88 88),(R Z1126 u88 88)⟩,Z2230,(R u127 Z3257 127)⟩,⟨⟨Z392,(R (R Z6084 u44 44) u108 108),Z392,Z392⟩,⟨(R u12 Z1402 12),Z7442,(R u12 Z1402 12),(R u12 Z1402 12)⟩,(R Z2505 u108 108),Z3533⟩,⟨⟨(R u79 Z656 79),(R Z6748 u82 82),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1783,(R Z7715 u116 116),Z1783,Z1783⟩,(R (R Z2802 u102 102) u120 120),Z3813⟩,⟨⟨(R Z941 u17 17),Z6981,(R Z941 u17 17),(R Z941 u17 17)⟩,Z2039,(R u127 Z3062 127),(R (R Z5141 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z5259 u32 32) u38 38) u96 96) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z988 24),(R Z7044 u82 82),(R u24 Z988 24),(R u24 Z988 24)⟩,Z2112,(R u127 Z3151 127)⟩,⟨⟨(R u65 Z239 65),(R (R Z5726 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z7227 u82 82),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,Z2351,Z3324⟩,⟨⟨(R u65 Z450 65),Z6403,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1482,Z7596,Z1482,Z1482⟩,(R u49 Z2549 49),Z3637⟩,⟨⟨Z711,(R Z6836 u116 116),Z711,Z711⟩,⟨Z1831,(R (R Z7762 u44 44) u108 108),Z1831,Z1831⟩,(R u49 Z2921 49),Z3882⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5352 u32 32) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1064 87),Z7098,(R u87 Z1064 87),(R u87 Z1064 87)⟩,Z2143,Z3208⟩,⟨⟨(R Z296 u102 102),(R (R Z5760 u38 38) u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u26 Z1301 26),(R Z7255 u82 82),(R u26 Z1301 26),(R u26 Z1301 26)⟩,Z2386,Z3434⟩,⟨⟨Z512,(R (R Z6552 u44 44) u108 108),Z512,Z512⟩,⟨Z1535,Z7643,Z1535,Z1535⟩,(R Z2645 u116 116),Z3697⟩,⟨⟨(R u15 Z735 15),(R (R Z6876 u44 44) u108 108),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1892 u33 33) u38 38),(R Z7830 u116 116),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,Z2977,(R (R (R (R Z4850 u32 32) u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5393,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1092 24),(R (R Z7153 u44 44) u108 108),(R u24 Z1092 24),(R u24 Z1092 24)⟩,Z2180,Z3229⟩,⟨⟨Z353,Z5834,Z353,Z353⟩,⟨Z1369,(R (R (R Z7286 u44 44) u82 82) u108 108),Z1369,Z1369⟩,(R u127 (R u79 Z2446 79) 127),Z3489⟩,⟨⟨(R (R u12 Z589 12) u44 44),(R (R Z6688 u44 44) u108 108),(R (R u12 Z589 12) u44 44),(R (R u12 Z589 12) u44 44)⟩,⟨Z1752,(R (R (R Z7679 u44 44) u108 108) u116 116),Z1752,Z1752⟩,(R u113 Z2739 113),Z3759⟩,⟨⟨(R u15 Z762 15),(R (R Z6914 u82 82) u116 116),(R u15 Z762 15),(R u15 Z762 15)⟩,Z2006,(R Z3016 u90 90),Z4894⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z5662 u32 32) u96 96),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u87 Z1171 87),(R Z7193 u82 82),(R u87 Z1171 87),(R u87 Z1171 87)⟩,(R Z2237 u108 108),Z3264⟩,⟨⟨Z401,(R Z6159 u116 116),Z401,Z401⟩,⟨(R u12 Z1414 12),(R Z7471 u116 116),(R u12 Z1414 12),(R u12 Z1414 12)⟩,(R u49 Z2518 49),Z3564⟩,⟨⟨(R u79 Z660 79),(R Z6757 u82 82),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1798,(R (R (R Z7724 u44 44) u108 108) u116 116),Z1798,Z1798⟩,Z2806,Z3830⟩,⟨⟨Z952,Z6990,Z952,Z952⟩,(R u56 Z2050 56),Z3082,(R (R Z5147 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5263 u32 32) u96 96),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z7048 u44 44) u82 82) u108 108),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,Z2119,(R u127 Z3162 127)⟩,⟨⟨(R Z269 u38 38),(R (R Z5734 u32 32) u96 96),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1287 u81 81),(R Z7237 u82 82),(R Z1287 u81 81),(R Z1287 u81 81)⟩,Z2358,Z3328⟩,⟨⟨(R u26 (R u12 Z471 12) 26),Z6428,(R u26 (R u12 Z471 12) 26),(R u26 (R u12 Z471 12) 26)⟩,⟨(R Z1495 u95 95),(R (R (R Z7624 u44 44) u108 108) u116 116),(R Z1495 u95 95),(R Z1495 u95 95)⟩,(R u113 Z2573 113),Z3644⟩,⟨⟨Z715,(R Z6845 u116 116),Z715,Z715⟩,⟨(R Z1844 u44 44),(R (R Z7777 u44 44) u108 108),(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R u113 Z2940 113),(R (R Z4757 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5366 u32 32) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1077 24),Z7106,(R u24 Z1077 24),(R u24 Z1077 24)⟩,Z2153,Z3214⟩,⟨⟨Z300,(R (R Z5792 u38 38) u102 102),Z300,Z300⟩,⟨(R u26 Z1305 26),(R Z7263 u82 82),(R u26 Z1305 26),(R u26 Z1305 26)⟩,(R Z2395 u102 102),Z3445⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z6584 u44 44) u108 108),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R (R Z1548 u90 90) u96 96),Z7653,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,(R u56 Z2666 56),Z3704⟩,⟨⟨(R u79 Z744 79),Z6886,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1911,(R (R (R Z7843 u44 44) u108 108) u116 116),Z1911,Z1911⟩,(R u26 Z2984 26),(R (R Z4855 u32 32) u96 96)⟩⟩,⟨⟨⟨Z141,(R (R Z5602 u32 32) u96 96),Z141,Z141⟩,⟨Z1101,(R (R Z7158 u44 44) u108 108),Z1101,Z1101⟩,(R Z2184 u108 108),(R u63 Z3247 63)⟩,⟨⟨Z366,Z5865,Z366,Z366⟩,⟨(R Z1388 u95 95),(R (R Z7338 u44 44) u108 108),(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R Z2476 u44 44),Z3498⟩,⟨⟨(R u15 Z621 15),Z6721,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1761 u97 97) u102 102),Z7688,(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,Z2750,Z3763⟩,⟨⟨(R u79 Z786 79),Z6930,(R u79 Z786 79),(R u79 Z786 79)⟩,Z2025,(R u63 Z3037 63),Z5063⟩⟩,⟨⟨⟨(R Z193 u76 76),(R (R Z5711 u32 32) u96 96),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),(R Z7200 u82 82),(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,Z2300,(R u63 (R u56 Z3269 56) 63)⟩,⟨⟨(R u1 Z411 1),(R Z6196 u82 82),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z7483 u116 116),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,(R u113 Z2527 113),Z3578⟩,⟨⟨Z691,(R Z6763 u82 82),Z691,Z691⟩,⟨(R Z1813 u97 97),Z7729,(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R u127 Z2849 127),Z3858⟩,⟨⟨Z970,(R (R Z7017 u44 44) u108 108),Z970,Z970⟩,Z2074,Z3101,(R (R Z5160 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5268 u38 38) u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1023,(R Z7052 u82 82),Z1023,Z1023⟩,(R Z2130 u97 97),(R u127 Z3166 127)⟩,⟨⟨Z276,(R (R Z5743 u32 32) u96 96),Z276,Z276⟩,⟨(R u26 Z1293 26),(R (R (R Z7243 u44 44) u82 82) u108 108),(R u26 Z1293 26),(R u26 Z1293 26)⟩,Z2367,Z3357⟩,⟨⟨Z492,(R (R Z6476 u44 44) u108 108),Z492,Z492⟩,⟨Z1500,(R Z7631 u116 116),Z1500,Z1500⟩,(R u49 Z2597 49),Z3660⟩,⟨⟨Z719,(R Z6853 u116 116),Z719,Z719⟩,⟨Z1857,(R Z7800 u116 116),Z1857,Z1857⟩,(R u113 Z2952 113),Z4771⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5371 u32 32) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1082,(R (R Z7123 u44 44) u108 108),Z1082,Z1082⟩,(R Z2162 u44 44),Z3221⟩,⟨⟨(R u79 Z328 79),(R (R Z5801 u38 38) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1309 26),(R (R (R Z7273 u44 44) u82 82) u108 108),(R u26 Z1309 26),(R u26 Z1309 26)⟩,(R Z2400 u102 102),Z3456⟩,⟨⟨(R u79 Z555 79),Z6624,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z7667,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u49 Z2707 49),Z3721⟩,⟨⟨(R u79 Z750 79),Z6900,(R u79 Z750 79),(R u79 Z750 79)⟩,(R (R Z1922 u97 97) u102 102),Z2997,(R (R Z4868 u38 38) u102 102)⟩⟩,⟨⟨⟨Z173,(R (R Z5621 u38 38) u102 102),Z173,Z173⟩,⟨Z1122,(R (R Z7166 u44 44) u108 108),Z1122,Z1122⟩,(R Z2188 u108 108),(R u127 Z3251 127)⟩,⟨⟨Z380,(R (R Z6012 u44 44) u108 108),Z380,Z380⟩,⟨(R Z1393 u95 95),(R (R (R Z7389 u44 44) u108 108) u116 116),(R Z1393 u95 95),(R Z1393 u95 95)⟩,Z2495,Z3519⟩,⟨⟨(R u79 Z645 79),Z6735,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1770,(R Z7694 u116 116),Z1770,Z1770⟩,Z2788,Z3773⟩,⟨⟨(R Z887 u17 17),Z6945,(R Z887 u17 17),(R Z887 u17 17)⟩,Z2030,(R u127 Z3051 127),(R (R Z5127 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R (R (R Z5717 u32 32) u38 38) u96 96) u102 102),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u56 (R u24 Z1201 24) 56),(R Z7217 u82 82),(R u56 (R u24 Z1201 24) 56),(R u56 (R u24 Z1201 24) 56)⟩,Z2329,(R u127 Z3293 127)⟩,⟨⟨(R u1 Z426 1),(R Z6220 u82 82),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1468,(R (R Z7573 u44 44) u108 108),Z1468,Z1468⟩,(R u113 (R (R Z2540 u81 81) u97 97) 113),Z3593⟩,⟨⟨Z703,(R Z6790 u116 116),Z703,Z703⟩,⟨Z1818,(R Z7738 u116 116),Z1818,Z1818⟩,(R u56 Z2871 56),Z3866⟩,⟨⟨(R u24 Z976 24),(R (R Z7030 u44 44) u108 108),(R u24 Z976 24),(R u24 Z976 24)⟩,(R (R Z2080 u102 102) u120 120),(R Z3120 u108 108),Z5168⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5247 u32 32) u96 96),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u24 Z983 24),(R Z7040 u82 82),(R u24 Z983 24),(R u24 Z983 24)⟩,(R Z2105 u33 33),(R u63 Z3127 63)⟩,⟨⟨(R u65 Z227 65),(R (R (R (R Z5723 u32 32) u38 38) u96 96) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1274,(R Z7223 u82 82),Z1274,Z1274⟩,Z2347,Z3320⟩,⟨⟨(R u65 Z446 65),Z6280,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1478,Z7587,Z1478,Z1478⟩,(R u49 Z2545 49),Z3632⟩,⟨⟨Z708,Z6832,Z708,Z708⟩,⟨Z1825,(R (R Z7759 u44 44) u108 108),Z1825,Z1825⟩,(R u56 Z2880 56),Z3879⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5281 u38 38) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1053 87),Z7081,(R u87 Z1053 87),(R u87 Z1053 87)⟩,Z2136,Z3200⟩,⟨⟨Z290,(R (R Z5756 u38 38) u102 102),Z290,Z290⟩,⟨(R u26 Z1298 26),(R Z7251 u82 82),(R u26 Z1298 26),(R u26 Z1298 26)⟩,Z2380,Z3380⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z6536,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u26 Z1518 26),(R Z7640 u116 116),(R u26 Z1518 26),(R u26 Z1518 26)⟩,(R u113 Z2634 113),Z3680⟩,⟨⟨(R u15 Z727 15),(R Z6866 u116 116),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1870 u108 108) u116 116),(R (R (R Z7824 u44 44) u108 108) u116 116),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,Z2961,Z4789⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5383 u38 38) u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1089 24),Z7136,(R u24 Z1089 24),(R u24 Z1089 24)⟩,Z2171,Z3226⟩,⟨⟨(R u79 Z341 79),(R (R Z5812 u38 38) u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1362,(R (R (R Z7283 u44 44) u82 82) u108 108),Z1362,Z1362⟩,(R u63 (R u15 Z2421 15) 63),Z3465⟩,⟨⟨(R u12 Z579 12),(R (R Z6676 u44 44) u108 108),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R (R Z1735 u33 33) u38 38),Z7672,(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,(R u113 Z2732 113),Z3746⟩,⟨⟨Z758,(R Z6907 u82 82),Z758,Z758⟩,Z2001,(R Z3013 u90 90),Z4884⟩⟩,⟨⟨⟨Z183,(R (R Z5657 u32 32) u96 96),Z183,Z183⟩,⟨(R (R Z1128 u82 82) u88 88),(R (R Z7185 u82 82) u116 116),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,Z2231,(R u127 Z3258 127)⟩,⟨⟨Z394,Z6119,Z394,Z394⟩,⟨(R u12 Z1404 12),Z7446,(R u12 Z1404 12),(R u12 Z1404 12)⟩,(R u49 Z2510 49),Z3545⟩,⟨⟨(R u79 Z657 79),(R Z6749 u82 82),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1788 u33 33),Z7716,(R Z1788 u33 33),(R Z1788 u33 33)⟩,(R (R Z2803 u102 102) u120 120),Z3823⟩,⟨⟨(R u87 Z948 87),Z6982,(R u87 Z948 87),(R u87 Z948 87)⟩,(R u56 Z2040 56),(R u127 Z3063 127),(R (R Z5142 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5260 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z989 24),(R Z7045 u82 82),(R u24 Z989 24),(R u24 Z989 24)⟩,Z2113,(R u127 Z3152 127)⟩,⟨⟨Z244,(R (R Z5727 u32 32) u96 96),Z244,Z244⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z7231 u82 82),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,Z2352,Z3325⟩,⟨⟨(R u65 Z452 65),Z6407,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1490,Z7604,Z1490,Z1490⟩,(R u49 Z2550 49),Z3639⟩,⟨⟨Z712,Z6839,Z712,Z712⟩,⟨Z1834,(R Z7763 u116 116),Z1834,Z1834⟩,(R u49 Z2926 49),Z3883⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5363 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1065 87),Z7100,(R u87 Z1065 87),(R u87 Z1065 87)⟩,Z2144,Z3210⟩,⟨⟨(R Z297 u102 102),Z5763,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u26 Z1302 26),(R Z7256 u82 82),(R u26 Z1302 26),(R u26 Z1302 26)⟩,Z2387,Z3436⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z6564,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨Z1536,Z7645,Z1536,Z1536⟩,(R u56 Z2652 56),Z3699⟩,⟨⟨(R u15 Z741 15),(R Z6881 u116 116),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1893 u33 33) u38 38),(R Z7831 u116 116),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,(R u26 Z2978 26),(R (R Z4851 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5598 u32 32) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1093,(R Z7155 u116 116),Z1093,Z1093⟩,Z2181,(R u63 Z3233 63)⟩,⟨⟨(R u24 Z356 24),Z5845,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1375,(R Z7289 u82 82),Z1375,Z1375⟩,(R u127 (R u79 Z2447 79) 127),Z3491⟩,⟨⟨(R (R u12 Z590 12) u44 44),Z6713,(R (R u12 Z590 12) u44 44),(R (R u12 Z590 12) u44 44)⟩,⟨Z1753,(R (R Z7680 u44 44) u108 108),Z1753,Z1753⟩,(R u113 Z2743 113),Z3760⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R Z6915 u82 82),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,Z2009,(R Z3017 u90 90),Z4897⟩⟩,⟨⟨⟨Z190,(R (R (R (R Z5708 u32 32) u38 38) u96 96) u102 102),Z190,Z190⟩,⟨(R u87 Z1174 87),(R Z7195 u82 82),(R u87 Z1174 87),(R u87 Z1174 87)⟩,(R Z2238 u108 108),(R u63 Z3265 63)⟩,⟨⟨(R Z402 u88 88),Z6163,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1429,Z7472,Z1429,Z1429⟩,(R u49 (R (R Z2524 u17 17) u33 33) 49),Z3566⟩,⟨⟨Z669,(R (R (R Z6759 u44 44) u82 82) u108 108),Z669,Z669⟩,⟨Z1799,(R (R Z7725 u44 44) u108 108),Z1799,Z1799⟩,(R u63 (R u56 Z2814 56) 63),Z3831⟩,⟨⟨(R u87 Z960 87),Z6999,(R u87 Z960 87),(R u87 Z960 87)⟩,Z2061,Z3086,(R (R Z5157 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5264 u32 32) u96 96),Z35,Z35⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R Z7049 u82 82),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,Z2121,(R u127 Z3163 127)⟩,⟨⟨(R Z270 u38 38),(R (R Z5737 u32 32) u96 96),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u26 Z1289 26),(R Z7238 u82 82),(R u26 Z1289 26),(R u26 Z1289 26)⟩,Z2360,Z3333⟩,⟨⟨(R u12 Z472 12),(R (R Z6432 u44 44) u108 108),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R Z1496 u95 95),(R (R Z7625 u44 44) u108 108),(R Z1496 u95 95),(R Z1496 u95 95)⟩,(R u113 Z2575 113),Z3651⟩,⟨⟨Z716,Z6846,Z716,Z716⟩,⟨Z1845,(R Z7779 u116 116),Z1845,Z1845⟩,(R u113 Z2943 113),Z4760⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5367 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1078 24),Z7111,(R u24 Z1078 24),(R u24 Z1078 24)⟩,Z2154,Z3217⟩,⟨⟨(R u15 Z309 15),(R (R Z5797 u38 38) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1306 26),(R Z7264 u82 82),(R u26 Z1306 26),(R u26 Z1306 26)⟩,(R Z2396 u102 102),Z3451⟩,⟨⟨(R u15 Z531 15),Z6608,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z7655 u44 44) u108 108),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,Z2671,Z3708⟩,⟨⟨(R u79 Z746 79),Z6894,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1918 u97 97) u102 102),(R (R Z7845 u44 44) u108 108),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,Z2986,(R (R Z4857 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u12 Z146 12),(R (R Z5604 u32 32) u96 96),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1110,(R (R Z7163 u44 44) u108 108),Z1110,Z1110⟩,(R Z2185 u108 108),(R u127 Z3248 127)⟩,⟨⟨(R u24 Z369 24),Z5910,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R Z1389 u95 95),(R Z7340 u116 116),(R Z1389 u95 95),(R Z1389 u95 95)⟩,(R Z2477 u44 44),Z3500⟩,⟨⟨(R u15 Z622 15),(R (R Z6726 u44 44) u108 108),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1762 u97 97),Z7690,(R Z1762 u97 97),(R Z1762 u97 97)⟩,Z2753,Z3764⟩,⟨⟨(R u79 Z788 79),Z6934,(R u79 Z788 79),(R u79 Z788 79)⟩,Z2027,(R u127 Z3045 127),(R (R Z5064 u38 38) u102 102)⟩⟩,⟨⟨⟨Z194,(R (R Z5713 u32 32) u96 96),Z194,Z194⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),(R Z7201 u82 82),(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,Z2318,(R u63 Z3270 63)⟩,⟨⟨(R u1 Z415 1),(R Z6204 u82 82),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z7486 u116 116),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,(R u113 Z2530 113),Z3579⟩,⟨⟨Z692,(R Z6776 u116 116),Z692,Z692⟩,⟨(R Z1814 u97 97),(R Z7730 u116 116),(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R u127 (R u87 Z2850 87) 127),Z3860⟩,⟨⟨(R u24 Z971 24),Z7020,(R u24 Z971 24),(R u24 Z971 24)⟩,(R (R Z2077 u102 102) u120 120),Z3110,(R (R Z5161 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5273,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1046 u17 17) u23 23),(R (R Z7063 u44 44) u108 108),(R (R Z1046 u17 17) u23 23),(R (R Z1046 u17 17) u23 23)⟩,(R Z2131 u97 97),Z3175⟩,⟨⟨Z281,(R (R Z5745 u32 32) u96 96),Z281,Z281⟩,⟨(R u26 Z1294 26),(R Z7244 u82 82),(R u26 Z1294 26),(R u26 Z1294 26)⟩,(R Z2373 u38 38),Z3359⟩,⟨⟨Z503,Z6504,Z503,Z503⟩,⟨(R u26 Z1506 26),Z7633,(R u26 Z1506 26),(R u26 Z1506 26)⟩,(R u49 Z2598 49),Z3661⟩,⟨⟨Z720,Z6854,Z720,Z720⟩,⟨(R (R Z1865 u108 108) u116 116),(R (R (R Z7809 u44 44) u108 108) u116 116),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,(R u113 Z2953 113),(R (R Z4773 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5372 u32 32) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1083,Z7127,Z1083,Z1083⟩,Z2167,Z3222⟩,⟨⟨(R u79 Z331 79),(R (R Z5802 u38 38) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1311 26),(R (R Z7275 u82 82) u116 116),(R u26 Z1311 26),(R u26 Z1311 26)⟩,Z2401,Z3458⟩,⟨⟨(R u79 Z556 79),Z6628,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z7668 u44 44) u108 108),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u49 Z2717 49),Z3724⟩,⟨⟨(R u79 Z751 79),(R Z6902 u82 82),(R u79 Z751 79),(R u79 Z751 79)⟩,(R Z1923 u97 97),Z3002,(R (R Z4871 u38 38) u102 102)⟩⟩,⟨⟨⟨Z174,(R (R Z5623 u38 38) u102 102),Z174,Z174⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z7170 u116 116),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,(R Z2212 u44 44),(R u127 Z3253 127)⟩,⟨⟨Z383,Z6016,Z383,Z383⟩,⟨Z1394,Z7422,Z1394,Z1394⟩,(R Z2501 u108 108),Z3521⟩,⟨⟨(R u79 Z646 79),(R (R Z6743 u44 44) u108 108),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1771,Z7696,Z1771,Z1771⟩,Z2797,Z3794⟩,⟨⟨Z917,(R (R Z6966 u44 44) u108 108),Z917,Z917⟩,Z2035,(R u127 Z3056 127),(R (R Z5138 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R (R Z5718 u32 32) u38 38) u96 96) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R u24 (R Z1203 u23 23) 24) u32 32),(R Z7218 u82 82),(R (R u24 (R Z1203 u23 23) 24) u32 32),(R (R u24 (R Z1203 u23 23) 24) u32 32)⟩,Z2338,(R u127 Z3296 127)⟩,⟨⟨(R u65 Z434 65),Z6256,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1469,Z7577,Z1469,Z1469⟩,Z2541,Z3595⟩,⟨⟨Z704,Z6791,Z704,Z704⟩,⟨Z1819,(R (R Z7749 u44 44) u108 108),Z1819,Z1819⟩,(R u56 (R u24 Z2872 24) 56),Z3868⟩,⟨⟨(R u24 Z977 24),(R Z7031 u116 116),(R u24 Z977 24),(R u24 Z977 24)⟩,(R Z2081 u120 120),(R (R Z3121 u108 108) u116 116),Z5176⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5248,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z985,(R Z7042 u82 82),Z985,Z985⟩,(R Z2108 u33 33),(R u63 Z3128 63)⟩,⟨⟨(R u65 Z232 65),(R (R (R (R Z5724 u32 32) u38 38) u96 96) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1277,(R (R Z7224 u82 82) u116 116),Z1277,Z1277⟩,Z2348,Z3321⟩,⟨⟨(R u65 Z447 65),Z6320,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1479,Z7590,Z1479,Z1479⟩,(R u49 Z2547 49),Z3633⟩,⟨⟨Z709,(R (R Z6834 u44 44) u108 108),Z709,Z709⟩,⟨Z1828,(R (R (R Z7760 u44 44) u108 108) u116 116),Z1828,Z1828⟩,Z2912,Z3880⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5283 u38 38) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1058,Z7096,Z1058,Z1058⟩,Z2141,Z3201⟩,⟨⟨Z294,(R (R Z5757 u38 38) u102 102),Z294,Z294⟩,⟨(R u26 Z1299 26),(R (R (R Z7252 u44 44) u82 82) u108 108),(R u26 Z1299 26),(R u26 Z1299 26)⟩,Z2381,Z3395⟩,⟨⟨(R Z510 u90 90),Z6540,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u26 Z1519 26),Z7641,(R u26 Z1519 26),(R u26 Z1519 26)⟩,(R u113 Z2635 113),Z3684⟩,⟨⟨(R u15 Z728 15),Z6867,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1871,(R (R Z7825 u44 44) u108 108),Z1871,Z1871⟩,Z2965,(R (R Z4827 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5385 u38 38) u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1090 24),(R (R Z7140 u44 44) u108 108),(R u24 Z1090 24),(R u24 Z1090 24)⟩,Z2172,Z3227⟩,⟨⟨(R u87 (R u79 Z343 79) 87),(R (R Z5813 u38 38) u102 102),(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨Z1364,(R (R (R (R Z7284 u44 44) u82 82) u108 108) u116 116),Z1364,Z1364⟩,(R u127 (R u79 Z2437 79) 127),Z3467⟩,⟨⟨(R u12 Z586 12),(R (R (R Z6680 u44 44) u108 108) u116 116),(R u12 Z586 12),(R u12 Z586 12)⟩,⟨(R Z1736 u33 33),(R (R Z7673 u44 44) u108 108),(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u113 Z2733 113),Z3756⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R Z6910 u82 82),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,Z2002,(R Z3014 u90 90),Z4885⟩⟩,⟨⟨⟨Z186,(R (R Z5659 u32 32) u96 96),Z186,Z186⟩,⟨(R u87 Z1167 87),(R Z7189 u82 82),(R u87 Z1167 87),(R u87 Z1167 87)⟩,Z2235,(R u127 Z3260 127)⟩,⟨⟨Z397,Z6123,Z397,Z397⟩,⟨(R u26 (R u12 Z1408 12) 26),Z7454,(R u26 (R u12 Z1408 12) 26),(R u26 (R u12 Z1408 12) 26)⟩,(R u49 Z2511 49),Z3546⟩,⟨⟨(R u79 Z658 79),(R Z6751 u82 82),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1789 u33 33),Z7717,(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R Z2804 u102 102),Z3828⟩,⟨⟨(R u87 Z949 87),Z6985,(R u87 Z949 87),(R u87 Z949 87)⟩,(R u56 Z2047 56),Z3068,(R (R Z5144 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5261 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1004,(R Z7046 u82 82),Z1004,Z1004⟩,Z2115,(R u127 Z3153 127)⟩,⟨⟨Z247,(R (R Z5728 u32 32) u96 96),Z247,Z247⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R (R Z7233 u44 44) u82 82) u108 108),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,Z2354,Z3326⟩,⟨⟨Z455,Z6412,Z455,Z455⟩,⟨Z1493,Z7616,Z1493,Z1493⟩,(R u49 Z2551 49),Z3641⟩,⟨⟨Z713,Z6841,Z713,Z713⟩,⟨Z1837,(R Z7767 u116 116),Z1837,Z1837⟩,(R u49 Z2929 49),Z3885⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z5364 u32 32) u38 38) u96 96) u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1074 u81 81),(R (R Z7102 u44 44) u108 108),(R Z1074 u81 81),(R Z1074 u81 81)⟩,Z2145,Z3211⟩,⟨⟨(R Z298 u102 102),Z5779,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u26 Z1303 26),(R Z7258 u82 82),(R u26 Z1303 26),(R u26 Z1303 26)⟩,Z2390,Z3437⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z6568,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨Z1546,(R (R Z7647 u44 44) u108 108),Z1546,Z1546⟩,(R u56 Z2664 56),Z3701⟩,⟨⟨(R u79 Z742 79),Z6883,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1894 u33 33) u38 38),(R (R Z7833 u44 44) u108 108),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,(R u26 Z2980 26),(R (R Z4852 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R (R Z5599 u32 32) u38 38) u96 96) u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1094,Z7156,Z1094,Z1094⟩,Z2182,(R u63 Z3237 63)⟩,⟨⟨(R u24 Z359 24),Z5848,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1376,(R (R Z7290 u82 82) u116 116),Z1376,Z1376⟩,Z2454,Z3495⟩,⟨⟨(R (R u12 Z591 12) u44 44),(R Z6714 u82 82),(R (R u12 Z591 12) u44 44),(R (R u12 Z591 12) u44 44)⟩,⟨(R (R Z1759 u97 97) u102 102),(R (R Z7681 u44 44) u108 108),(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,(R u113 Z2744 113),Z3761⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R Z6916 u82 82),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,Z2010,(R u63 Z3024 63),Z4900⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z5709 u32 32) u96 96),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R Z7197 u44 44) u82 82) u108 108),(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,(R Z2240 u108 108),(R u63 (R u56 Z3266 56) 63)⟩,⟨⟨(R Z403 u88 88),(R Z6184 u82 82),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z7480 u44 44) u108 108) u116 116),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,(R u113 Z2525 113),Z3572⟩,⟨⟨Z671,(R (R Z6761 u82 82) u116 116),Z671,Z671⟩,⟨Z1800,(R (R Z7726 u44 44) u108 108),Z1800,Z1800⟩,(R u127 Z2846 127),Z3847⟩,⟨⟨(R u87 Z961 87),(R Z7006 u116 116),(R u87 Z961 87),(R u87 Z961 87)⟩,Z2063,(R Z3094 u44 44),(R (R Z5158 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5266 u32 32) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1021 u88 88) u116 116),(R (R Z7050 u82 82) u116 116),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,Z2125,(R u127 Z3164 127)⟩,⟨⟨(R Z272 u38 38),(R (R Z5739 u32 32) u96 96),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u26 Z1290 26),(R Z7239 u82 82),(R u26 Z1290 26),(R u26 Z1290 26)⟩,Z2361,Z3351⟩,⟨⟨(R u26 (R u12 Z473 12) 26),Z6464,(R u26 (R u12 Z473 12) 26),(R u26 (R u12 Z473 12) 26)⟩,⟨(R Z1497 u95 95),(R (R Z7626 u44 44) u108 108),(R Z1497 u95 95),(R Z1497 u95 95)⟩,(R (R Z2593 u82 82) u116 116),Z3652⟩,⟨⟨Z717,Z6849,Z717,Z717⟩,⟨Z1848,Z7780,Z1848,Z1848⟩,(R u113 Z2946 113),Z4761⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z5368 u32 32) u96 96),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u24 Z1079 24),(R (R Z7113 u44 44) u108 108),(R u24 Z1079 24),(R u24 Z1079 24)⟩,Z2155,Z3218⟩,⟨⟨(R u15 Z315 15),(R (R Z5798 u38 38) u102 102),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u26 Z1307 26),(R (R (R Z7267 u44 44) u82 82) u108 108),(R u26 Z1307 26),(R u26 Z1307 26)⟩,Z2397,Z3452⟩,⟨⟨(R u79 Z550 79),(R (R Z6612 u44 44) u108 108),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1550 u96 96),(R Z7657 u116 116),(R Z1550 u96 96),(R Z1550 u96 96)⟩,Z2700,Z3716⟩,⟨⟨(R u79 Z747 79),(R (R Z6896 u44 44) u108 108),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1919 u97 97) u102 102),(R (R (R Z7846 u44 44) u108 108) u116 116),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,Z2992,(R (R Z4858 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z5606 u32 32) u96 96),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1111,(R (R (R Z7164 u44 44) u108 108) u116 116),Z1111,Z1111⟩,(R Z2186 u108 108),(R u127 Z3249 127)⟩,⟨⟨(R u24 Z372 24),(R (R Z5934 u44 44) u108 108),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R Z1390 u95 95),Z7343,(R Z1390 u95 95),(R Z1390 u95 95)⟩,Z2478,Z3506⟩,⟨⟨(R u15 Z634 15),Z6729,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1763 u97 97) u102 102),(R (R Z7692 u44 44) u108 108),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,(R u56 Z2768 56),Z3765⟩,⟨⟨(R u79 Z793 79),Z6939,(R u79 Z793 79),(R u79 Z793 79)⟩,Z2028,(R u127 Z3049 127),(R (R Z5077 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5715 u32 32) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u56 (R u24 Z1195 24) 56),(R Z7215 u82 82),(R u56 (R u24 Z1195 24) 56),(R u56 (R u24 Z1195 24) 56)⟩,Z2326,(R u63 (R u56 Z3272 56) 63)⟩,⟨⟨(R u1 Z421 1),(R Z6212 u82 82),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z7567,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,(R u113 Z2531 113),Z3589⟩,⟨⟨Z694,Z6777,Z694,Z694⟩,⟨(R Z1815 u97 97),Z7734,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u127 (R u87 Z2852 87) 127),Z3861⟩,⟨⟨Z974,(R (R (R Z7028 u44 44) u108 108) u116 116),Z974,Z974⟩,(R Z2078 u102 102),(R (R Z3118 u108 108) u116 116),(R (R Z5163 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5276,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1048 u17 17),Z7069,(R Z1048 u17 17),(R Z1048 u17 17)⟩,(R Z2133 u97 97),Z3177⟩,⟨⟨Z284,(R (R Z5748 u32 32) u96 96),Z284,Z284⟩,⟨(R u26 Z1295 26),(R (R Z7245 u82 82) u116 116),(R u26 Z1295 26),(R u26 Z1295 26)⟩,Z2375,Z3372⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z6512,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u26 Z1507 26),Z7636,(R u26 Z1507 26),(R u26 Z1507 26)⟩,(R u49 Z2610 49),Z3666⟩,⟨⟨Z721,(R Z6860 u116 116),Z721,Z721⟩,⟨(R Z1866 u108 108),(R Z7815 u116 116),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u113 Z2955 113),Z4774⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5373 u38 38) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1086,Z7130,Z1086,Z1086⟩,Z2168,Z3223⟩,⟨⟨(R u87 (R u79 Z334 79) 87),(R (R Z5807 u38 38) u102 102),(R u87 (R u79 Z334 79) 87),(R u87 (R u79 Z334 79) 87)⟩,⟨(R u26 Z1312 26),(R Z7276 u82 82),(R u26 Z1312 26),(R u26 Z1312 26)⟩,(R u63 (R u15 Z2411 15) 63),Z3460⟩,⟨⟨(R u79 Z557 79),(R (R Z6636 u44 44) u108 108),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1712,Z7669,Z1712,Z1712⟩,(R u49 Z2719 49),Z3733⟩,⟨⟨(R u79 Z753 79),(R Z6904 u82 82),(R u79 Z753 79),(R u79 Z753 79)⟩,Z1977,Z3003,(R (R Z4872 u38 38) u102 102)⟩⟩,⟨⟨⟨Z177,(R (R Z5653 u32 32) u96 96),Z177,Z177⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z7171 u116 116),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,(R Z2214 u44 44),(R u127 Z3254 127)⟩,⟨⟨Z386,(R Z6036 u82 82),Z386,Z386⟩,⟨(R u26 (R u12 Z1397 12) 26),(R (R Z7429 u44 44) u108 108),(R u26 (R u12 Z1397 12) 26),(R u26 (R u12 Z1397 12) 26)⟩,(R Z2503 u108 108),Z3524⟩,⟨⟨(R u79 Z647 79),(R Z6745 u116 116),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1772,Z7698,Z1772,Z1772⟩,(R (R Z2800 u102 102) u120 120),Z3799⟩,⟨⟨(R (R Z939 u17 17) u23 23),Z6969,(R (R Z939 u17 17) u23 23),(R (R Z939 u17 17) u23 23)⟩,(R u56 Z2036 56),(R u127 Z3057 127),(R (R (R (R Z5139 u32 32) u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R (R Z5719 u32 32) u38 38) u96 96) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1235,(R Z7219 u82 82),Z1235,Z1235⟩,Z2342,(R (R Z3316 u96 96) u120 120)⟩,⟨⟨(R u65 Z437 65),Z6264,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1470,Z7581,Z1470,Z1470⟩,(R u49 Z2542 49),Z3596⟩,⟨⟨Z705,Z6817,Z705,Z705⟩,⟨Z1821,(R Z7751 u116 116),Z1821,Z1821⟩,(R u56 (R u24 Z2875 24) 56),Z3873⟩,⟨⟨Z980,(R Z7034 u116 116),Z980,Z980⟩,(R (R Z2082 u102 102) u120 120),(R (R Z3122 u108 108) u116 116),(R (R Z5197 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5258 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z986,(R Z7043 u82 82),Z986,Z986⟩,Z2110,(R u63 Z3140 63)⟩,⟨⟨(R u65 Z237 65),(R (R Z5725 u32 32) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1280,(R Z7226 u82 82),Z1280,Z1280⟩,Z2349,Z3322⟩,⟨⟨(R u65 Z449 65),(R (R Z6332 u44 44) u108 108),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1481,(R (R Z7592 u44 44) u108 108),Z1481,Z1481⟩,(R u49 Z2548 49),Z3635⟩,⟨⟨Z710,Z6835,Z710,Z710⟩,⟨Z1830,(R (R Z7761 u44 44) u108 108),Z1830,Z1830⟩,(R u49 Z2920 49),Z3881⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5341 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1063 87),Z7097,(R u87 Z1063 87),(R u87 Z1063 87)⟩,Z2142,Z3203⟩,⟨⟨(R Z295 u102 102),(R (R Z5759 u38 38) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u26 Z1300 26),(R Z7253 u82 82),(R u26 Z1300 26),(R u26 Z1300 26)⟩,Z2384,Z3432⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z6548,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1534,Z7642,Z1534,Z1534⟩,(R u113 Z2636 113),Z3686⟩,⟨⟨(R u15 Z731 15),(R (R (R Z6875 u44 44) u108 108) u116 116),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1891,(R (R Z7826 u44 44) u108 108),Z1891,Z1891⟩,(R u26 Z2969 26),(R (R Z4849 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5386 u38 38) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1091 24),Z7144,(R u24 Z1091 24),(R u24 Z1091 24)⟩,Z2179,Z3228⟩,⟨⟨(R u87 (R u79 Z346 79) 87),(R (R Z5816 u38 38) u102 102),(R u87 (R u79 Z346 79) 87),(R u87 (R u79 Z346 79) 87)⟩,⟨Z1366,(R (R (R Z7285 u44 44) u82 82) u108 108),Z1366,Z1366⟩,(R u127 (R u79 Z2443 79) 127),Z3488⟩,⟨⟨(R (R u12 Z588 12) u44 44),(R (R Z6684 u44 44) u108 108),(R (R u12 Z588 12) u44 44),(R (R u12 Z588 12) u44 44)⟩,⟨(R (R Z1737 u33 33) u38 38),(R (R Z7678 u44 44) u108 108),(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,(R u113 Z2738 113),Z3758⟩,⟨⟨(R u15 Z760 15),(R (R (R Z6912 u44 44) u82 82) u108 108),(R u15 Z760 15),(R u15 Z760 15)⟩,Z2004,(R Z3015 u90 90),Z4888⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z5661 u32 32) u96 96),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u87 Z1168 87),(R Z7190 u82 82),(R u87 Z1168 87),(R u87 Z1168 87)⟩,(R Z2236 u108 108),(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨(R Z400 u88 88),(R (R Z6152 u44 44) u108 108),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 (R u12 Z1410 12) 26),Z7459,(R u26 (R u12 Z1410 12) 26),(R u26 (R u12 Z1410 12) 26)⟩,(R u49 Z2515 49),Z3547⟩,⟨⟨(R u79 Z659 79),(R Z6753 u82 82),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1796,(R (R Z7723 u44 44) u108 108),Z1796,Z1796⟩,(R (R Z2805 u102 102) u120 120),Z3829⟩,⟨⟨(R u87 Z950 87),(R (R Z6987 u44 44) u108 108),(R u87 Z950 87),(R u87 Z950 87)⟩,(R u56 Z2049 56),Z3071,(R (R Z5146 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5262 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z7047 u82 82),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,Z2116,(R u127 Z3154 127)⟩,⟨⟨Z268,(R (R Z5730 u32 32) u96 96),Z268,Z268⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z7236 u82 82),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,Z2355,Z3327⟩,⟨⟨Z459,Z6420,Z459,Z459⟩,⟨(R Z1494 u95 95),Z7617,(R Z1494 u95 95),(R Z1494 u95 95)⟩,(R u113 Z2572 113),Z3642⟩,⟨⟨Z714,(R (R Z6843 u44 44) u108 108),Z714,Z714⟩,⟨(R Z1843 u44 44),Z7774,(R Z1843 u44 44),(R Z1843 u44 44)⟩,(R u49 Z2932 49),Z3886⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5365 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1076,(R Z7104 u116 116),Z1076,Z1076⟩,Z2146,Z3212⟩,⟨⟨(R Z299 u102 102),(R (R Z5791 u38 38) u102 102),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u26 Z1304 26),(R (R (R Z7260 u44 44) u82 82) u108 108),(R u26 Z1304 26),(R u26 Z1304 26)⟩,Z2393,Z3439⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z6572,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z7649 u116 116),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,(R u56 Z2665 56),Z3703⟩,⟨⟨(R u79 Z743 79),(R Z6884 u82 82),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1896 u33 33) u38 38),(R (R Z7836 u44 44) u108 108),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,(R u26 Z2981 26),(R (R Z4853 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5600 u32 32) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1095,Z7157,Z1095,Z1095⟩,(R Z2183 u108 108),(R u63 Z3239 63)⟩,⟨⟨(R u24 Z365 24),Z5852,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1381,(R (R Z7291 u82 82) u116 116),Z1381,Z1381⟩,(R Z2475 u44 44),Z3496⟩,⟨⟨Z618,Z6720,Z618,Z618⟩,⟨(R (R Z1760 u97 97) u102 102),(R Z7685 u116 116),(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,(R u113 Z2745 113),Z3762⟩,⟨⟨(R u15 Z767 15),(R Z6929 u116 116),(R u15 Z767 15),(R u15 Z767 15)⟩,Z2024,(R u63 Z3025 63),(R (R Z5062 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z192 u76 76),(R (R Z5710 u32 32) u96 96),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R Z7199 u82 82) u116 116),(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,Z2241,(R u63 Z3267 63)⟩,⟨⟨(R Z404 u88 88),(R Z6192 u82 82),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z7481 u44 44) u108 108),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,(R u113 Z2526 113),Z3574⟩,⟨⟨Z689,(R Z6762 u82 82),Z689,Z689⟩,⟨(R Z1812 u97 97),(R Z7727 u116 116),(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R u127 (R u87 Z2847 87) 127),Z3854⟩,⟨⟨(R Z967 u81 81),Z7007,(R Z967 u81 81),(R Z967 u81 81)⟩,Z2065,(R Z3096 u44 44),(R (R Z5159 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5267 u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R Z7051 u82 82),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,Z2128,(R u127 Z3165 127)⟩,⟨⟨Z275,(R (R Z5741 u32 32) u96 96),Z275,Z275⟩,⟨(R u26 Z1292 26),(R Z7241 u82 82),(R u26 Z1292 26),(R u26 Z1292 26)⟩,Z2364,Z3352⟩,⟨⟨(R u26 (R u12 Z475 12) 26),Z6472,(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨(R Z1499 u95 95),Z7629,(R Z1499 u95 95),(R Z1499 u95 95)⟩,Z2594,Z3654⟩,⟨⟨Z718,(R (R Z6851 u44 44) u108 108),Z718,Z718⟩,⟨Z1851,(R (R (R Z7788 u44 44) u108 108) u116 116),Z1851,Z1851⟩,(R u113 Z2947 113),Z4764⟩⟩,⟨⟨⟨Z88,(R (R Z5369 u32 32) u96 96),Z88,Z88⟩,⟨(R u24 Z1080 24),Z7121,(R u24 Z1080 24),(R u24 Z1080 24)⟩,Z2156,Z3220⟩,⟨⟨(R u15 Z318 15),(R (R Z5800 u38 38) u102 102),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u26 Z1308 26),(R Z7271 u82 82),(R u26 Z1308 26),(R u26 Z1308 26)⟩,(R Z2398 u102 102),Z3454⟩,⟨⟨(R u79 Z551 79),Z6616,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z7662 u44 44) u108 108),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,(R u49 Z2706 49),Z3719⟩,⟨⟨(R u79 Z748 79),(R Z6898 u116 116),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1920 u97 97) u102 102),(R (R (R Z7847 u44 44) u108 108) u116 116),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,Z2994,(R (R Z4859 u38 38) u102 102)⟩⟩,⟨⟨⟨Z164,(R (R Z5620 u38 38) u102 102),Z164,Z164⟩,⟨Z1112,(R (R Z7165 u44 44) u108 108),Z1112,Z1112⟩,Z2187,(R u127 Z3250 127)⟩,⟨⟨Z375,Z5959,Z375,Z375⟩,⟨(R Z1392 u95 95),(R (R Z7378 u44 44) u108 108),(R Z1392 u95 95),(R Z1392 u95 95)⟩,(R Z2479 u44 44),Z3517⟩,⟨⟨Z643,(R Z6731 u82 82),Z643,Z643⟩,⟨Z1765,Z7693,Z1765,Z1765⟩,(R Z2778 u38 38),Z3769⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z6944,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,Z2029,(R u127 Z3050 127),(R (R Z5118 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5716 u32 32) u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u56 (R u24 Z1198 24) 56),(R Z7216 u82 82),(R u56 (R u24 Z1198 24) 56),(R u56 (R u24 Z1198 24) 56)⟩,Z2328,(R u127 Z3291 127)⟩,⟨⟨(R u1 Z424 1),(R (R (R Z6216 u44 44) u82 82) u108 108),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1447,Z7571,Z1447,Z1447⟩,(R u113 Z2534 113),Z3591⟩,⟨⟨Z702,(R (R Z6788 u44 44) u108 108),Z702,Z702⟩,⟨(R Z1817 u97 97),(R (R Z7736 u44 44) u108 108),(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u56 (R u24 Z2866 24) 56),Z3863⟩,⟨⟨(R u24 Z975 24),(R (R Z7029 u44 44) u108 108),(R u24 Z975 24),(R u24 Z975 24)⟩,(R (R Z2079 u102 102) u120 120),(R Z3119 u116 116),(R (R Z5164 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5278 u38 38) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z1051 87),Z7075,(R u87 Z1051 87),(R u87 Z1051 87)⟩,(R Z2134 u97 97),Z3194⟩,⟨⟨Z285,(R (R Z5749 u32 32) u96 96),Z285,Z285⟩,⟨(R u26 Z1296 26),(R Z7247 u82 82),(R u26 Z1296 26),(R u26 Z1296 26)⟩,Z2377,Z3375⟩,⟨⟨(R Z507 u76 76),(R (R Z6516 u44 44) u108 108),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1510,(R (R Z7638 u44 44) u108 108),Z1510,Z1510⟩,(R u113 Z2632 113),Z3668⟩,⟨⟨Z722,Z6861,Z722,Z722⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z7820 u116 116),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,(R u113 Z2956 113),(R (R Z4775 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5374,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1087 24),(R (R Z7132 u44 44) u108 108),(R u24 Z1087 24),(R u24 Z1087 24)⟩,Z2169,Z3224⟩,⟨⟨(R u79 Z335 79),(R (R Z5809 u38 38) u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1314 26),(R Z7277 u82 82),(R u26 Z1314 26),(R u26 Z1314 26)⟩,(R u63 (R u15 Z2417 15) 63),Z3462⟩,⟨⟨(R Z562 u76 76),(R (R Z6656 u44 44) u108 108),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1733 u33 33) u38 38),(R Z7670 u116 116),(R (R Z1733 u33 33) u38 38),(R (R Z1733 u33 33) u38 38)⟩,(R u113 Z2727 113),Z3735⟩,⟨⟨(R u79 Z755 79),(R Z6905 u82 82),(R u79 Z755 79),(R u79 Z755 79)⟩,Z1978,Z3005,Z4876⟩⟩,⟨⟨⟨Z179,(R (R (R (R Z5654 u32 32) u38 38) u96 96) u102 102),Z179,Z179⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z7177 u82 82),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,Z2229,(R u127 Z3255 127)⟩,⟨⟨Z390,Z6052,Z390,Z390⟩,⟨(R u26 Z1398 26),(R (R Z7439 u44 44) u108 108),(R u26 Z1398 26),(R u26 Z1398 26)⟩,Z2504,Z3525⟩,⟨⟨(R u79 Z648 79),Z6747,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1782,(R Z7702 u116 116),Z1782,Z1782⟩,(R Z2801 u120 120),Z3810⟩,⟨⟨(R (R Z940 u17 17) u23 23),(R (R Z6977 u44 44) u108 108),(R (R Z940 u17 17) u23 23),(R (R Z940 u17 17) u23 23)⟩,(R u56 Z2038 56),(R u127 Z3061 127),(R (R Z5140 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R (R (R Z5720 u32 32) u38 38) u96 96) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1236 26),(R Z7220 u82 82),(R u26 Z1236 26),(R u26 Z1236 26)⟩,Z2344,Z3317⟩,⟨⟨(R u65 Z440 65),Z6272,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1471,(R (R Z7583 u44 44) u108 108),Z1471,Z1471⟩,(R u49 Z2543 49),Z3613⟩,⟨⟨Z706,(R (R Z6824 u44 44) u108 108),Z706,Z706⟩,⟨Z1822,Z7753,Z1822,Z1822⟩,(R u56 (R u24 Z2877 24) 56),Z3874⟩,⟨⟨(R u24 Z981 24),Z7036,(R u24 Z981 24),(R u24 Z981 24)⟩,Z2083,(R (R Z3123 u108 108) u116 116),Z5198⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21173 ok21173)
