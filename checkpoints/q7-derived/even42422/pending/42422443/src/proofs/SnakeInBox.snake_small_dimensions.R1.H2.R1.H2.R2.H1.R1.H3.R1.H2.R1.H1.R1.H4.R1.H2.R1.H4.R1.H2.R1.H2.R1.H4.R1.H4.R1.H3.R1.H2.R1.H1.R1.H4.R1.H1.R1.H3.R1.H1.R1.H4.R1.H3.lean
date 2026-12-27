import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s36588 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227973) (lf 909817289648668680) (lf 57349)) (node (lf 10805813401) (lf 981902379597906006) (lf 9002812842170206535722) (lf 10805813401)) (node (lf 680003) (lf 1080956277062533160) (lf 680003) (lf 680003)) (node (lf 7584211023) (lf 122604942622732) (lf 7584211023) (lf 7584211023))) (node (node (lf 80396297311661228071944203) (lf 3482023) (lf 7453151215494289850380) (lf 80396297311661228071944203)) (node (lf 101166412513444) (lf 1080943082922688528) (lf 909828284765208632) (lf 101166412513444)) (node (lf 102158438020455122562727954) (lf 9150593961442522431532) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7986667575) (lf 1099000915631702052) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013756563) (lf 1135014318682636312) (lf 7453223277486374420500) (lf 12013756563)) (node (lf 3020234769) (lf 1080947480969199640) (lf 990902974870536262) (lf 3020234769)) (node (lf 9224371956382669815962) (lf 1116994970223018042) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007735) (lf 1004423675531460664) (lf 1007735) (lf 1007735))) (node (node (lf 10537361547) (lf 1135014320024813612) (lf 1098959680724369428) (lf 10537361547)) (node (lf 66524816023607) (lf 927827290380304412) (lf 66524816023607) (lf 66524816023607)) (node (lf 1892547) (lf 105015708942344) (lf 1892547) (lf 1892547)) (node (lf 3375389) (lf 134148203995206) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1204359) (lf 3162451) (lf 97861098684424) (lf 1204359)) (node (lf 10773348923201055662114) (lf 6198790635077291409424) (lf 93465736675370) (lf 10773348923201055662114)) (node (lf 7181262859) (lf 94563637510188) (lf 7181262859) (lf 7181262859)) (node (lf 13577380161132323242088) (lf 81370236354580) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 80999653353768227677749252) (lf 3391869) (lf 765688906493804556) (lf 80999653353768227677749252)) (node (lf 1053944578930204834) (lf 1116971880478670864) (lf 101162318364728) (lf 1053944578930204834)) (node (lf 51132995510293) (lf 1135009369000722478) (lf 51132995510293) (lf 51132995510293)) (node (lf 13872528070710259515448) (lf 860285396771553322) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10268876947) (lf 1116999920441557020) (lf 801722102096216084) (lf 10268876947)) (node (lf 12550856883) (lf 1116976278525181976) (lf 9003002010946742485066) (lf 12550856883)) (node (lf 6510321693) (lf 1080983764853276736) (lf 6510321693) (lf 6510321693)) (node (lf 2023615) (lf 120959097602108) (lf 2023615) (lf 2023615))) (node (node (lf 85837127537679366701088780) (lf 138551552344110) (lf 909817289648865316) (lf 85837127537679366701088780)) (node (lf 12416524441) (lf 9150593952646429409308) (lf 12416524441) (lf 12416524441)) (node (lf 7315693605) (lf 122609640030216) (lf 7315693605) (lf 7315693605)) (node (lf 3326245) (lf 990907373118521426) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483200005) (lf 3490139) (lf 4698112008) (lf 2483200005)) (node (lf 100616656707719) (lf 756683905322778640) (lf 97863514685490) (lf 100616656707719)) (node (lf 7315628101) (lf 837764092986343468) (lf 7315628101) (lf 7315628101)) (node (lf 16577880243) (lf 81371108990996) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301739535) (lf 878287698908119056) (lf 76970377838604) (lf 5301739535)) (node (lf 7315234853) (lf 6862891440528599253016) (lf 1098989367538040892) (lf 7315234853)) (node (lf 1843415) (lf 1080981565829988398) (lf 1843415) (lf 1843415)) (node (lf 16980599027) (lf 105015306321970) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429659287) (lf 1134999473396146216) (lf 81368424349716) (lf 14429659287)) (node (lf 16443187349) (lf 8855193845887406506012) (lf 16443187349) (lf 16443187349)) (node (lf 1826911) (lf 1080987063388209236) (lf 1826911) (lf 1826911)) (node (lf 17249050865) (lf 115461539381316) (lf 17249050865) (lf 17249050865))) (node (node (lf 990879889489035404) (lf 1080966176089964602) (lf 8117513238520078680100) (lf 990879889489035404)) (node (lf 138001260044443) (lf 837761893560336424) (lf 138001260044443) (lf 138001260044443)) (node (lf 66528037642343) (lf 860277698176778252) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162419) (lf 1098999263142862940) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13745036271621) (lf 3309923) (lf 111057654333448) (lf 13745036271621)) (node (lf 7046766631) (lf 7600833256674315042832) (lf 9002920932959310135346) (lf 7046766631)) (node (lf 1695889) (lf 927836086876094508) (lf 1695889) (lf 1695889)) (node (lf 13724936103172250566740) (lf 122606552924196) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10035172900632860393480) (lf 1080953530431176720) (lf 7748542315054057996300) (lf 10035172900632860393480)) (node (lf 3154436111) (lf 774702701878804504) (lf 134148203790404) (lf 3154436111)) (node (lf 104575551798932480008470554) (lf 1135007169977516086) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 68727329235005) (lf 97863783407666) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10268893333) (lf 107213927120940) (lf 990873288056553492) (lf 10268893333)) (node (lf 93696104730989123407757334) (lf 85767544487964) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 17248821469) (lf 12818571332) (lf 17248821469) (lf 17248821469)) (node (lf 3293449) (lf 134155384815684) (lf 3293449) (lf 3293449))) (node (node (lf 1237135) (lf 136352529055808) (lf 91264028999718) (lf 1237135)) (node (lf 11658630518499585654812) (lf 837761893963087912) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 16040943787) (lf 105012756267020) (lf 16040943787) (lf 16040943787)) (node (lf 3506491) (lf 76972793364488) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 155655) (lf 3162439) (lf 828753594659684360) (lf 155655)) (node (lf 15100813457) (lf 1135024766928781398) (lf 8117396148228301717546) (lf 15100813457)) (node (lf 5704818693) (lf 8265123222106065813544) (lf 5704818693) (lf 5704818693)) (node (lf 110620845065368920025317422) (lf 738671709124853780) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 13624254603) (lf 3309941) (lf 666609717912698892) (lf 13624254603)) (node (lf 12349415588) (lf 8264961079325340647440) (lf 101162318069816) (lf 12349415588)) (node (lf 1089990970954113218) (lf 9298276000423524368428) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577880247) (lf 105014501015590) (lf 16577880247) (lf 16577880247))) (node (node (lf 1220629) (lf 878296495806578716) (lf 747678906030800916) (lf 1220629)) (node (lf 7583670289) (lf 819738700702728216) (lf 115455700910150) (lf 7583670289)) (node (lf 68725987057755) (lf 9298167921729048674362) (lf 68725987057755) (lf 68725987057755)) (node (lf 115457138689183988937637950) (lf 101162318291000) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698111123) (lf 10939269166) (lf 747687705076613156) (lf 14698111123)) (node (lf 35737953443865) (lf 1116978477548437532) (lf 35737953443865) (lf 35737953443865)) (node (lf 1925283) (lf 6375833608) (lf 1925283) (lf 1925283)) (node (lf 3522845) (lf 990902975072010314) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335435) (lf 3375445) (lf 97863514603528) (lf 1335435)) (node (lf 11611218085) (lf 8264825971336519286800) (lf 909820590465564714) (lf 11611218085)) (node (lf 129207314768011) (lf 1080958476085477420) (lf 129207314768011) (lf 129207314768011)) (node (lf 8255348851) (lf 122605479182356) (lf 8255348851) (lf 8255348851))) (node (node (lf 86321394720901) (lf 3539325) (lf 9002776796880513089548) (lf 86321394720901)) (node (lf 1417261) (lf 1080943082922999824) (lf 115454224400444) (lf 1417261)) (node (lf 12544200348022960848916) (lf 119852807749678) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16712130805) (lf 122606955561002) (lf 16712130805) (lf 16712130805))) (node (node (lf 10268876933) (lf 107213658374184) (lf 801722104512135188) (lf 10268876933)) (node (lf 16308986035) (lf 1134990677303263256) (lf 990907373722501202) (lf 16308986035)) (node (lf 68725718556701) (lf 1135030259721961536) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105473) (lf 7248273468) (lf 2105473) (lf 2105473))) (node (node (lf 85837127663781805736230924) (lf 107214598209590) (lf 90164651655204) (lf 85837127663781805736230924)) (node (lf 1531963) (lf 9298275991627431346204) (lf 1531963) (lf 1531963)) (node (lf 16443547813) (lf 12818645000) (lf 16443547813) (lf 16443547813)) (node (lf 3309863) (lf 115461539594322) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074117765) (lf 3318163) (lf 7248248840) (lf 11074117765)) (node (lf 819747502366670982) (lf 7600815242275805528080) (lf 909824986230325298) (lf 819747502366670982)) (node (lf 1495245658788495372) (lf 8264979109117012951084) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 9224480056519836713138) (lf 860278799299035172) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5301723143) (lf 878296495001272336) (lf 76972793757708) (lf 5301723143)) (node (lf 33538124849165) (lf 9297861658262689251352) (lf 1098993765584617532) (lf 33538124849165)) (node (lf 1761433) (lf 1117015860944044078) (lf 1761433) (lf 1761433)) (node (lf 16846315739) (lf 122607492431922) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429642887) (lf 819749693805658147) (lf 81370840268820) (lf 14429642887)) (node (lf 134152768077972) (lf 6715389547731715719196) (lf 134152768077972) (lf 134152768077972)) (node (lf 778319) (lf 8265123247394833252438) (lf 778319) (lf 778319)) (node (lf 1157563659344281824) (lf 120952655151172) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 221207) (lf 113260637044800) (lf 9003001990056021557284) (lf 221207)) (node (lf 1126004372998013082) (lf 1008898681950552104) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 13282196226605860044900) (lf 765688908842614796) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309875) (lf 14966161512) (lf 3309875) (lf 3309875)))) (node (node (node (lf 9740061023700435124228) (lf 3228009) (lf 115455700910088) (lf 9740061023700435124228)) (node (lf 3825541157) (lf 8264916043329066860560) (lf 990889781536456754) (lf 3825541157)) (node (lf 1974497) (lf 963864884029325356) (lf 1974497) (lf 1974497)) (node (lf 139104933028069) (lf 945860936114782244) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1204243) (lf 878287699444989976) (lf 9002920912068589207564) (lf 1204243)) (node (lf 91277957943849737030778894) (lf 7600833261072361553944) (lf 111057922768964) (lf 91277957943849737030778894)) (node (lf 121510733439179) (lf 9150593966940080570422) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672121417788) (lf 122607895019576) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12416458905) (lf 1008900880973791267) (lf 909808495569223700) (lf 12416458905)) (node (lf 135802102669479) (lf 1134992876326207516) (lf 135802102669479) (lf 135802102669479)) (node (lf 942181) (lf 76972189384712) (lf 942181) (lf 942181)) (node (lf 3244301) (lf 115461539381318) (lf 3244301) (lf 3244301))) (node (node (lf 1826959) (lf 963883583041880142) (lf 909818389160558630) (lf 1826959)) (node (lf 532543) (lf 9150422822457658785832) (lf 532543) (lf 532543)) (node (lf 1126030764498567338) (lf 909804096918732812) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3277117) (lf 828743699054886920) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 548875) (lf 3342663) (lf 91266444738568) (lf 548875)) (node (lf 352291) (lf 1135026965952036954) (lf 93465468174378) (lf 352291)) (node (lf 12027736546106338197510) (lf 9298167911833444024360) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943823) (lf 765693306889125908) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624369291) (lf 3408249) (lf 7453223273088327909388) (lf 13624369291)) (node (lf 58827831894059) (lf 9150422809263519252496) (lf 8117477220718175928376) (lf 58827831894059)) (node (lf 8929206034056095482002) (lf 1080963973643681838) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9150697582724241866934) (lf 105014501097510) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 46730922074117) (lf 878304192388087836) (lf 765693305077186580) (lf 46730922074117)) (node (lf 7583834129) (lf 837753097870065688) (lf 7248609350) (lf 7583834129)) (node (lf 51133398294557) (lf 1080977167783411776) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105567) (lf 12818350140) (lf 2105567) (lf 2105567))) (node (node (lf 8043618171440365453450) (lf 117660831105070) (lf 9002812838871671652388) (lf 8043618171440365453450)) (node (lf 11511056563710617518104) (lf 981870486714220572) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 8929278100447367282850) (lf 14965833736) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473695) (lf 111057654505546) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1089541) (lf 3424599) (lf 101159633616904) (lf 1089541)) (node (lf 15369347237) (lf 6346382602065745772560) (lf 9003001993354556440618) (lf 15369347237)) (node (lf 1053962173196812426) (lf 819749694476828716) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8255332435) (lf 945860935041040404) (lf 8255332435) (lf 8255332435))) (node (node (lf 6346382602072256233604) (lf 3441023) (lf 801717706734059532) (lf 6346382602072256233604)) (node (lf 7315234859) (lf 9150566924451595370512) (lf 134148203774012) (lf 7315234859)) (node (lf 65426781003847) (lf 138546787123246) (lf 65426781003847) (lf 65426781003847)) (node (lf 17249018041) (lf 990896932791222314) (lf 17249018041) (lf 17249018041))) (node (node (lf 1677910035) (lf 107213658521640) (lf 828743699860488212) (lf 1677910035)) (node (lf 12416606373) (lf 9298239960631389061144) (lf 1098993765584830546) (lf 12416606373)) (node (lf 123709890977949) (lf 1008919572671791182) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658067521) (lf 134153237332028) (lf 8658067521) (lf 8658067521))) (node (node (lf 88521223348365) (lf 1080971125167358006) (lf 90166933356580) (lf 88521223348365)) (node (lf 33539064422427) (lf 7600833269868454576168) (lf 33539064422427) (lf 33539064422427)) (node (lf 7986815079) (lf 14966161416) (lf 7986815079) (lf 7986815079)) (node (lf 3260715) (lf 1098993765584724050) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1006706695) (lf 3473761) (lf 120952453627912) (lf 1006706695)) (node (lf 1035927981061849222) (lf 8264898028930557345808) (lf 97863783186482) (lf 1035927981061849222)) (node (lf 12322920488879339945998) (lf 927836086473326636) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 68727329415253) (lf 860288694903832612) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 13892722831) (lf 837759150552727568) (lf 909804095509397516) (lf 13892722831)) (node (lf 95119232770189) (lf 6862945483724127797272) (lf 7248609340) (lf 95119232770189)) (node (lf 136354475983000) (lf 1135043453861691438) (lf 136354475983000) (lf 136354475983000)) (node (lf 16846119099) (lf 1004413779524010034) (lf 16846119099) (lf 16846119099))) (node (node (lf 13745439023113) (lf 837764099630121004) (lf 909808493555908628) (lf 13745439023113)) (node (lf 1499191) (lf 774704903452196892) (lf 1499191) (lf 1499191)) (node (lf 1827023) (lf 9298239996915272777818) (lf 1827023) (lf 1827023)) (node (lf 3219847) (lf 6980100164) (lf 3219847) (lf 3219847))) (node (node (lf 1319063) (lf 117660831105088) (lf 765703200144965670) (lf 1319063)) (node (lf 68723839311931) (lf 6863008542915004121128) (lf 68723839311931) (lf 68723839311931)) (node (lf 13282196226605860044840) (lf 860288693293219852) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3473719) (lf 134148204101727) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1138699) (lf 3178861) (lf 1098999263142838280) (lf 1138699)) (node (lf 57728185999397) (lf 819734300642885648) (lf 1098976173398753330) (lf 57728185999397)) (node (lf 131956429406352) (lf 1116987273641623596) (lf 131956429406352) (lf 131956429406352)) (node (lf 1135043461982863588) (lf 1004423674189283364) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5570207763) (lf 107212584632344) (lf 990868890815528972) (lf 5570207763)) (node (lf 7583686701) (lf 8264916047727113371672) (lf 115455969345604) (lf 7583686701)) (node (lf 121510733373595) (lf 1008908577555349562) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153060609606975708) (lf 105015709057080) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1946378251) (lf 1080958476085461027) (lf 945837292588253204) (lf 1946378251)) (node (lf 7010591510958326464662) (lf 9150404801462079504412) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 106994141370981130044981282) (lf 122605478772744) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227925) (lf 120952655151174) (lf 3227925) (lf 3227925))) (node (node (lf 4362346525) (lf 1117005970372755534) (lf 909818391173873702) (lf 4362346525)) (node (lf 1564859) (lf 963862685005905960) (lf 1564859) (lf 1564859)) (node (lf 8389533805) (lf 990896930777956364) (lf 8389533805) (lf 8389533805)) (node (lf 3375425) (lf 945837291111350280) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204357) (lf 3359055) (lf 990885382684229640) (lf 1204357)) (node (lf 1400995) (lf 1117024662070427760) (lf 909820588183814186) (lf 1400995)) (node (lf 6107553867) (lf 819749693805674540) (lf 6107553867) (lf 6107553867)) (node (lf 62129856946281) (lf 828743701672427540) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1946296333) (lf 3539321) (lf 747674507984289804) (lf 1946296333)) (node (lf 90068884532266470469812234) (lf 963849490866372624) (lf 9002956965054864048184) (lf 90068884532266470469812234)) (node (lf 64327135158341) (lf 102260219002926) (lf 64327135158341) (lf 64327135158341)) (node (lf 70926621122665) (lf 105014501376038) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10182981044251920580612) (lf 107212853379100) (lf 8117333085738890510356) (lf 10182981044251920580612)) (node (lf 63225878470707) (lf 927825091357048856) (lf 945866979670638666) (lf 63225878470707)) (node (lf 6510321749) (lf 136347495596096) (lf 6510321749) (lf 6510321749)) (node (lf 2056415) (lf 111063492804668) (lf 2056415) (lf 2056415))) (node (node (lf 33537050976269) (lf 131954482479150) (lf 8117396144929766834212) (lf 33537050976269)) (node (lf 12416639129) (lf 8265123215508996046876) (lf 12416639129) (lf 12416639129)) (node (lf 7047258181) (lf 111063492804616) (lf 7047258181) (lf 7047258181)) (node (lf 3195173) (lf 122609103372362) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630585349) (lf 3359067) (lf 101162049536008) (lf 4630585349)) (node (lf 30239724199943) (lf 702640712344371216) (lf 9002839868166017318962) (lf 30239724199943)) (node (lf 5033730061) (lf 8264961094718503436332) (lf 5033730061) (lf 5033730061)) (node (lf 16846332147) (lf 1004423673115541524) (lf 16846332147) (lf 16846332147))) (node (node (lf 774704907278172292) (lf 107214597963811) (lf 7453313345080875483148) (lf 774704907278172292)) (node (lf 59927477723179) (lf 9298239956233342550032) (lf 945866977925742652) (lf 59927477723179)) (node (lf 16577650899) (lf 131948912214062) (lf 16577650899) (lf 16577650899)) (node (lf 8389615723) (lf 122606955888682) (lf 8389615723) (lf 8389615723))) (node (node (lf 5838921751) (lf 981891932425502760) (lf 8117396136133673811988) (lf 5838921751)) (node (lf 16443138213) (lf 756690503600504860) (lf 134148204101736) (lf 16443138213)) (node (lf 123160135155868) (lf 9298167932724164952142) (lf 123160135155868) (lf 123160135155868)) (node (lf 8657969249) (lf 14965850180) (lf 8657969249) (lf 8657969249))) (node (node (lf 720662262378037388) (lf 927848738104918074) (lf 7748542328248197529636) (lf 720662262378037388)) (node (lf 94905178124558541550600218) (lf 8855211866882985787432) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6912794663) (lf 134155384815624) (lf 6912794663) (lf 6912794663)) (node (lf 3457327) (lf 120959097733212) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208351879) (lf 3162467) (lf 115454224416776) (lf 11208351879)) (node (lf 22542605918217) (lf 774698303832293392) (lf 1098976173398474802) (lf 22542605918217)) (node (lf 16040714383) (lf 1008900880973955116) (lf 16040714383) (lf 16040714383)) (node (lf 13724936103172250681444) (lf 105014366863396) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1187857) (lf 107212048072720) (lf 76973062258700) (lf 1187857)) (node (lf 11611177100) (lf 8264898033328603856920) (lf 115454224416836) (lf 11611177100)) (node (lf 50033349713947) (lf 100061195796534) (lf 50033349713947) (lf 50033349713947)) (node (lf 70926889558125) (lf 990889780932476978) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10330428900450345598996) (lf 94562496806956) (lf 81371108769812) (lf 10330428900450345598996)) (node (lf 65424633258023) (lf 9150359765465805717532) (lf 65424633258023) (lf 65424633258023)) (node (lf 12987084341976450695200) (lf 105012756471820) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3178761) (lf 7248535620) (lf 3178761) (lf 3178761))) (node (node (lf 1269911) (lf 123158389325888) (lf 7453313359374526644262) (lf 1269911)) (node (lf 35738221912093) (lf 8264961092519480180776) (lf 35738221912093) (lf 35738221912093)) (node (lf 7315742795) (lf 76970377863180) (lf 7315742795) (lf 7315742795)) (node (lf 3277113) (lf 828739301008310280) (lf 3277113) (lf 3277113)))) (node (node (node (lf 5033287691) (lf 3211631) (lf 6567707499954620760076) (lf 5033287691)) (node (lf 7046766601) (lf 79170474721296) (lf 990893079265771576) (lf 7046766601)) (node (lf 63227757748243) (lf 9298122878036193493036) (lf 63227757748243) (lf 63227757748243)) (node (lf 8121147479) (lf 90167202013220) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013707411) (lf 927848735823216664) (lf 1098955282677858316) (lf 12013707411)) (node (lf 4362461201) (lf 837753097467314200) (lf 1098999263142838340) (lf 4362461201)) (node (lf 9224371956933029675210) (lf 8265069188806141919290) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105000128732) (lf 945860937456959544) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 3959644171) (lf 1116987276527599660) (lf 990873289130475540) (lf 3959644171)) (node (lf 9076653868811560468630) (lf 8264979100320919928860) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876163) (lf 105014500835336) (lf 1876163) (lf 1876163)) (node (lf 3375385) (lf 12818677830) (lf 3375385) (lf 3375385))) (node (node (lf 6509830169) (lf 123158389325908) (lf 1098969576329019430) (lf 6509830169)) (node (lf 1597507) (lf 1116985074618204200) (lf 1597507) (lf 1597507)) (node (lf 110016824881924623630630956) (lf 76972794044428) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3522881) (lf 747687700647411720) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 90117) (lf 3260741) (lf 990882084149297160) (lf 90117)) (node (lf 10805813393) (lf 1008923977362178134) (lf 828755793951522858) (lf 10805813393)) (node (lf 1663171) (lf 1116985074618368040) (lf 1663171) (lf 1663171)) (node (lf 7584210991) (lf 1098983321835044876) (lf 7584210991) (lf 7584210991))) (node (node (lf 9597722763) (lf 3178869) (lf 7748299120674179547148) (lf 9597722763)) (node (lf 11342758052) (lf 1116971880478523408) (lf 945857082321043512) (lf 11342758052)) (node (lf 102158438020456222074355730) (lf 9298167914032467279916) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130775) (lf 860280998456541222) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161240211) (lf 756690503801831452) (lf 7748371182666264117268) (lf 14161240211)) (node (lf 7583670313) (lf 1116976278525034520) (lf 111057654333510) (lf 7583670313)) (node (lf 1810525) (lf 1135009369000935482) (lf 1810525) (lf 1810525)) (node (lf 1007711) (lf 105015709335608) (lf 1007711) (lf 1007711))) (node (node (lf 12550643867) (lf 107214597963822) (lf 6789149506826970382372) (lf 12550643867)) (node (lf 31339772715033) (lf 85767544635420) (lf 31339772715033) (lf 31339772715033)) (node (lf 1892515) (lf 101161445556232) (lf 1892515) (lf 1892515)) (node (lf 3391773) (lf 134155384815686) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335431) (lf 3195219) (lf 909824986230177800) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 6346364587667236257808) (lf 1098971775351947306) (lf 88255274378863047984037892)) (node (lf 58829174300683) (lf 963864884029014060) (lf 58829174300683) (lf 58829174300683)) (node (lf 17181843694) (lf 122605479165972) (lf 17181843694) (lf 17181843694))) (node (node (lf 86321394720907) (lf 3416479) (lf 765688907030675468) (lf 86321394720907)) (node (lf 1053936882281627786) (lf 1134986279256588304) (lf 1098979471933636664) (lf 1053936882281627786)) (node (lf 64327672045589) (lf 113254932676654) (lf 64327672045589) (lf 64327672045589)) (node (lf 13872496543863466164280) (lf 860288695306485802) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10537312403) (lf 1135014318951071772) (lf 7453286327881157722132) (lf 10537312403)) (node (lf 12282388627) (lf 1134990677303099416) (lf 111057923014730) (lf 12282388627)) (node (lf 68725987057693) (lf 1135026961187029056) (lf 68725987057693) (lf 68725987057693)) (node (lf 1958111) (lf 120952655151164) (lf 1958111) (lf 1958111))) (node (node (lf 85837127663781805736280084) (lf 878304194132918326) (lf 990882084149493796) (lf 85837127663781805736280084)) (node (lf 16711622825) (lf 9298167905236374257692) (lf 16711622825) (lf 16711622825)) (node (lf 7852564549) (lf 120959097602056) (lf 7852564549) (lf 7852564549)) (node (lf 3162407) (lf 1004423677276291154) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630683653) (lf 3539291) (lf 111055640952840) (lf 4630683653)) (node (lf 127005875314855) (lf 6715371526736136437776) (lf 97863783120946) (lf 127005875314855)) (node (lf 6241689613) (lf 7600896322462261133356) (lf 6241689613) (lf 6241689613)) (node (lf 16846315731) (lf 122605479493652) (lf 16846315731) (lf 16846315731))) (node (node (lf 3154239499) (lf 756683904920084496) (lf 909804095509331980) (lf 3154239499)) (node (lf 4094009357) (lf 702645109048705048) (lf 990907372917112892) (lf 4094009357)) (node (lf 16711950551) (lf 1008926169741606958) (lf 16711950551) (lf 16711950551)) (node (lf 16980599019) (lf 122607492366386) (lf 16980599019) (lf 16980599019))) (node (node (lf 12282159251) (lf 1135014319756378152) (lf 81368558567444) (lf 12282159251)) (node (lf 16443023509) (lf 9150341751067296202780) (lf 16443023509) (lf 16443023509)) (node (lf 794719) (lf 1135030259721961556) (lf 794719) (lf 794719)) (node (lf 17249050849) (lf 115455096930372) (lf 17249050849) (lf 17249050849))) (node (node (lf 270363) (lf 1080971125435793466) (lf 9002956954059747770404) (lf 270363)) (node (lf 855786745484361882) (lf 92363272077352) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 62129454243881) (lf 1004392886252634124) (lf 62129454243881) (lf 62129454243881)) (node (lf 3195187) (lf 1099000919389798492) (lf 3195187) (lf 3195187)))) (node (node (node (lf 22541666230281) (lf 3342691) (lf 111057922768904) (lf 22541666230281)) (node (lf 31338833174537) (lf 774698306382430224) (lf 945853785262669874) (lf 31338833174537)) (node (lf 16175079631) (lf 8265069181109560524844) (lf 16175079631) (lf 16175079631)) (node (lf 139104933028083) (lf 909832139095752740) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9731956877) (lf 1080971122617221136) (lf 8117477196528920117260) (lf 9731956877)) (node (lf 25841409253391) (lf 6715389545532692463640) (lf 945866977925742660) (lf 25841409253391)) (node (lf 104576584825608357357961242) (lf 1116992771199762486) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68726792364093) (lf 122607492759602) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12416393367) (lf 963877534184423468) (lf 81371108786196) (lf 12416393367)) (node (lf 101717107957927) (lf 1008892084880785436) (lf 101717107957927) (lf 101717107957927)) (node (lf 2105569) (lf 14965850175) (lf 2105569) (lf 2105569)) (node (lf 3326217) (lf 111063492804678) (lf 3326217) (lf 3326217))) (node (node (lf 1564823) (lf 138549404860480) (lf 909818389160493094) (lf 1564823)) (node (lf 11658900736126696767532) (lf 837761895305265192) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 16846250187) (lf 76972189859852) (lf 16846250187) (lf 16846250187)) (node (lf 3522875) (lf 76973061799944) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 286727) (lf 3211591) (lf 91263491948552) (lf 286727)) (node (lf 1008894837687255184) (lf 1008926176385433690) (lf 828755797172748330) (lf 1008894837687255184)) (node (lf 11953940565910645915652) (lf 8855419032465845207080) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175194347) (lf 1004392886789505044) (lf 16175194347) (lf 16175194347))) (node (node (lf 11476787339) (lf 3342709) (lf 9002677717688710758412) (lf 11476787339)) (node (lf 1400875) (lf 8855256889685120040976) (lf 1098979471933341752) (lf 1400875)) (node (lf 981902380672499858) (lf 100059853537326) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577781975) (lf 105014501081126) (lf 16577781975) (lf 16577781975))) (node (node (lf 15944596496403) (lf 107212853067804) (lf 747678909252026388) (lf 15944596496403)) (node (lf 4362412049) (lf 8855256894083166552088) (lf 1098993765584617542) (lf 4362412049)) (node (lf 53332555816989) (lf 9298239979323086733370) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105595) (lf 122607895412792) (lf 2105595) (lf 2105595))) (node (node (lf 12550627467) (lf 13086752814) (lf 765702100633337892) (lf 12550627467)) (node (lf 66524816023593) (lf 1134992876326354972) (lf 66524816023593) (lf 66524816023593)) (node (lf 1990851) (lf 14965768200) (lf 1990851) (lf 1990851)) (node (lf 3359007) (lf 1004423676739420234) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597579) (lf 3424597) (lf 97863783038984) (lf 1597579)) (node (lf 11342749829) (lf 8855121781696298680336) (lf 9002920928561263624234) (lf 11342749829)) (node (lf 1053962173398212802) (lf 1116987273641312300) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7852679251) (lf 909832138022010900) (lf 7852679251) (lf 7852679251))) (node (node (lf 95117487743109) (lf 3359103) (lf 801717704049704972) (lf 95117487743109)) (node (lf 3020251173) (lf 1134986279256752144) (lf 120952453627964) (lf 3020251173)) (node (lf 12544308438262509879316) (lf 123151745286190) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712130745) (lf 105014769532970) (lf 16712130745) (lf 16712130745))) (node (node (lf 10537312389) (lf 878301994170105896) (lf 801722104780570644) (lf 10537312389)) (node (lf 102816619585683) (lf 8855446045267516456984) (lf 990907373990936658) (lf 102816619585683)) (node (lf 8389369885) (lf 1117024657037197376) (lf 8389369885) (lf 8389369885)) (node (lf 8658067577) (lf 12818677820) (lf 8658067577) (lf 8658067577))) (node (node (lf 86322065875085) (lf 963877534855512118) (lf 909817289648930852) (lf 86322065875085)) (node (lf 33539064487979) (lf 774711497971826728) (lf 33539064487979) (lf 33539064487979)) (node (lf 16376438948) (lf 6980100104) (lf 16376438948) (lf 16376438948)) (node (lf 3162411) (lf 115455969452114) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074183301) (lf 3375457) (lf 134148203708424) (lf 11074183301)) (node (lf 1035927981128999074) (lf 756683907872915472) (lf 945853783786160178) (lf 1035927981128999074)) (node (lf 1495254456089526284) (lf 8855274919476792344620) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 2007157) (lf 860280998322323492) (lf 2007157) (lf 2007157))) (node (node (lf 5301985295) (lf 89619861717008) (lf 76973062193164) (lf 5301985295)) (node (lf 59927477723173) (lf 6346436649659320827928) (lf 120953259130940) (lf 59927477723173)) (node (lf 2040033) (lf 1135030259721961518) (lf 2040033) (lf 2040033)) (node (lf 16846315707) (lf 105015306403890) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429905047) (lf 819749701120606252) (lf 81371108704276) (lf 14429905047)) (node (lf 1098979476094877844) (lf 6862963500321660567580) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1843423) (lf 9298167937122211463254) (lf 1843423) (lf 1843423)) (node (lf 3162371) (lf 122610311200836) (lf 3162371) (lf 3162371))) (node (node (lf 221199) (lf 113262784528448) (lf 90167202086948) (lf 221199)) (node (lf 9224227823600260169882) (lf 1080956277062221864) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 108807751488355205487820840) (lf 860285394758287372) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3326259) (lf 134153237332072) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9740061028098481635332) (lf 3260777) (lf 1098993765584617480) (lf 9740061028098481635332)) (node (lf 2751766537) (lf 8855211853688846254096) (lf 990889781804892210) (lf 2751766537)) (node (lf 1843345) (lf 981879282807242796) (lf 1843345) (lf 1843345)) (node (lf 16980582645) (lf 1004418176631062564) (lf 16980582645) (lf 16980582645))) (node (node (lf 1543675923) (lf 878294296514854936) (lf 8117513225325939146764) (lf 1543675923)) (node (lf 3154485289) (lf 774702704428941336) (lf 1098989367538040900) (lf 3154485289)) (node (lf 138003542139091) (lf 9298239977124063477814) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792886373586534460) (lf 105015709040696) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 828750302635278484) (lf 1008900885470511148) (lf 909808495837659156) (lf 828750302635278484)) (node (lf 100617327796375) (lf 819740898383806492) (lf 100617327796375) (lf 100617327796375)) (node (lf 876647) (lf 122604941836296) (lf 876647) (lf 876647)) (node (lf 3293453) (lf 115455096930374) (lf 3293453) (lf 3293453))) (node (node (lf 8191210140627507527822) (lf 981897981551394894) (lf 91266444984358) (lf 8191210140627507527822)) (node (lf 516155) (lf 9297996775047603634216) (lf 516155) (lf 516155)) (node (lf 7584194667) (lf 945860934504169484) (lf 7584194667) (lf 7584194667)) (node (lf 3309885) (lf 81367887151112) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162443) (lf 91266713174024) (lf 77978150488493595035746308)) (node (lf 417827) (lf 1080987068958376032) (lf 93465736609834) (lf 417827)) (node (lf 12027736550504384708614) (lf 9150666016837537234984) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911055) (lf 860285395295158292) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624500363) (lf 3424633) (lf 738667311682322444) (lf 13624500363)) (node (lf 90067113590792198824411146) (lf 9297996761853464100880) (lf 909828286778523704) (lf 90067113590792198824411146)) (node (lf 51132995625029) (lf 1116992771199516718) (lf 51132995625029) (lf 51132995625029)) (node (lf 2039929) (lf 909832139229970470) (lf 2039929) (lf 2039929))) (node (node (lf 10182728842672787832836) (lf 89620667170844) (lf 765693305211404308) (lf 10182728842672787832836)) (node (lf 11216124825265393434640) (lf 837753099212242968) (lf 134148204101702) (lf 11216124825265393434640)) (node (lf 8389369947) (lf 1117005965339246656) (lf 8389369947) (lf 8389369947)) (node (lf 2105535) (lf 6375899196) (lf 2105535) (lf 2105535))) (node (node (lf 1286173) (lf 119859854393390) (lf 828752495953510436) (lf 1286173)) (node (lf 11511308769138242404392) (lf 1008892084881096732) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1876069) (lf 12818366472) (lf 1876069) (lf 1876069)) (node (lf 3490079) (lf 122609103339594) (lf 3490079) (lf 3490079)))) (node (node (node (lf 872488965) (lf 3473751) (lf 909828284765110280) (lf 872488965)) (node (lf 8412490009117514285188) (lf 702640709794234384) (lf 93465736970282) (lf 8412490009117514285188)) (node (lf 8634058124478159274122) (lf 7600878308063751618604) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8255332403) (lf 945837291984273428) (lf 8255332403) (lf 8255332403))) (node (node (lf 702640716170477700) (lf 3473791) (lf 9002812825677532119052) (lf 702640716170477700)) (node (lf 33538124898341) (lf 8855446040869469945872) (lf 111055641034812) (lf 33538124898341)) (node (lf 47834326425623) (lf 1008919572671741998) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153058410315284664) (lf 1004423674591936554) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1677910023) (lf 927848736896958504) (lf 828743699994705940) (lf 1677910023)) (node (lf 12416606357) (lf 756690502392545308) (lf 120953527664732) (lf 12416606357)) (node (lf 139103053766813) (lf 1117005965339295822) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034801) (lf 134155384815676) (lf 8658034801) (lf 8658034801))) (node (node (lf 121506840682645) (lf 1135014320695902262) (lf 90167201792036) (lf 121506840682645)) (node (lf 67623924949019) (lf 774711500521963560) (lf 67623924949019) (lf 67623924949019)) (node (lf 7047274567) (lf 134148203733000) (lf 7047274567) (lf 7047274567)) (node (lf 3309867) (lf 1099000918718709842) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2617319431) (lf 3490145) (lf 6979878920) (lf 2617319431)) (node (lf 1384489) (lf 8855193839290336739344) (lf 1098976173398458418) (lf 1384489)) (node (lf 12322920488879339913230) (lf 94563637657644) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68727597867109) (lf 1004403882979688484) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 13892706443) (lf 89619861864464) (lf 945832893065232396) (lf 13892706443)) (node (lf 11611226276) (lf 756688304577249304) (lf 134148204068924) (lf 11611226276)) (node (lf 1794139) (lf 837769590544482358) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 945860937054306354) (lf 2072701) (lf 2072701))) (node (node (lf 18143619751945) (lf 878304193461829676) (lf 945837291111743508) (lf 18143619751945)) (node (lf 31339772796967) (lf 7895981168451274506268) (lf 31339772796967) (lf 31339772796967)) (node (lf 1843297) (lf 9150666047623862812768) (lf 1843297) (lf 1843297)) (node (lf 3285391) (lf 14966128708) (lf 3285391) (lf 3285391))) (node (node (lf 1319055) (lf 119857706909760) (lf 765703203366191142) (lf 1319055)) (node (lf 33539064438813) (lf 819747495453573160) (lf 33539064438813) (lf 33539064438813)) (node (lf 13282196226605860028456) (lf 1004403881369075724) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3506487) (lf 134155384815724) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2885787659) (lf 3195245) (lf 7248609288) (lf 2885787659)) (node (lf 57727112224777) (lf 837748699420803088) (lf 1098976173398786098) (lf 57727112224777)) (node (lf 1728595) (lf 1135001672419541036) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 105014367158308) (lf 2023543) (lf 2023543))) (node (node (lf 5570453523) (lf 878301993096364056) (lf 990868891083964428) (lf 5570453523)) (node (lf 4362461225) (lf 8855211858086892765208) (lf 1098993765584617540) (lf 4362461225)) (node (lf 138003542139035) (lf 1080966172667019322) (lf 138003542139035) (lf 138003542139035)) (node (lf 140754468946164) (lf 122607895101496) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 3959660571) (lf 1080958479508570156) (lf 945837292856688660) (lf 3959660571)) (node (lf 9076653869361651925158) (lf 837755296893321244) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892581) (lf 105014366601224) (lf 1892581) (lf 1892581)) (node (lf 3277077) (lf 122610311200838) (lf 3277077) (lf 3277077))) (node (node (lf 6509830173) (lf 1135020368882270286) (lf 990883184466690086) (lf 6509830173)) (node (lf 1564855) (lf 981877083783823400) (lf 1564855) (lf 1564855)) (node (lf 68727060930605) (lf 990868890211549196) (lf 68727060930605) (lf 68727060930605)) (node (lf 3408193) (lf 990873288056143880) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335429) (lf 3408207) (lf 93465736462344) (lf 1335429)) (node (lf 1466531) (lf 1135039060579942512) (lf 945849385739649066) (lf 1466531)) (node (lf 7181295691) (lf 837764092583591980) (lf 7181295691) (lf 7181295691)) (node (lf 7584211053) (lf 1004403881905946644) (lf 7584211053) (lf 7584211053))) (node (node (lf 3020038157) (lf 3187075) (lf 747674508521160716) (lf 3020038157)) (node (lf 102815948431499) (lf 981863889644290064) (lf 990893080071340088) (lf 102815948431499)) (node (lf 46734814781461) (lf 1008908577555300398) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528306077753) (lf 105014501408806) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10182981046450943836164) (lf 963877533110681628) (lf 765693307761541140) (lf 10182981046450943836164)) (node (lf 11289668611578869858322) (lf 83568521379864) (lf 9002956974950468698186) (lf 11289668611578869858322)) (node (lf 68725987057749) (lf 138546787287104) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056383) (lf 111057050353724) (lf 2056383) (lf 2056383))) (node (node (lf 51131384569877) (lf 136350381572142) (lf 828752498369429540) (lf 51131384569877)) (node (lf 16711622839) (lf 8855419025868775440412) (lf 16711622839) (lf 16711622839)) (node (lf 7047258149) (lf 111057050353672) (lf 7047258149) (lf 7047258149)) (node (lf 3227941) (lf 1098989372571549770) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409392645) (lf 3391835) (lf 101162317971464) (lf 1409392645)) (node (lf 56628540203047) (lf 8855139796094808195088) (lf 97861098766386) (lf 56628540203047)) (node (lf 7315628107) (lf 8855256905078282829868) (lf 7315628107) (lf 7315628107)) (node (lf 16443662547) (lf 105013293416468) (lf 16443662547) (lf 16443662547))) (node (node (lf 774704907479523460) (lf 13086916643) (lf 8117396131735627300876) (lf 774704907479523460)) (node (lf 59926403964941) (lf 9298275985030361579536) (lf 990902974870536252) (lf 59926403964941)) (node (lf 14430134423) (lf 136347495596078) (lf 14430134423) (lf 14430134423)) (node (lf 8389615707) (lf 1098983323848310826) (lf 8389615707) (lf 8389615707))) (node (node (lf 10268893331) (lf 1008913530189774888) (lf 828743702276407316) (lf 10268893331)) (node (lf 16443138197) (lf 756690504942682140) (lf 16443138197) (lf 16443138197)) (node (lf 1135030266232520860) (lf 9150666037728258162766) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8657969217) (lf 111063492804676) (lf 8657969217) (lf 8657969217))) (node (node (lf 990879889489084564) (lf 107214866645050) (lf 8117477209723059650596) (lf 990879889489084564)) (node (lf 102816351084699) (lf 9150359772062875484200) (lf 102816351084699) (lf 102816351084699)) (node (lf 16040911015) (lf 860268902083624972) (lf 16040911015) (lf 16040911015)) (node (lf 3506479) (lf 120953527591004) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11208417415) (lf 3195235) (lf 120952453644296) (lf 11208417415)) (node (lf 57727112241189) (lf 6715389541134645952528) (lf 8117477217419641045042) (lf 57727112241189)) (node (lf 1071978770998050958) (lf 1080958476085624876) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13724936103172250681428) (lf 90166329376804) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 1140973577) (lf 963877532305375248) (lf 1098955282677530636) (lf 1140973577)) (node (lf 3154468903) (lf 8855193843688383250456) (lf 120952453644356) (lf 3154468903)) (node (lf 67626072694811) (lf 1008906378532094006) (lf 67626072694811) (lf 67626072694811)) (node (lf 70926889558077) (lf 1004423675128807474) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 10330428896601853558792) (lf 107213926957100) (lf 1098959680724041748) (lf 10330428896601853558792)) (node (lf 93694038668630720082395158) (lf 9297933718055750565916) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12987084341976450695200) (lf 122606552866852) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3211529) (lf 14966161476) (lf 3211529) (lf 3211529))) (node (node (lf 1269903) (lf 131952334995520) (lf 8117396146029278461990) (lf 1269903)) (node (lf 68723839311917) (lf 8855256902879259574312) (lf 68723839311917) (lf 68723839311917)) (node (lf 7315742763) (lf 105012756250636) (lf 7315742763) (lf 7315742763)) (node (lf 3359035) (lf 76969840574472) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2885902347) (lf 3285391) (lf 6789068428839538032652) (lf 2885902347)) (node (lf 57728185999369) (lf 963849490866225168) (lf 101162049568824) (lf 57728185999369)) (node (lf 102158438020456222141603906) (lf 8265123224305089069100) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147447) (lf 122606553235492) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161191059) (lf 107212584943640) (lf 6789140490831622602772) (lf 14161191059)) (node (lf 7583834159) (lf 83567179055128) (lf 7248609348) (lf 7583834159)) (node (lf 8191345281055680184474) (lf 981886979388637242) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 140754468896988) (lf 1004418177973239864) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 6107389979) (lf 1116999921515298860) (lf 9003001981259928535060) (lf 6107389979)) (node (lf 1515577) (lf 8855274910680699322396) (lf 1515577) (lf 1515577)) (node (lf 1876131) (lf 105014769303560) (lf 1876131) (lf 1876131)) (node (lf 3424537) (lf 7248535622) (lf 3424537) (lf 3424537))) (node (node (lf 4362346513) (lf 131954482479188) (lf 801734196187250730) (lf 4362346513)) (node (lf 565315) (lf 1134999473396121640) (lf 565315) (lf 565315)) (node (lf 1957999) (lf 122604942589964) (lf 1957999) (lf 1957999)) (node (lf 3547567) (lf 828752495148040200) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155653) (lf 3293509) (lf 90166933094408) (lf 155653)) (node (lf 15100813469) (lf 1080981571400237142) (lf 828755794488393770) (lf 15100813469)) (node (lf 1728707) (lf 1134999473396285480) (lf 1728707) (lf 1728707)) (node (lf 7449960495) (lf 1098955282677751820) (lf 7449960495) (lf 7449960495))) (node (node (lf 10403029131) (lf 3228021) (lf 8117234002149041668108) (lf 10403029131)) (node (lf 101166412513444) (lf 1134986279256440848) (lf 990893079265837112) (lf 101166412513444)) (node (lf 133605361377491) (lf 9150666019036560490540) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130743) (lf 860285396503117862) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161436819) (lf 878294296783290396) (lf 8117306064141126238228) (lf 14161436819)) (node (lf 4362444817) (lf 6863008534118911098904) (lf 1098989367538040902) (lf 4362444817)) (node (lf 53332555817045) (lf 8265123232001670463546) (lf 53332555817045) (lf 53332555817045)) (node (lf 974959) (lf 101162049855544) (lf 974959) (lf 974959))) (node (node (lf 14698127515) (lf 102265520603182) (lf 747687702123823140) (lf 14698127515)) (node (lf 66524279136297) (lf 1008892084880932892) (lf 66524279136297) (lf 66524279136297)) (node (lf 1990891) (lf 122607894986760) (lf 1990891) (lf 1990891)) (node (lf 3440925) (lf 945866985240674378) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597575) (lf 3277139) (lf 945853783786012680) (lf 1597575)) (node (lf 10773348921001831055364) (lf 684626311284719632) (lf 7748542331546732412970) (lf 10773348921001831055364)) (node (lf 99740291233317385788735498) (lf 981879282806931500) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1990771) (lf 105013293137940) (lf 1990771) (lf 1990771))) (node (node (lf 95117487743115) (lf 3441021) (lf 765688909446594572) (lf 95117487743115)) (node (lf 8633913990596238000266) (lf 8265069165716397735952) (lf 4698177596) (lf 8633913990596238000266)) (node (lf 64327135043605) (lf 5637668910) (lf 64327135043605) (lf 64327135043605)) (node (lf 13872528070710259417144) (lf 105014769451050) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 86321931657349) (lf 774711505823563816) (lf 7748434233061047418900) (lf 86321931657349)) (node (lf 16308953267) (lf 9150512885654113337368) (lf 1098989367538286666) (lf 16308953267)) (node (lf 8389369941) (lf 1080987063388209216) (lf 8389369941) (lf 8389369941)) (node (lf 1958079) (lf 122610311200828) (lf 1958079) (lf 1958079))) (node (node (lf 85837127663781805736280076) (lf 107214598045750) (lf 90166933291044) (lf 85837127663781805736280076)) (node (lf 16711622809) (lf 9150666010240467468316) (lf 16711622809) (lf 16711622809)) (node (lf 7852564517) (lf 120952655151112) (lf 7852564517) (lf 7852564517)) (node (lf 3211559) (lf 115461539561554) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630814725) (lf 3178845) (lf 120952453562376) (lf 4630814725)) (node (lf 127004935774343) (lf 6862945479326081286160) (lf 1098976173398392882) (lf 127004935774343)) (node (lf 7315431437) (lf 837764094328520748) (lf 7315431437) (lf 7315431437)) (node (lf 16846315699) (lf 1098983322371915796) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301723147) (lf 878294295977984016) (lf 945832893065166860) (lf 5301723147)) (node (lf 7315365933) (lf 8264843990133075312664) (lf 115455700910140) (lf 7315365933)) (node (lf 15101255833) (lf 1135026961187029038) (lf 15101255833) (lf 15101255833)) (node (lf 16980599003) (lf 105015306387506) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429642899) (lf 94568939110444) (lf 909808493555843092) (lf 14429642899)) (node (lf 101167016476820) (lf 9297915703657241051164) (lf 101167016476820) (lf 101167016476820)) (node (lf 778331) (lf 1135039055815114836) (lf 778331) (lf 778331)) (node (lf 17249018097) (lf 122609640030276) (lf 17249018097) (lf 17249018097))) (node (node (lf 270359) (lf 1116999922454822970) (lf 990882084955062308) (lf 270359)) (node (lf 1126004372998078634) (lf 92364614254632) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 66527500754985) (lf 860278797688422412) (lf 66527500754985) (lf 66527500754985)) (node (lf 3227955) (lf 12818677864) (lf 3227955) (lf 3227955)))) (node (node (node (lf 79790579942186610048679940) (lf 3178857) (lf 1098989367538040840) (lf 79790579942186610048679940)) (node (lf 57728185999399) (lf 7895981161854204739600) (lf 945853785531105330) (lf 57728185999399)) (node (lf 15101190289) (lf 8855364991469339918380) (lf 15101190289) (lf 15101190289)) (node (lf 16712114419) (lf 909817291058266148) (lf 16712114419) (lf 16712114419))) (node (node (lf 10805715085) (lf 1116982327450206224) (lf 909804097522712588) (lf 10805715085)) (node (lf 61026049810471) (lf 6862963498122637312024) (lf 990902974870536260) (lf 61026049810471)) (node (lf 104576584825608357357895706) (lf 8855401025763917086774) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658419804) (lf 1098983324385181746) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10805780629) (lf 981879287706239020) (lf 1098959680724058132) (lf 10805780629)) (node (lf 101717107957911) (lf 1080949679992455196) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843361) (lf 120959097626716) (lf 1843361) (lf 1843361)) (node (lf 3457291) (lf 111057050353734) (lf 3457291) (lf 3457291))) (node (node (lf 1826967) (lf 138551552344128) (lf 91266713354278) (lf 1826967)) (node (lf 11658900734477227884572) (lf 8264979106917989695528) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 16846250155) (lf 122604942311436) (lf 16846250155) (lf 16846250155)) (node (lf 3178813) (lf 1098955282677071880) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 548871) (lf 3260743) (lf 91264028819464) (lf 548871)) (node (lf 303139) (lf 1080983770423492698) (lf 93463052255274) (lf 303139)) (node (lf 12027736550504854511682) (lf 8855446054063609479208) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175194343) (lf 860278798225293332) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624270987) (lf 3252619) (lf 738667308729532428) (lf 13624270987)) (node (lf 32438747504683) (lf 9150404794865009737744) (lf 909828284765225016) (lf 32438747504683)) (node (lf 1089988771729391762) (lf 100061195714606) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577781943) (lf 91265841004582) (lf 16577781943) (lf 16577781943))) (node (node (lf 46730922074131) (lf 878301993364799516) (lf 6567806583544469602324) (lf 46730922074131)) (node (lf 7583834153) (lf 9150404799263056248856) (lf 120953527566406) (lf 7583834153)) (node (lf 6241869909) (lf 9298276008120105762874) (lf 6241869909) (lf 6241869909)) (node (lf 2105591) (lf 1098983324787834936) (lf 2105591) (lf 2105591))) (node (node (lf 14698111115) (lf 113262784528430) (lf 765702103854563364) (lf 14698111115)) (node (lf 66524816023577) (lf 8265069172313467502620) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990819) (lf 12818350088) (lf 1990819) (lf 1990819)) (node (lf 3408159) (lf 111057654333503) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1597587) (lf 3359063) (lf 1098976173398310920) (lf 1597587)) (node (lf 15369314469) (lf 9150269686876188377104) (lf 945849387484594218) (lf 15369314469)) (node (lf 981897982089117834) (lf 1135001672419229740) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7852679219) (lf 909808494965243924) (lf 7852679219) (lf 7852679219))) (node (node (lf 95118293082253) (lf 3383707) (lf 7453286323483111211020) (lf 95118293082253)) (node (lf 4094009387) (lf 8855401004873196158992) (lf 6979878972) (lf 4094009387)) (node (lf 12544308438262509764628) (lf 131948912050222) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 17249018101) (lf 909832139498405930) (lf 17249018101) (lf 17249018101))) (node (node (lf 702645114753925252) (lf 878304193193394216) (lf 9002812830075578630164) (lf 702645114753925252)) (node (lf 133603213631667) (lf 9150593950447406153752) (lf 9003002015344788996178) (lf 133603213631667)) (node (lf 105181121531399715726983196) (lf 1135039055815114816) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 8658067569) (lf 7248535612) (lf 8658067569) (lf 8658067569))) (node (node (lf 121506572230805) (lf 981891933365026870) (lf 945846087204765732) (lf 121506572230805)) (node (lf 33539064487963) (lf 6715389554328785485864) (lf 33539064487963) (lf 33539064487963)) (node (lf 1892455) (lf 12818677768) (lf 1892455) (lf 1892455)) (node (lf 3195179) (lf 122609640243282) (lf 3195179) (lf 3195179)))) (node (node (node (lf 90169886736517) (lf 3408225) (lf 111055641018376) (lf 90169886736517)) (node (lf 1035920284480454790) (lf 7895963147455695224848) (lf 990889780730953778) (lf 1035920284480454790)) (node (lf 1495254456089477132) (lf 9150422824656682041388) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 68727597867123) (lf 860285396368900132) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9731956875) (lf 107212047761424) (lf 1098955282677465100) (lf 9731956875)) (node (lf 59926403915789) (lf 756688303369289752) (lf 120953527566396) (lf 59926403915789)) (node (lf 1843353) (lf 1117024657037197358) (lf 1843353) (lf 1843353)) (node (lf 16846250203) (lf 122607492448306) (lf 16846250203) (lf 16846250203))) (node (node (lf 7896026202252887867526) (lf 819749694678155308) (lf 1098959680723976212) (lf 7896026202252887867526)) (node (lf 134152365310100) (lf 774704902110019612) (lf 134152365310100) (lf 134152365310100)) (node (lf 1827035) (lf 8855446081551400173658) (lf 1827035) (lf 1827035)) (node (lf 3187075) (lf 6979878975) (lf 3187075) (lf 3187075))) (node (node (lf 86441664369572614215221262) (lf 5637693504) (lf 1098968476817358884) (lf 86441664369572614215221262)) (node (lf 35738222026797) (lf 1116985074618056744) (lf 35738222026797) (lf 35738222026797)) (node (lf 13282160193960349040680) (lf 801717705861644300) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3359031) (lf 134148204068959) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9740061028098951421958) (lf 3309929) (lf 120953259130888) (lf 9740061028098951421958)) (node (lf 7046766629) (lf 9150359758868735950864) (lf 9003001997752602951730) (lf 7046766629)) (node (lf 1974417) (lf 1008900880974118956) (lf 1974417) (lf 1974417)) (node (lf 16712114405) (lf 990896932388569124) (lf 16712114405) (lf 16712114405))) (node (node (lf 1812111379) (lf 774708756306296856) (lf 945832894541742092) (lf 1812111379)) (node (lf 4362461229) (lf 7895981166252251250712) (lf 990907372917112900) (lf 4362461229)) (node (lf 121510733439131) (lf 927843783054721082) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067245789) (lf 101161445654584) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1269787) (lf 1008900880973979692) (lf 9002920916466635718676) (lf 1269787)) (node (lf 135801968418983) (lf 819740899725983772) (lf 135801968418983) (lf 135801968418983)) (node (lf 942183) (lf 105013292728328) (lf 942183) (lf 942183)) (node (lf 3457297) (lf 122609640030278) (lf 3457297) (lf 3457297))) (node (node (lf 2214830105) (lf 1008919579315667022) (lf 91266713419814) (lf 2214830105)) (node (lf 516151) (lf 927833887450071080) (lf 516151) (lf 516151)) (node (lf 8389501035) (lf 945832893937762316) (lf 8389501035) (lf 8389501035)) (node (lf 3326269) (lf 81368424022024) (lf 3326269) (lf 3326269))))) (node (node (node (node (lf 1106053) (lf 3391821) (lf 93462515236872) (lf 1106053)) (node (lf 1351843) (lf 1117015865977405536) (lf 1098971775351881770) (lf 1351843)) (node (lf 98531217821735768159698950) (lf 9298239969427482083368) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1080995317913796814) (lf 801722103908155412) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1155085) (lf 3449251) (lf 738667311950757900) (lf 1155085)) (node (lf 90068884532267570048622626) (lf 927820693310537744) (lf 909828287046959160) (lf 90068884532267570048622626)) (node (lf 64327672045651) (lf 1135007169977434158) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528440393833) (lf 945860936248999974) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 83418980732527781374738436) (lf 107212853215260) (lf 7453250299084138692628) (lf 83418980732527781374738436)) (node (lf 1466419) (lf 9150422813661565763608) (lf 8117513259410799607882) (lf 1466419)) (node (lf 6241869853) (lf 123151745450048) (lf 6241869853) (lf 6241869853)) (node (lf 2056439) (lf 12818366524) (lf 2056439) (lf 2056439))) (node (node (lf 33537051025429) (lf 123158389325870) (lf 7453313358275015016484) (lf 33537051025429)) (node (lf 11511308769138242289688) (lf 1116978477548601372) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 7315726437) (lf 6375915528) (lf 7315726437) (lf 7315726437)) (node (lf 3522847) (lf 111063493083210) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409359877) (lf 3490135) (lf 945857082320945160) (lf 1409359877)) (node (lf 1368103) (lf 6862891436130552741904) (lf 1098971775352274986) (lf 1368103)) (node (lf 6241738821) (lf 819749695819005996) (lf 6241738821) (lf 6241738821)) (node (lf 7718199347) (lf 990896931314827284) (lf 7718199347) (lf 7718199347))) (node (node (lf 774698310208405636) (lf 3506559) (lf 828739301277106188) (lf 774698310208405636)) (node (lf 59926403964965) (lf 9150593946049359642640) (lf 120952453644348) (lf 59926403964965)) (node (lf 12618104422856248672278) (lf 1117005965339246638) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056315) (lf 105014769811498) (lf 2056315) (lf 2056315))) (node (node (lf 3691192343) (lf 107213658685480) (lf 7453313349478921994260) (lf 3691192343)) (node (lf 16443187379) (lf 6715371533333206204444) (lf 1098999263142936668) (lf 16443187379)) (node (lf 139103322218653) (lf 8265105228598277226574) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658034785) (lf 12818366532) (lf 8658034785) (lf 8658034785))) (node (node (lf 121506840682637) (lf 102265520652346) (lf 1098968476817063972) (lf 121506840682637)) (node (lf 94905178124558541550665770) (lf 8043555127638289121320) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7047274535) (lf 134153237331976) (lf 7047274535) (lf 7047274535)) (node (lf 3326251) (lf 120959097700444) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4764803079) (lf 3514795) (lf 7248314376) (lf 4764803079)) (node (lf 2751782949) (lf 9150341744470226436112) (lf 909824986230341682) (lf 2751782949)) (node (lf 16040714443) (lf 963864884029161516) (lf 16040714443) (lf 16040714443)) (node (lf 68727597867093) (lf 105014366797860) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13892706439) (lf 107212047908880) (lf 990868890010025996) (lf 13892706439)) (node (lf 95119165653132) (lf 7600815246673852039192) (lf 134148204101692) (lf 95119165653132)) (node (lf 51133398278219) (lf 837769591886659638) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727732084845) (lf 1004418177570586674) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 31337759285257) (lf 94562295316515) (lf 990873288056537108) (lf 31337759285257)) (node (lf 31339772698647) (lf 8264916049926136627228) (lf 31339772698647) (lf 31339772698647)) (node (lf 1585337444088922204) (lf 9298240000213807661152) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3293443) (lf 7248314431) (lf 3293443) (lf 3293443))) (node (node (lf 1564833) (lf 119859854393408) (lf 9002812839971183280166) (lf 1564833)) (node (lf 68723570860077) (lf 7600878305864728363048) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925227) (lf 105012756185100) (lf 1925227) (lf 1925227)) (node (lf 3522871) (lf 747674506507681800) (lf 3522871) (lf 3522871)))) (node (node (node (lf 5033271307) (lf 3244397) (lf 134148204101640) (lf 5033271307)) (node (lf 3825541129) (lf 79169132544016) (lf 101159633649720) (lf 3825541129)) (node (lf 50033618231379) (lf 8265105209906579554348) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147507) (lf 90166933577764) (lf 8121147507) (lf 8121147507))) (node (node (lf 10134659219) (lf 878304192119652376) (lf 76973062553612) (lf 10134659219)) (node (lf 3154452497) (lf 9150359763266782461976) (lf 120953259130948) (lf 3154452497)) (node (lf 138003407855819) (lf 1116994970222854202) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153060609606975708) (lf 909832140437930040) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 6107144219) (lf 1080958476085649452) (lf 9002956945263654748180) (lf 6107144219)) (node (lf 9076653869361651925142) (lf 7600896313666168111132) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925349) (lf 90166329114632) (lf 1925349) (lf 1925349)) (node (lf 3293461) (lf 12818645062) (lf 3293461) (lf 3293461))) (node (node (lf 2214797329) (lf 117660831105108) (lf 990883184735125542) (lf 2214797329)) (node (lf 4362575929) (lf 1008898681950699560) (lf 4362575929) (lf 4362575929)) (node (lf 7584194605) (lf 1004423672578670604) (lf 7584194605) (lf 7584194605)) (node (lf 3440961) (lf 81371108376584) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597573) (lf 3457359) (lf 1098971775351734280) (lf 1597573)) (node (lf 1351717) (lf 1135043458626453624) (lf 990885382684442666) (lf 1351717)) (node (lf 5302214667) (lf 94562295332908) (lf 5302214667) (lf 5302214667)) (node (lf 70926084186217) (lf 105013293056020) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1946263557) (lf 3219847) (lf 747674510937079820) (lf 1946263557)) (node (lf 129205167038635) (lf 1008885487811166224) (lf 990893080339775544) (lf 129205167038635)) (node (lf 64327135158293) (lf 1080966172666970158) (lf 64327135158293) (lf 64327135158293)) (node (lf 70926621024313) (lf 1098983323579875366) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 10182981046451145187332) (lf 1008913529384468508) (lf 9002776801278559600660) (lf 10182981046451145187332)) (node (lf 11289920813158002606098) (lf 1008889885857677336) (lf 990902975675990090) (lf 11289920813158002606098)) (node (lf 53332555767837) (lf 1080981565829988416) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023663) (lf 115461539381308) (lf 2023663) (lf 2023663))) (node (node (lf 51131384569869) (lf 136352529055790) (lf 828752498637864996) (lf 51131384569869)) (node (lf 101717107875993) (lf 9298140883638609985564) (lf 101717107875993) (lf 101717107875993)) (node (lf 7852630117) (lf 115461539381256) (lf 7852630117) (lf 7852630117)) (node (lf 3260709) (lf 1098989367538212938) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483134469) (lf 3440987) (lf 1098979471933243400) (lf 2483134469)) (node (lf 88859811084653856798556166) (lf 9297861653864642740240) (lf 97861232984114) (lf 88859811084653856798556166)) (node (lf 6241738765) (lf 9150404810258172526636) (lf 6241738765) (lf 6241738765)) (node (lf 16443662515) (lf 81370840555540) (lf 16443662515) (lf 16443662515))) (node (node (lf 1171471) (lf 878285499884830736) (lf 828739304229896204) (lf 1171471)) (node (lf 4094009381) (lf 6198808653873847435288) (lf 111057654333500) (lf 4094009381)) (node (lf 16577650839) (lf 138546787287086) (lf 16577650839) (lf 16577650839)) (node (lf 8389615675) (lf 860288695843356722) (lf 8389615675) (lf 8389615675))) (node (node (lf 10268893319) (lf 1080971124227833896) (lf 828743702544842772) (lf 10268893319)) (node (lf 12416491669) (lf 8043537106642709839900) (lf 12416491669) (lf 12416491669)) (node (lf 138553297944732) (lf 1008926169741606996) (lf 138553297944732) (lf 138553297944732)) (node (lf 8657838145) (lf 111057050353732) (lf 8657838145) (lf 8657838145))) (node (node (lf 990879889489084556) (lf 963877535123947578) (lf 909817291662245924) (lf 990879889489084556)) (node (lf 138001260109995) (lf 9297933724652820332584) (lf 138001260109995) (lf 138001260109995)) (node (lf 16577781927) (lf 666609717040283660) (lf 16577781927) (lf 16577781927)) (node (lf 3211569) (lf 122610311331932) (lf 3211569) (lf 3211569)))) (node (node (node (lf 91269532598407) (lf 3228003) (lf 945866977925742600) (lf 91269532598407)) (node (lf 3825541159) (lf 6862963493724590800912) (lf 909824988243640370) (lf 3825541159)) (node (lf 1843407) (lf 1116987273641459756) (lf 1843407) (lf 1843407)) (node (lf 13724918087124272316500) (lf 122606552907812) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1140957193) (lf 981891930814890000) (lf 76973062275084) (lf 1140957193)) (node (lf 3154468879) (lf 9150341748868272947224) (lf 6979895364) (lf 3154468879)) (node (lf 67626072629275) (lf 1080963973643763766) (lf 67626072629275) (lf 67626072629275)) (node (lf 68727329366109) (lf 105015306682418) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10330428900450345598984) (lf 927836092177694764) (lf 909808493555925012) (lf 10330428900450345598984)) (node (lf 93696104730989123407855654) (lf 837755296490569756) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1585337444088922144) (lf 105014501302310) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3227913) (lf 134153237332036) (lf 3227913) (lf 3227913))) (node (node (lf 1564827) (lf 131954482479168) (lf 828753597881057318) (lf 1564827)) (node (lf 68723839311901) (lf 9150404808059149271080) (lf 68723839311901) (lf 68723839311901)) (node (lf 7181262891) (lf 76972189843468) (lf 7181262891) (lf 7181262891)) (node (lf 3391803) (lf 76970377445384) (lf 3391803) (lf 3391803)))) (node (node (node (lf 5033385995) (lf 3408241) (lf 666609714691473420) (lf 5033385995)) (node (lf 101716168335525) (lf 981863889644142608) (lf 101162318004280) (lf 101716168335525)) (node (lf 102157552558725185994768402) (lf 8855419034664868462636) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7986896983) (lf 1098983323445657636) (lf 7986896983) (lf 7986896983))) (node (node (lf 12013723795) (lf 1080971123154092056) (lf 738671706776043540) (lf 12013723795)) (node (lf 7583686673) (lf 83568521232408) (lf 134148204068932) (lf 7583686673)) (node (lf 9224371956933029675162) (lf 1008908577555513402) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056887) (lf 990896933730746424) (lf 1056887) (lf 1056887))) (node (node (lf 85232590957988797898440714) (lf 1135001675037114412) (lf 81371109064724) (lf 85232590957988797898440714)) (node (lf 35737953558569) (lf 9150422815860589019164) (lf 35737953558569) (lf 35737953558569)) (node (lf 1925351) (lf 105015306240008) (lf 1925351) (lf 1925351)) (node (lf 3490073) (lf 14966161478) (lf 3490073) (lf 3490073))) (node (node (lf 6509830161) (lf 136352529055828) (lf 801734196724121642) (lf 6509830161)) (node (lf 581699) (lf 981877083783987240) (lf 581699) (lf 581699)) (node (lf 7584211051) (lf 105012756578316) (lf 7584211051) (lf 7584211051)) (node (lf 3178821) (lf 90163980304392) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 286725) (lf 3342661) (lf 90167201529864) (lf 286725)) (node (lf 10805780625) (lf 1117010368419266646) (lf 7453313361573549899818) (lf 10805780625)) (node (lf 6778691653) (lf 8855401018067335692328) (lf 6778691653) (lf 6778691653)) (node (lf 7449731119) (lf 860277698713649172) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476770955) (lf 3277173) (lf 666609717644263436) (lf 11476770955)) (node (lf 12349415590) (lf 819734301314039824) (lf 101162049634360) (lf 12349415590)) (node (lf 120410953375891) (lf 9298239971626505338924) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880279) (lf 860288695038050342) (lf 16577880279) (lf 16577880279))) (node (node (lf 7748434236364146507923) (lf 774708756574732316) (lf 9002749779680795328532) (lf 7748434236364146507923)) (node (lf 7583834157) (lf 819738699360550936) (lf 990907372917112902) (lf 7583834157)) (node (lf 6510321755) (lf 9298140900131284402234) (lf 6510321755) (lf 6510321755)) (node (lf 909407) (lf 105015709368376) (lf 909407) (lf 909407))) (node (node (lf 12550627475) (lf 107214866432046) (lf 8117315080136474017828) (lf 12550627475)) (node (lf 66524279136281) (lf 1080949679992602652) (lf 66524279136281) (lf 66524279136281)) (node (lf 1925315) (lf 12818284552) (lf 1925315) (lf 1925315)) (node (lf 3490077) (lf 1004418179181199434) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1204363) (lf 3342675) (lf 990889780730806280) (lf 1204363)) (node (lf 10773348923200854310916) (lf 684626312492679184) (lf 909820590197129258) (lf 10773348923200854310916)) (node (lf 120410416439435) (lf 1008900880973807660) (lf 120410416439435) (lf 120410416439435)) (node (lf 7986913395) (lf 81370236370964) (lf 7986913395) (lf 7986913395))) (node (node (lf 95118293049483) (lf 3506557) (lf 765688909715030028) (lf 95118293049483)) (node (lf 1053944578863022218) (lf 9150512881256066826256) (lf 111055641018428) (lf 1053944578863022218)) (node (lf 12544308438262509879364) (lf 117653516058670) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 13872528070710125199416) (lf 105014769516586) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10537345173) (lf 878296496611885096) (lf 8117369114535909539860) (lf 10537345173)) (node (lf 12550824083) (lf 1116976278525345816) (lf 1098989367538319434) (lf 12550824083)) (node (lf 6241820701) (lf 1117015860944044096) (lf 6241820701) (lf 6241820701)) (node (lf 9445859000902036996286) (lf 12818645052) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 85837127663780156267462668) (lf 927848737836482614) (lf 90167201726500) (lf 85837127663780156267462668)) (node (lf 1116994424628641944) (lf 9298239962830412316700) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 6778560549) (lf 122610311200776) (lf 6778560549) (lf 6778560549)) (node (lf 3227943) (lf 115455701016658) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000375941) (lf 3342685) (lf 6979813384) (lf 10000375941)) (node (lf 127005875298439) (lf 756683906530738192) (lf 97861233049650) (lf 127005875298439)) (node (lf 7315628045) (lf 7896044227642150830124) (lf 7315628045) (lf 7315628045)) (node (lf 16309182643) (lf 1099000914557960212) (lf 16309182643) (lf 16309182643))) (node (node (lf 3154239495) (lf 774708755769425936) (lf 990868890009960460) (lf 3154239495)) (node (lf 7315234829) (lf 8855139800492854706200) (lf 115455969345596) (lf 7315234829)) (node (lf 2040023) (lf 1080987063388209198) (lf 2040023) (lf 2040023)) (node (lf 16980598971) (lf 97862910771250) (lf 16980598971) (lf 16980598971))) (node (node (lf 12282159239) (lf 107213926809644) (lf 990873288056471572) (lf 12282159239)) (node (lf 134152768077988) (lf 774704900902060060) (lf 134152768077988) (lf 134152768077988)) (node (lf 778327) (lf 1135043453861691476) (lf 778327) (lf 778327)) (node (lf 17248952545) (lf 120959097602116) (lf 17248952545) (lf 17248952545))) (node (node (lf 270351) (lf 1135014320964337722) (lf 990882085223497764) (lf 270351)) (node (lf 1126004372998078618) (lf 963862685005758504) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 66528037642281) (lf 860280996711710732) (lf 66528037642281) (lf 66528037642281)) (node (lf 3277107) (lf 7248609375) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9739988966106397196292) (lf 3211625) (lf 990907372917112840) (lf 9739988966106397196292)) (node (lf 57727112241161) (lf 8043555114444149587984) (lf 9002956961756329164850) (lf 57727112241161)) (node (lf 16174932113) (lf 9150512896649229615148) (lf 16174932113) (lf 16174932113)) (node (lf 16980549875) (lf 1004413778584485924) (lf 16980549875) (lf 16980549875))) (node (node (lf 87970662170764) (lf 1116999919636250640) (lf 909804097791148044) (lf 87970662170764)) (node (lf 61026049777679) (lf 774702703086764056) (lf 111057654333508) (lf 61026049777679)) (node (lf 104576584825607806998102042) (lf 8855446061760190873654) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 114852675792889672658288700) (lf 105015708975160) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12416393365) (lf 981891932693938220) (lf 8117477200926966628372) (lf 12416393365)) (node (lf 101717107859607) (lf 1116978477548290076) (lf 101717107859607) (lf 101717107859607)) (node (lf 843877) (lf 134153237332063) (lf 843877) (lf 843877)) (node (lf 3178765) (lf 122609103093830) (lf 3178765) (lf 3178765))) (node (node (lf 1564815) (lf 113262784577614) (lf 1098969576328626214) (lf 1564815)) (node (lf 1564735) (lf 8855274917277769089064) (lf 1564735) (lf 1564735)) (node (lf 15772246187) (lf 909832137485139980) (lf 15772246187) (lf 15772246187)) (node (lf 3244349) (lf 738671705165299720) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 155659) (lf 3293511) (lf 990883183660941320) (lf 155659)) (node (lf 319523) (lf 1117012567442522202) (lf 909820588183748650) (lf 319523)) (node (lf 12027664488512300269574) (lf 9150593959243499175976) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175194319) (lf 860280997248581652) (lf 16175194319) (lf 16175194319))) (node (node (lf 11476885643) (lf 3375481) (lf 738667309266403340) (lf 11476885643)) (node (lf 32438747488267) (lf 837748699823554576) (lf 101162318086200) (lf 32438747488267)) (node (lf 1089990970752647314) (lf 1008906378532012078) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577650871) (lf 122606687125542) (lf 16577650871) (lf 16577650871))) (node (node (lf 46731190542357) (lf 837759151358033948) (lf 765693304540315668) (lf 46731190542357)) (node (lf 7583637521) (lf 9297978751853001097240) (lf 1098999263142838342) (lf 7583637521)) (node (lf 68725718605909) (lf 1008919572671742016) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105583) (lf 1099000916973879352) (lf 2105583) (lf 2105583))) (node (node (lf 14698373275) (lf 13086916654) (lf 7453286336677250744356) (lf 14698373275)) (node (lf 66524279021593) (lf 9150512887853136592924) (lf 66524279021593) (lf 66524279021593)) (node (lf 1597603) (lf 6375899144) (lf 1597603) (lf 1597603)) (node (lf 3440927) (lf 111063493050442) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7158066364012550996100) (lf 3408215) (lf 101159096745992) (lf 7158066364012550996100)) (node (lf 11611185285) (lf 6198808649475800924176) (lf 990885383758381098) (lf 11611185285)) (node (lf 1053955576127045770) (lf 6863008545114027376684) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7986896947) (lf 1004413777510744084) (lf 7986896947) (lf 7986896947))) (node (node (lf 95118293049477) (lf 3408255) (lf 801717706465624076) (lf 95118293049477)) (node (lf 3020251149) (lf 8265123208911926280208) (lf 7248314428) (lf 3020251149)) (node (lf 1761367) (lf 136347495432238) (lf 1761367) (lf 1761367)) (node (lf 16712114361) (lf 945860936517435434) (lf 16712114361) (lf 16712114361))) (node (node (lf 1237015) (lf 92369916002344) (lf 828743699323617300) (lf 1237015)) (node (lf 8929061901273685835922) (lf 9150666008041444212760) (lf 1098993765584797778) (lf 8929061901273685835922)) (node (lf 139103322218715) (lf 1135043453861691456) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658067553) (lf 14966161468) (lf 8658067553) (lf 8658067553))) (node (node (lf 121506572230797) (lf 1008913531129298998) (lf 990882084149559332) (lf 121506572230797)) (node (lf 67624059232307) (lf 774711499179786280) (lf 67624059232307) (lf 67624059232307)) (node (lf 7449944167) (lf 7248535560) (lf 7449944167) (lf 7449944167)) (node (lf 3244331) (lf 1098993770618060882) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1105927) (lf 3440993) (lf 115454224400392) (lf 1105927)) (node (lf 8486322021408760414342) (lf 8043537100045640073232) (lf 97863514751026) (lf 8486322021408760414342)) (node (lf 1695823) (lf 9297996777246626889772) (lf 1695823) (lf 1695823)) (node (lf 66528306159701) (lf 1004400584444756004) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 9731956871) (lf 878301992559493136) (lf 76970512121868) (lf 9731956871)) (node (lf 59927477723149) (lf 6715371531134182948888) (lf 1098999263142838332) (lf 59927477723149)) (node (lf 2039961) (lf 1135039055815114798) (lf 2039961) (lf 2039961)) (node (lf 16846250171) (lf 909832140035276850) (lf 16846250171) (lf 16846250171))) (node (node (lf 1253401) (lf 878301994438541356) (lf 81368558632980) (lf 1253401)) (node (lf 134152767963284) (lf 7600833263271384809500) (lf 134152767963284) (lf 134152767963284)) (node (lf 1827031) (lf 9298167939321234718810) (lf 1827031) (lf 1827031)) (node (lf 3195139) (lf 12818645060) (lf 3195139) (lf 3195139))) (node (node (lf 1319067) (lf 13086916672) (lf 1098968476817391652) (lf 1319067)) (node (lf 35738222026781) (lf 1134999473395974184) (lf 35738222026781) (lf 35738222026781)) (node (lf 13282196222757368004648) (lf 1004400582834143244) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3424567) (lf 134153237332076) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9740061028098951421956) (lf 3342697) (lf 120953527566344) (lf 9740061028098951421956)) (node (lf 31338833158153) (lf 9297933711458680799248) (lf 97863783481394) (lf 31338833158153)) (node (lf 16175079569) (lf 1080958476085788716) (lf 16175079569) (lf 16175079569)) (node (lf 16980549861) (lf 990882084351082532) (lf 16980549861) (lf 16980549861))) (node (node (lf 3422724115) (lf 878296495538143256) (lf 9002956940865608237068) (lf 3422724115)) (node (lf 3154485265) (lf 8043555118842196099096) (lf 115455700910148) (lf 3154485265)) (node (lf 138003542139083) (lf 102260219052090) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224719069) (lf 122607895085112) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1946378259) (lf 1008913530458210348) (lf 8117513229723985657876) (lf 1946378259)) (node (lf 135801968320663) (lf 8855256896282189807644) (lf 135801968320663) (lf 135801968320663)) (node (lf 942187) (lf 81370235961352) (lf 942187) (lf 942187)) (node (lf 3178773) (lf 120959097602118) (lf 3178773) (lf 3178773))) (node (node (lf 2214830097) (lf 1080977173353726030) (lf 1098969576328708134) (lf 2214830097)) (node (lf 516143) (lf 92364614402088) (lf 516143) (lf 516143)) (node (lf 68727060930661) (lf 1004418175020449804) (lf 68727060930661) (lf 68727060930661)) (node (lf 3350935) (lf 909808493555515400) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3457357) (lf 93463052107784) (lf 1138821)) (node (lf 1368227) (lf 1135030264486920288) (lf 93463186538538) (lf 1368227)) (node (lf 1663051) (lf 9298275998224501112872) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 860288693830090772) (lf 1974385) (lf 1974385))) (node (node (lf 1946263563) (lf 3506553) (lf 6789149493632830849036) (lf 1946263563)) (node (lf 90068884478223274941366282) (lf 79170474868752) (lf 8117513249515194957880) (lf 90068884478223274941366282)) (node (lf 51132995624981) (lf 102258876825646) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528440295481) (lf 990896932522786854) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10182981046451145187346) (lf 927848736091652124) (lf 7748398204264028389396) (lf 10182981046451145187346)) (node (lf 32439284424723) (lf 9297996766251510611992) (lf 945866979402203210) (lf 32439284424723)) (node (lf 68725718605853) (lf 131948912214080) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056431) (lf 14965850172) (lf 2056431) (lf 2056431))) (node (node (lf 33537319477269) (lf 131952334995502) (lf 7748461263454904713252) (lf 33537319477269)) (node (lf 12416639145) (lf 1134992876326518812) (lf 12416639145) (lf 12416639145)) (node (lf 7852597349) (lf 14965850120) (lf 7852597349) (lf 7852597349)) (node (lf 3178789) (lf 111057922941002) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483101701) (lf 3539287) (lf 990893079265738760) (lf 2483101701)) (node (lf 30239724216359) (lf 702640711002193936) (lf 828760195219259442) (lf 30239724216359)) (node (lf 7315480645) (lf 8043600165833586163756) (lf 7315480645) (lf 7315480645)) (node (lf 16577896691) (lf 990873288258060308) (lf 16577896691) (lf 16577896691))) (node (node (lf 774704907479523466) (lf 3539327) (lf 828739301813977100) (lf 774704907479523466)) (node (lf 33538124898317) (lf 9150666003643397701648) (lf 7248330812) (lf 33538124898317)) (node (lf 12618104422856248573974) (lf 123151745450030) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389615731) (lf 105014769844266) (lf 8389615731) (lf 8389615731))) (node (node (lf 5838675991) (lf 963877533915988008) (lf 7748461254658811691028) (lf 5838675991)) (node (lf 12013838485) (lf 6862945485923151052828) (lf 1098999263142969436) (lf 12013838485)) (node (lf 138553499295962) (lf 8265123242996786741326) (lf 138553499295962) (lf 138553499295962)) (node (lf 8658034753) (lf 6375915588) (lf 8658034753) (lf 8658034753))) (node (node (lf 121506572181645) (lf 107214866481210) (lf 909817289648947236) (lf 121506572181645)) (node (lf 94905178124558541550665754) (lf 8264916056523206393896) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7449927751) (lf 134148203995144) (lf 7449927751) (lf 7449927751)) (node (lf 3359023) (lf 120953259155548) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4765048839) (lf 3539297) (lf 134148203773960) (lf 4765048839)) (node (lf 31338833174565) (lf 9297915697060171284496) (lf 97863783202866) (lf 31338833174565)) (node (lf 13893197967) (lf 981879282807078956) (lf 13893197967) (lf 13893197967)) (node (lf 68727329300565) (lf 122606552842276) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 927820697673220230) (lf 927848735286345744) (lf 76972793823244) (lf 927820697673220230)) (node (lf 11611226252) (lf 756688305919426584) (lf 111055641034820) (lf 11611226252)) (node (lf 67626072694859) (lf 9150422830154240180278) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727732084797) (lf 990896933328093234) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10330320810210796666888) (lf 94568939257900) (lf 81370840334356) (lf 10330320810210796666888)) (node (lf 30239992635415) (lf 8855211860285916020764) (lf 30239992635415) (lf 30239992635415)) (node (lf 1585320401457348640) (lf 9298276037806919712880) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3326211) (lf 12818677828) (lf 3326211) (lf 3326211))) (node (node (lf 1826977) (lf 123156241842240) (lf 828753595465138214) (lf 1826977)) (node (lf 68723570860061) (lf 819747496795750440) (lf 68723570860061) (lf 68723570860061)) (node (lf 7449976939) (lf 76972189777932) (lf 7449976939) (lf 7449976939)) (node (lf 3211577) (lf 801717702841434120) (lf 3211577) (lf 3211577)))) (node (node (node (lf 2885804043) (lf 3260781) (lf 6272559594774731063308) (lf 2885804043)) (node (lf 7046897705) (lf 927820693310390288) (lf 909828284765143096) (lf 7046897705)) (node (lf 63227757764691) (lf 8855401020266358947884) (lf 63227757764691) (lf 63227757764691)) (node (lf 8121147495) (lf 105014367191076) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403094675) (lf 107212584779800) (lf 1098955282677825548) (lf 10403094675)) (node (lf 7583686697) (lf 9297933715856727310360) (lf 120953527566404) (lf 7583686697)) (node (lf 120410684874907) (lf 1135009369000771642) (lf 120410684874907) (lf 120410684874907)) (node (lf 140754468946140) (lf 909828286174543928) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 3959644179) (lf 1080971124496269356) (lf 990873288862040084) (lf 3959644179)) (node (lf 9076653869361651826838) (lf 837755298235498524) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990885) (lf 122606552645640) (lf 1990885) (lf 1990885)) (node (lf 3326229) (lf 6980100166) (lf 3326229) (lf 3326229))) (node (node (lf 4362346521) (lf 119859854393428) (lf 91266713714726) (lf 4362346521)) (node (lf 96718788228421268288241696) (lf 1080956277062369320) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8389500973) (lf 105012756545548) (lf 8389500973) (lf 8389500973)) (node (lf 3506497) (lf 1098959680723648520) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1138823) (lf 3539279) (lf 97860561813512) (lf 1138823)) (node (lf 10773096719422698307588) (lf 5756068777307456864272) (lf 93465468239914) (lf 10773096719422698307588)) (node (lf 7181393995) (lf 927836086473179180) (lf 7181393995) (lf 7181393995)) (node (lf 7584194665) (lf 105013293121556) (lf 7584194665) (lf 7584194665))) (node (node (lf 3020136461) (lf 3375485) (lf 747674511205515276) (lf 3020136461)) (node (lf 837764100167843978) (lf 1080943082922835984) (lf 9003002001051137835064) (lf 837764100167843978)) (node (lf 64327672045637) (lf 1116994970222805038) (lf 64327672045637) (lf 64327672045637)) (node (lf 13872528070710259515496) (lf 1099000915765919782) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 86321931657363) (lf 1080971123422527516) (lf 801722101559345172) (lf 86321931657363)) (node (lf 11289920815357025861650) (lf 1080947480969347096) (lf 990902975944425546) (lf 11289920815357025861650)) (node (lf 8389402717) (lf 1008926169741606976) (lf 8389402717) (lf 8389402717)) (node (lf 2023647) (lf 122609640030268) (lf 2023647) (lf 2023647))) (node (node (lf 85835946946058649289785356) (lf 138549404860462) (lf 90164517371940) (lf 85835946946058649289785356)) (node (lf 136901614297257) (lf 8855446047466539712540) (lf 136901614297257) (lf 136901614297257)) (node (lf 7315693637) (lf 115455096930312) (lf 7315693637) (lf 7315693637)) (node (lf 3309861) (lf 990907379560972370) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630618117) (lf 3473755) (lf 4563894280) (lf 4630618117)) (node (lf 88859811120682653817520134) (lf 6346436645261274316816) (lf 990889780730888242) (lf 88859811120682653817520134)) (node (lf 7315480589) (lf 9297978762848117375020) (lf 7315480589) (lf 7315480589)) (node (lf 16577880275) (lf 105013293449236) (lf 16577880275) (lf 16577880275))) (node (node (lf 3154255887) (lf 734172510832263184) (lf 828739304498331660) (lf 3154255887)) (node (lf 3020201997) (lf 6346382606463792283672) (lf 111057922768956) (lf 3020201997)) (node (lf 1108007568553951382) (lf 1008923970718318638) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8255135803) (lf 1004403883919212594) (lf 8255135803) (lf 8255135803))) (node (node (lf 12282175639) (lf 1116999921246863400) (lf 9002839851673342902292) (lf 12282175639)) (node (lf 16443187365) (lf 8264898035527627112476) (lf 16443187365) (lf 16443187365)) (node (lf 138553499295900) (lf 1135026961187029076) (lf 138553499295900) (lf 138553499295900)) (node (lf 17249050873) (lf 122609103093828) (lf 17249050873) (lf 17249050873))) (node (node (lf 990878240020267148) (lf 1008913531397734458) (lf 909817291930681380) (lf 990878240020267148)) (node (lf 138001260109979) (lf 819747494782418984) (lf 138001260109979) (lf 138001260109979)) (node (lf 135255904018598) (lf 1004384090159480844) (lf 135255904018598) (lf 135255904018598)) (node (lf 3244337) (lf 1098999268176199772) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13745036271623) (lf 3260771) (lf 990902974870536200) (lf 13745036271623)) (node (lf 2751782921) (lf 774698305040252944) (lf 909824988512075826) (lf 2751782921)) (node (lf 1974479) (lf 1135001672419377196) (lf 1974479) (lf 1974479)) (node (lf 13724936101522781798484) (lf 105014366879780) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 2214731785) (lf 1008913528579162128) (lf 1098955282677547020) (lf 2214731785)) (node (lf 7449468971) (lf 9297915701458217795608) (lf 7248330820) (lf 7449468971)) (node (lf 104576584825608357357961290) (lf 1116992771199598646) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 68727329366077) (lf 105015306715186) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10330428900450345582600) (lf 94568939421740) (lf 945837291111759892) (lf 10330428900450345582600)) (node (lf 93696104730989123407855638) (lf 85766202310684) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843421) (lf 105014769737770) (lf 1843421) (lf 1843421)) (node (lf 3260681) (lf 134148203995204) (lf 3260681) (lf 3260681))) (node (node (lf 1826971) (lf 136350381572160) (lf 828753598149492774) (lf 1826971)) (node (lf 68723570745373) (lf 9297978760649094119464) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040943819) (lf 122604942295052) (lf 16040943819) (lf 16040943819)) (node (lf 3440955) (lf 909804095508938760) (lf 3440955) (lf 3440955)))) (node (node (node (lf 5033517067) (lf 3457393) (lf 666609715228344332) (lf 5033517067)) (node (lf 101166412513444) (lf 1008885487811018768) (lf 101159767932984) (lf 101166412513444)) (node (lf 102158438002440724053245970) (lf 8855446056262632734764) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986798679) (lf 1098968476817285156) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161207443) (lf 1116999920173121560) (lf 738671707312914452) (lf 14161207443)) (node (lf 4362444841) (lf 1008889885857529880) (lf 134148204101700) (lf 4362444841)) (node (lf 9224371956933029609626) (lf 1080966172667183162) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056863) (lf 990893079467360312) (lf 1056863) (lf 1056863))) (node (node (lf 10537361555) (lf 1135001672419401772) (lf 1098959680724336660) (lf 10537361555)) (node (lf 35737953558553) (lf 9297996768450533867548) (lf 35737953558553) (lf 35737953558553)) (node (lf 1990887) (lf 122607492284424) (lf 1990887) (lf 1990887)) (node (lf 3195163) (lf 134153237332038) (lf 3195163) (lf 3195163))) (node (node (lf 6510092321) (lf 138551552344148) (lf 801734199408476202) (lf 6510092321)) (node (lf 614467) (lf 1008898681950863400) (lf 614467) (lf 614467)) (node (lf 7584211047) (lf 76973062479884) (lf 7584211047) (lf 7584211047)) (node (lf 3195205) (lf 90164517175304) (lf 3195205) (lf 3195205)))))))
set_option maxRecDepth 524288 in
private def p36588 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x85c12842a584320a92248c4050921122e202848a8493085c12444bf8a9e12fa1b8c3f306e10dd61f98374865f086c19742a784320a9a217c403085d10c62018430891f101424745018a9a140227ec54d09f913ee2a684fa89ff153427f535988064d62a06c40528194fde10c93f68b1f163ca0b539387e64e4a3c1c5430ab22134451878307d605cc9c681a5017a0254073546d82b251ae427877b912a1dea3c6c78d039951a6021840aa8cf010ca32c0f128c7046ca30d3e9081520d642a88348f9f22543e7545f80b207aaa2ec1830371516e32e94598816515e4028888a8ab03bc66f54538eea2222a28c5bd0d651b0610d86c70d820cba205c3fb0815513e00e8579017551362c080250499512e2a1873d0ab151261808303153d511e39e851d021e50949e69440a88b1b1429986f4891b101424654438ae602eaa20c1f1079e05cc0d1543f893a4bb2a1ec4a5093a4bbaa1dc18d019a07aaa1cc7350a8e50cc23a8839107622b4451884b105e15640e284b4a86f1cd428e9425286b07cc42b81a30f131fec3c4543382f61afc23a84e2a863081c0b5542f8d8e0f12a16d105235a43fc24b91ae8abb150c2ae542b8c1a182c2c8542987e604fc1b85427909e224e44a8892a84b150c0f9851d0ab12c1e583942515a60e045675425871a0e1c5e94b07871e0e141c58b06a847508c475838d1261508e1c7838b11ed508605681bea83f2fbc5f8847517e543a621b844521d14cb68bd92f909364cb2a0ec70d0e2a1bc266fc3fb008604649f4840a891b191c2464add99be2b72964d405124131366268b8916fa0f345ac4fb38e821bca723ce471f66126c7b0514da29a4b2424d92b0891b0414246541b8a4e14645d0541996422c541e68af483831d040e0940b0b2124fe49f89e1071223fa862d0c520fa126c860540593c20f3c4e24c4da80a31741e78c4ca82f1604012824e878f0fc41e35415839e07640b547b58fde1ed266fccdf07120dfc5ee4cdf97f20e0c66f4b0d83ae07940b54add961a2b741be8b20a827502410081d90375504607d848ea81f153c2a584d0a81b15342a78488a81716f42dd8726863b084c18e5409840205aaa03c2fd195d50161e983d919e92e565ca8d01079e3462a01c40501f61232a00c6c7078d4416a00910309264412a00c4a1093647020e0c74103814ffe202848ca7fb16cc02a85cf00d64fee436876190921d821e4c3f107914fe61f886c707914fde2f380930549429e85390a10562432a853c2c5055a429a9afc2c326bd4fce2cc85cea7e308440398298a1e74fc49f990d5086e43ca9f9d3f127e610d486c53f58b32102a9f9c43b27e3439c871844121a14fbe13c825f21394fb621e843925ed4fae108807f0531201642488048eeb21243ba53e9900e1dde3f78776a7cf419c838849920a121f645088a310f94f9639883f68df702b405386fb00b200ba9d4c59d006e4ea29f1c7c10edd4f8603f82968f83226c3e053df8bea17c464153dd85ee0c3453a53db820a12421afc3ed06bd4f663ad87fea7af0b449eac04901754f4e044842ca7a306140c0842ca79f153c0a2802f02fe07aa3dbc8ad0f6d156e2a1855b03424f3642693cb91461e0a9e4c6c30d821642119c5df0c2902ee10a8232816f02dc00b80ba849b085c12653c7811210ba9e2c6c50a661bda9e1c17509c94f060448430a77f1fdc429c85510a54ef635f817b076d4eee1f886cf0383182c39341bf837e073c0e053b9894a4ede077811aa76b166c11253b38b72015c20953b184b24ebe11193ad80d24eae3cc875b913a1d6a9d4c20d0596089a9d3c055029e01aa9d2c20d0f2e08929d1c6c70e4d4e8641688ad0ef14e7e1398222a73b1d343fe539b8ae221c444d8858a733083401e82cd044d4e5e4008875911a21d29cac6df0cbd1d4e3a988870cbd4e4e347814b06e94e4624e80f102354e3e2d28226a71b07cc0e685590f1622b4425538b82364e263ce877390f61dca9c3c1370cf2057435293858efa215444b53838d8a13f29c0c08701614dfe20185e7012610ba9bdc6cf07894dd62c886150c721c9a2b5c56b0b994d0607b80f503d51e8e9bd87a28df706ac0d880a703d603d49a046f98df21c2c37d5341842e02cc01781ab03624d02409c13f073205aa407c849101d202644d88128e9b1d344044007800e00149ba537d90124dee44d8864902f220440b47ab91361eaa9bcc14103d54dde2ed85d9243120963a9882490cf16cc20847518ea2219a9bac3ab0c5a0c7a3e3c7530f8d202e3a8880a8f4b1e9444e87c2a6e722743d253718f4a22743d6536f91361e8a9b6c7c50f5f22343d7536b8b6a173a9b4c8510edb22043b64145828a05240175367828e050c0175365827a04ec01753638d8a061427e53618fb622b444f535f858e0abc909535d83a207640de535ba6b64a1421c9290a6b710f42219280a6b306040c28430a6af4d5c94a844525014d5e21f843925114d4e2019353257e4d5622292a6a6a710fc21c92aea6a31c4c38881ad036607aa9a7c217004a1604128534d893e124c94c50c7a18e432c22192cca18f111422090c684470834111534b8e261c2c0c183c6a6934d144ee88d505fa262a9a2d34513320be44715347862229ca9a2c2fb062223329a1c0592683016c0f5533f85f60c44541533d84fa0b6299dc1ff07ed) (ReplayFast.packedGroup 6 0x54ae33c84b4aa530c54325834caa4f41cc13591caaa4b169c205547d87ae51f2a91d52304f209ac8cd5523a07209b47fd54f187ae53c2a90c84f10a2224c43f86a50e0a1882a8fc0ff005d54762ae95190fab1f5442b551ba6ce00bc1918374aa2f021c05c53dfaa2e4f7c63f5503870e540aa8cc387026a19ec1b05517a7be17dc6aa55158cf2542c44b8853106a15740e284b4aa274fdc10c8501011e06241528587005d54462f986eaaa1f052c25f550d8d764f72a85c6790d41540e09a9502aa1343cc45192e5088a4c7a07fc10301fe07aaa83c51f0a422b22a82c51f0a4214645cb55038e6a52860fc94a0aa03005400f80b8a9ff0fc40c181eaa9fb060c1e454e582725392a7dc6bf28f553e60c19400a9ef209424054f580a608faa79c6bb0dd153c62f8947c9743147c2958ba0a9df1144a76c81d10a153ae28d81f929d3512c9e186e690c71f544314cb5818202fc65a53dd8e5e4f72a73c405080613eaa72c68106bd1d963b2815c903f1dfc40f54e38f120692a3ec1730d7a51f40d247658ef61d929d2c0530b6a4e92a70c7510f29537e2e794dd8ea21ffaa6dc235050d53669e1944aa98707cc08794c32849535e0c783c6a9ab043c0d054d390762132a68c1a5299f1e1c3fb5497a92e102aa66c82d10961572a65c0a9279d53260848158a95305cca54418182fe060401754a987ae52a2a63c63b2805206e41d881aa98b060c9fc54c3a8d6057aa60c70d0e2a1bdaa5fc7410c4552f63a194bb8d8e1bda343c6870e4d52e620c94b78c0e1142320c6410e4d52d62e794b38ea21e62a58c5e5054d52be362852f0ded52b60b983cf034952161eb94848edb1db44288556a95705cca54c6bd0771529e0ff873d0ab94de62a79378a94b21ec3f954a3824a047c01754a18aba51ac0ae549f846a0a0aa4ec173293706949e5884d0aad526611294978f42201aa4ac2072906524e0f0816aa9231afc20c84e4a91f4d9c1bb548d8196114aa45c6d10a01522605580a5005d521e29f84fea90b05cc29181f3109a4f2c04c81a4a907081c0735481827e0dd2a3fc047016551ce2f8872d0a5605d435d84190dd251cc272547d8dd21e263c488a8a8f705ec2725479827e0ddaa3bc18509fd51d60ba85170d761392a39c7ef114d51c60c786d109fd51be08781a2a8931fdc429855c8f77214c3dd543b82e60692a1cc1a528674f34a25542382ea1aec9fac47509c54fb64128802a7cb213c41884b4a7c321ec43053dda8961ba49e1c87b10994ee6402878ea76b1ed43c853b1826e05629d2c7550f1d4e3e0e6885ea71b168ca2d48818d76220299dc72f15bb148ca2547e38fc6215a3c1c1f30f05070610b81c08df7011c37d493f8b464e9245bc543271922d633c94388ab707cc2ad48b3806e4ec22acc7350ab122c62d29394915f0bfca2448ad8a9a50ea455c5452865228e21f93ec914300e49fa489da84624fa44dcb0715b9225618793dc911b0fa49f248878bba4f82440c5452785219e1fe886690ab01049c74849841a4ed2420c04327710c6e109831a843f083410f429584220a5214cc21105310a5e1088296884b0ffc212440d87fa1032209c3fd08250d861f68360847f083c11f423d841e08f21aec3ed06b90d6e1f6835a876b0fac1da42e987de0ba2112c20d044908861068220852708441494227841a089a18fc213063d1fee1f4933a87ef0fa41fb447f880211fa207c3fd081d10461fe8410882b0ff420a447b880211ea241c401090511f6200847c89c3151427044e58a8a1392228c54908a1137e2a284de8eff1fec3bf47f98ff61fe23f1c7fb0fc51f563fd87d4839b21540e6478790aa1e1a3f7c85510811df642a877c80271fbc00947ed8fde1fb23d0c7ef0f411d8e3f787628f971fbc3e5475590921d523b5c8490ed50206440808090ff220443f481d910220723dcc8810f7120ae44a882a90632254418487b9146228241dc8a31075205645188148fbb228c3ee485b915a216a3abc8ad0ead20e64568838905b22b44164819915a20623edc8ad0fb51f3645687cc90f321ec44347e990f61fa23ecc87b0fb11f9e44687e68f7f22343df4769911a1da2304c89d0c111f5e44e87d68f7b22743de479391361e4a3a5c89b0e95208644d88208e1322cc3844863916e1c22430c8af0e11217e45a870890bb22c4384485b91561c22304c8790c1115c642f857090b321742b8479590b615c23c9c8590ae11e4643185708f1f21842b841cd8f2607323c5c79103991dfe3ca81cc8ecb1e3c0e647578f1607320bec77f02f902063b2808080271d5c00947558eaa004a3a7c74f00251d2e3a58012876f0fac1db43b987d60ee2273c54509cd138e2a284e2896b151c25a44b78a8e12da229c54908a512062008480a897150c2ac45558a8615522abc5430aad50be0ff944aa82f0fc4a1753838a9a4e0aa00c3f1280150462029410a7d717749f553d188064f429e9c40327a54f6e32393daa783100c9e053998b424e629dec3eb27794f1e20193c6a7670ff49d9537b87e24dea9b1c53326c5116e2a8845a853f086414f42a384320a8a150c219054113e62a684f88867100c219442d880610b2215c40308550dce1f9837286ef0fcc1bb437987e60de2244c40509110f2e1f883ca878b0fc41e243c387e20f0a127c217049d092e10b824a84a3)) (q (ReplayFast.packedGroup 6 0xad411187970f3e1e643a687930ec21d4443384130c6a18cc317806b0b9a173c300952d0e6620d442f5563806e2122aabc5b307fa1d343c988670bba176c227842f1f2955062ed8792a96b1dd408d4e9d84a215f42174e9b8afe0cba74cc59b296a212274bd3ab00d53a569d582229d2339cc13e8f029d17152406581cc9d0f202c3a74e85853e3a82724d3ff1da538361f98d79885610b46aec57d003e0942063c0c71d152da600f80b2818f031c74b84411d35031e0638e98859b0b4c05c40c7859a357470680c716d239242cd8d791d2a3a2c02282270f2e1e7c3cc87c1100a1d44aa084991d3a0d0419d8e871d0a09c40798635063a0e04aa98e90aa832da472480450b36102a749d497044d35e61668b691c92166c6ae8e0d1d16011411387970e9a03ec6bc8e9309d250442458585095e10ac748844f283316cc2064d79886e3a6a6aecd5d1af23a742528e8a9d1313a49e04d799af23574ac08b691c920104a0c879f0eea56140894d799aba35e474b84a11d1535e674c814f2af61abc5b48e491d12559c1f983a704a655043cb8d790e9a555c741c55f09a1357674495892b0250643cb87c10f3a21e45b48e4900821e7c3ba811b02323a0cab98e9d1d36558c3cd8875059a031c6ae83f107ce0f3c1ee85f90e76562c74383351d0a0c6c319862f026a0d843e78c990c062172ac5d58128322da472480410f3e1dd408c80c707e20fcc1bf8cd4ab135604a0c87970f821e7443c8b691c9201043cf87750236046474195731d3a031c74483cf063e3a1419a957b9d0e05546bc5573818e55ec32f83dd1d113a0e5b48e831c9150661668b691c9201041138e838b4e3a2a063c0c71d113716252840a818f506408481d503ba031c0dc8dc503322da416682d91699031e0638e8507e255cc1d58e83010e0a9c74d85e71d2610dc745557396d2506408480c7068a392474c859b059a0104113879d0fd20fc41f08cef021e2c441d0958917c1031eab98e9d1d322da472483f1066a55fc7438e9504e2562c5b48e491d32166c16694190082089c3cf87752b02031cac6811a818f55cc74e8b691c923a642cd82cd28320104113879f07ae031cac6c49b1d15562e1408be0aae72da47248e990b360b34a0c8041044e1e7443c81090c9655ec1a6957f1d2a12744588e9aa8333834ab983411d3a3a645b48e49059a166ca0c825304421e6c43a8e891d36558c36f861f0bf1506670695730682506474c8b6904da3922ac4c2731af1561e1f98c8b070e2beaab9ce8716d2392474c82710e4a1c4cab995870c462fdaac3c61f1d3555ce5b48280859b2da4724957305522da47249577059956160c98e8903363a5c74d8e8b086e126c7498e9509d227362af8538818f1dd4ac08b691c9201041068d5d07e20f9c1f98119023607b468d8cef194a33644e6866b02e604d468c95190fa6073406380c30ea9560e31d8670aaf718b4abd8e84ab0303c40778e951d0a55fe1f883f32afb0414323832eaaf70fc41f986250c560cbc0828e94aae70aac74155638bb6558c741556b90ea17e2ab4c003000a0a649b6831eaacf2da472482cb1d35506674d8e890e361c4cab58e9c99af0eac1568c4096d32da4ab995771d0655a474383f10e260fcc3908e992ace38341a183371d3a1acc7428e890d3631341d58cd7024e33d41bf9418aacf55ecab49566aaf30fc4abc557b82122da4ab995771d0655a474381e307e207546bc816b02aa55e65888afb051a2b9aabbc3f12ab155ce6e295691d0e2da41f881d503ba0fcc74495732aee0d0c70681b903322d245a58b4d07020f44626866b16b555de5b48dc51d1255ccab48e8703aa0774abb8e0d037206641fa8b4caaef3a745b48dc52ae655a474387130e423a64359869b2aeb0fc4626956f024e2bd2ab9c2cf1d3555be1f9956d98ba0dfc61e5569867e3a747448b690e361c943898e990c463a6c379861f0dbe0b146434b698e360fc4389822904622da49eb8e831d363a24ab48e87067e0cc474e86f31d0a1b7c1d58beb19420bcc67b556996d23a24118822927ae3a0c1f883f52ad20ce474283ab2ada2f82ab4ce8907ea3a6c38d87131d3a1bcc36f956d17f52da6114956916d255bc744557187020dfc08c94530cb955be7438e0d1b8a07540ee819907ea06e459c956d84ee3a625b4d5691c1a3714114871b03aa077419f8e8903723a740cc8b6916722d7c17b8b871f6655b474d4b6984523a74744871b0e263a6c37986df16d20bcc5a2556d8dbe2e2aab4ce89067a3a1c11483f52ad155ae37986df17f555a66e281e703aa35e407380dd04ea291aab3ce8907ea3a1aab2c55f0a7d558e1f885d50bb20a9c0498e92aac30fd41ca555f8756176c9f8555d87560c7aaadc5e7054d5566043829eaaaf12bc74895558b66015420955538b664fcaaa8c63501e611fa166ce9b059a3712aa7c62d0cb9553631d9410a7cb128424d93e5285d552e1f586bd10b555263e687f0aa8f10144e589d113aa273caa2c4750832143498a55438e8a188a320c6450c811ba635e86e8aa83010410f54b7819652daa9fc70d0e3a188aa9ec679026e12daa77c1fd018253bc2ae553b80d654e69d58224aa6f063c36884fca9d31cbca745535819a033c017553382e60ede35e83b6aa631a0409c8360a9570f7c14694aaaa5f148c0d2552d826e) (q (ReplayFast.packedGroup 6 0x79c0ea8df701ce0abc06e8a5f07ea3c9aaddcda903c6079c0ea804b009238ec0b58df701ce055415780dd144556e61f98249002a02ea400cfc52b663d3cadb8eb504223dd46d4805507f60fcc2ed95b91002094c124824b1d26007c2be85ad1dba10dc7c7842f0862113c208880b0f2a18d42208fa509d23ed2adccf4f1eea36a402a83f30eb21d3422284371bee3e3cace8229049520067ba8da900aa00e4035806901b256e46fb80491002102c22084371f6a3e3c04480b3036e38ec0aa84a51e060cfc7e5480185523dd46d48055007201a4adc8df71e4e0364035880110ea56ec17e83112b7b08a45e155bb809256dc75a85db1b5217e436f86e3086e3f2c7da8f8f067e022478180b302aa06dc71d55b981ba36a2adbd5851f1e10dc7e255b587e20fcc6aec2a11aba0a7aad9d5b31e9e167c7e255b38b2a16647ab55b182d60fd415695af82aa2b9a15ac2b52b5b56b42cd85991cb156b67a785a71ce50ad615a80c6ab572eac17c8bae9067207441955a59d4e0acc78855a3883a1d52acfc3f107e603e4197559b826e542cacad38502b1564e18882fd1949563e30b85cc99c70df46715589836e04b2abdc4e90911515625294549d37011474d8224aae70154035553b9b6a1a6c6c054c780820554137953a9c1b0374034493f81ba1d2c41ac76701410ad615a8f351e9e39647ab85b31b1a09cc01b957a856b20d415a862d2b3e24fc72f8f791c1a09ccaca4e0d9ef210dcacd8d990bb65614755493fab3e24fc73b8e0d1b593a6e3cc87512aa5383602285b30c5a084c1fd805504e65624ac7874d0f26102c208849f0932113c20d8fb91f523e542748e0c927f567c2d9862d04260fec1f883f3127e35cc02a8e9b04a60924125801f0afa0a9c72585db086e1e3c7318f69901e564c2174e9b8b66084c1fd84371cc6561472585db298e1e3a49fc62d07e20fcc49f825304e60924125959b003e15f42ed82a71af50ad641a82b51ce63b74022957f1d263e941299572856b0fec15a8e5f1d963de410680452afe3a4c7b482530c56126411287970f3e1e7440288791142197cacb85ed0f250ad615a957f1d26094c74d8e771f520114ab9c4992773525c1124e9b9d26094cabf85b307f60fc41f9893f1cd218ac24c8e9b04a215f42bf832f004e03e41538e071c96010c10885db2772102a74dc3fb07e20fcc027801f00420cbc6b9858511420a9c3fe8e4b0422555a749c3f107e6092412580211d3524fe022820d0b660fec112893f0f3e1e6440287510816554c2e6864f0bd61e4a41ac3f107e620d474982b52ae60084197857f0c7a092c7ae8f7f1b6a39f47e7825300725632ab9c2b507e6092412882530b5a569472c8f572b4655cc11055a980aa055403555a587e20fcc128857f065e03e412482532afe56acad28e5f1ed256a471255ab9cee3ea471f95a9808a2124ad3c49b292d56961f883f304a215fc19780f90b5a0924129957f1d0a39a4703849b2acf010c20595670ffd3a16022958c856b0fcc7628ecb1c9a3b7c02282b50492094c42482532b150ad6742857d008a0fc400f82a71afa3a84139958b056a088a742c04507e20fcc125825104a6007cac5822305520ad474255a39cb23d5c1658f109d273d3c7398fcb1f8a3b74022957f06763e9471d8f2709360b2c7494835906a3d3cacfd59f1b51568604382a6ab3f3dd402a8e73008a3f141f9826b0582088c3cb879f0e9a1d8403480d901ba10dc6fb8f8f01125614ace8251002a0b4c05a559d8afa16b49e39593889e104241ac8352b2636346d684371b325614ace85db1af5567621b8d992b3618d41f9959d04a60924125801f0afa367421884e90882368aacec0452b2e55ee160957aab3710dc02283fb2b2e084c3ca879110161e84acd82530582088aacdc3f30492092c027801f0afa364c6cc842f2b33113c43355978b66364aac9c8351ae5359e21b8e62906b084c1f883f3106a094c13982490496396472f8e77009e007c2be857f0b5a0fec1538e4b0bb610dc731842f089e219c40595930f2920d66b388351e6a397c7bc9595ab2a10dc7b15595808a561475582b504461e7c3cd87990ec221d43a884411ede187cac28eab0bb6078c1f987210b9a174c2fc85ad0d261b4c128804f00d6053c2af84d10a6e13a425f4835906a396473b84371cc616cc1fe82132b0a392c2ed94c70f1e1894ac9c6351cd20fcc22084451cda37042748089091e10c401095918afa0942a63d5851c96176c01c85b300aa0ff4109880f0ec2219c209806b089e12bc0a784411c1a39b4274855f1cd2134431a86930f262194aa948358b6601541fe82130e361c940f383e703ba00dca638d611eae212441a87970f3e1e64753874d0ec21d44ac2841300d2173422d8f3b095e036430b85d90f2611c431286350abe3d0427f8488ab1f00dc2d980552b1d531e01b85b300aa0ff4a6388a12b1f201c3ff87630f421d44034822306121732a63c037298e5636424958b8b6655caa63c0370b660154ac4874d082612bc424879f0f321d843a8806b0b9e053c34984d10abe3ee425084931c7e531c7d45589806e1e5c424558587e256062f38093054d55ee11195738f32559e3a8955b8c3e17326b3c3f107ce3d747bf8d671cfa3f3c1fd8045106a3aec22284371c063e6c044955a906b16cc02a82130bb6) (ReplayFast.packedGroup 6 0xe418b8acf19ae364c6d4856f0c6a38347788ea31c2e3be477383ab1bc220443a687b50ffa4fc49f5840b1ba23bd42508bdd278138361f883f3049615f4124801f054e16b42bf8021009e0cfc7228f7f1d763cc47d783ab1bc220443a687b50ffa4fc49f5840b1c063e6c25093c109d23efa6f0c413095e4ffa6d4c21307f60fc41f9824b0afa092400f82a70b5a013c6d4840b0ffa1d343e087931bc20cfc7228ebb1e6203bcaae4de187e20a9c7788ea308221774227842f1de936a610983fb07e20fcc125857d0492007c15385ad0afe00840278da91de23a8c70b84a109363bf477c93ff091e13a42578ef5082617743c7c80f0f1d36a610983fb07e20fcc125857d0492007c15385ad0afe008419f8e451d763cc4250849b07563efc7d78c4d091e13a47cd4d938552335c10983fb07e20a9c1f9862d1b260e9c349945b094a127c24c8e1d1c6a38c424784e91c56383c1d58c4c9b27192c1a44cd784260fec1f882a7067a0d0c7788ea31e1a3b9c31683ab189a3bd42178431089e219c408874d0f961ff418f840b01e6127c77c8bdd89d23bf2567c21300720fec1f883f3049615f4124801f054e16b402782a903c607540a78acf1de23a8c0b583431e1a3b9c31683ab189a3bd4217844f10ce20443b1827900d52b3e0a783f304960924010801f009e0cf419f8acf1c4a51547bf4acf842600e41fd83f10afa0a9c2d68acf1c1e387472283ab0c5a2f740798e31189a38ac217843109d2113c71a8867093e1b843a9880c989b17749da93ea97bb0fc41538e0f04260c7c3e4880f0eaa104403f844f085e38aa567c14f0afe03bc66f849b094a3ebc23cc4c927fd0c5e01c83fb07e20fcc125857d0492007c15385ad0afe00840278e93051e56cc7658ebd1d420cf419f82111c263b94252840b0ffa1d342088413089e12bc2178ecf0bba01fc3c9874b08f23922147c8012b661c4c1f9872106f6335c6d4824904963a4c027801f0afa16b41478ecb1afa00e413d831727fa053c0aa889b189a384a18bc37b03c607541f9869b160e364c772428f87e20a9c1bd81e303aa0fcc1098de1007209ec567828f00d61d643b1886f27e61a6c583838102d62f841a183191efe555c75d428f84f600e410983fb06f60fc438983f30e42053c0aa838706fe226c9f98bc317c21acc432831706861d2c1478e0e959f0dec1f8871307e61c845e88bd317ba226c56786b30cd605541a18bdf07a238725eec3f317a60fc45e881e303aa05ac09384cf099a042459a8bd717ba2f640b983cf286d37866bd83f104ee361c1fa83ab17c136a6114800699af001c11488011b1a09ec79a80550b6656cc1f883f30492092c749801f0afa3b1415382131d4e335c6d485cf27fa219401a8e1f06863d7431695569b530dec0f181d507e61a6c5838f5d1b270d0c0b54cd786f61c4c1f98721029e055444d8e1f189b0d0c3594007900256ccada8da904a609f40038f351b1a313443687611d4e3bac39287130e42335c01a8e1f06863d74359869b1eae188c30f82b11909313679a85b304a656cc2e6861f1ead001e6d4827d04a6313400380391d22364c7788e0d00aa01a406c80b501123bd421b8f069b2731346d4827d000e3a4401c83fb04a656d41f883f319ae3aac1088f6f00d601bc02780d901ba09446f0857f0b5a02d46c9802701123dfc1978f630d363b2c2ee93f30c5a53827b7c7130e42055471283430d663dfc34d956f055a3c5266bc3f10e261c8402a957300d205547b786b306720d0c7098e0f19ae38727b7c14f07e63dbcab78f75870e0e346184f6f860a0bbcac38cae9d2300e46d4827d04a6012c0248e0d1d2203746dd95a91bc13a46034806f00aa05547124e0d9de2374402a8e0c9b530fcc12480151b51001eada8d7b07e2360400383391afa361c66bc3f519ad001e6c0871307e61c843598db52a76001c00a822b0491001e00395b51af6565c6d4825327e621b4402840b094a35b46c382ad2ae9001eada8d7b2b2e00c40218d6d1b52094c9f988650f820cdc6be80071b0d36a61f99443049531363b1886f189a00e402195971ada0cf46c083432a7609dc9f94c4d8ec621bcada8e912b72094c13e8c4d1b5256e413e82530ec621bcada81e303aa3dbc2d995530b9a0d0c0b5861f1e560fd47ba95871af6383c17895ae9eeb0fcc1fa82ad18620e1cabc4f6fab7209f4ada8eab1b27364c0f181d506863c54ad88e24989b1d8c403840b07e21c4c39086b31ef23e947ba8f7f0d36127c2528f6f1c4a06dc6268f149eeb1d8c7d2886f0b66173430f8f749f4b21bc6d44f7990de0fec1f881e703aa039c7bc8f0d1b023bc47518dd10b66554c10882af01ba193c52e8a5905221e42748c3f31d213de67d284451eeb3f3c7ba8f789f4b37847018f758d36554a6d4cf071de216ccaad4801ab660fcc7a788011b523a447d24da987e636a4748c573045a092a6d4cfc52b6e3ad47ba8da900aa00e410e95b904a609f474880692b76036406e8df7016a022421b8f8e9f4b56dc75a95b904fa087474895bb2b7e08447ba8da900aa00e41fd83f30eb21d8c403840b1f4a094400f80b92b3a3ed424f84a11f960d0c71d559d9b52078c0ea81b71c7605ac793815507ea55e27d2c74d0afe16b4ace841108263e3c20d841d095e1e4c3a5847701d24ffc7d255bf9b52)))) (q (q (ReplayFast.packedGroup 6 0xeac2ed8e630ce215d473985b51eba18d47348e891acd3d7618f87cb0f21398e02180ef0c4a18ec18f8e690f92126ca5a4d599ab239da72fc3e5063e385e3e087e49ab3001c21b8e630abe56142688e4b095e0eac72f83e52766203c3f54af99caa385c57c8b5d9ab2392a57cc00707e20eac57c82db16b92be61d58e51000e0fc40878ef915f20e845e08d7384be35ca77cc2db000d38ee15c8e769c630f746274e179caa001c1f88d591c96380e1d58df185b632626f5d4590cbd3756726800706a639541bd8007046a0fcc12e83f504fe2f4a6ddce4b10922f762ba85850ce10a16ac28d6680f355fc03c8bdd1cb239a41428e7d06760cd47038e511caa126c6ac8e311c953566ac28e63086e39da567c3d719dd0a1603c8bdd1cee01e4abf8bdd1cd20a146e08e59159e567c7038d591ef239526cec80308153566021849928b12b3eabf8e69093218ac2c288491c962b3c6ce865f1106208424084d32782398c03f85dd1ab20ab472a4d9daafe39a424c85851092392c00383f105b6395465283d11931364e3a5876e959f55fc5678e070666394472a85851092392c73484991c6135663d588491c96001c16d829697bb2f7419b82852afe0cc46ac8d931dd6385c77c8ee700861294a2c8f789b2735645ee8339066e0a14abf8d931bb63c44445847f1d4d364e6c98dbb1c3a222c23f8e0e9b271c4c38d86f31b263674078862b094a010c0ea81dd1baa06e47bc8883111220843ba84812722134c0cd8df11ba3157c29d4d9d800e222c6ce8ea50dbe09741fa82c518be08a45fd4d9d81e218ac2528043000e097415882db1b3a55c4ade8c1c9b3b0fcc5df82291831364e6f58f1d111611fc7574d5986620ce47018f311e1a222c23f8eba97bb37f41988f071e56222c23f8eb691170b44abb447f87ea001c12e82db2b7a11fa32ec2db1841172e0aa8cde88ff172c0034285850a168c2ce8f56850b01e4142859f08fe3f3a2e5c2ad111511fe2cf83391ced0a1672c83391eb901e603c85a70b423d5a03cd57f000e0a142e5847f008a36745ee8deb1b76126c03c8e03066a364c6e8407988fe172c1428d9d17ba36ecabf8deb093603c46ac80450c563e7c11280790f3e1e743ba887902323ebc32e4bdd9c760874abf8fa5093612945ee8fa9004e006421b80b51f0a56141695395803e02d27d2cf9f018d3e6e00c8027016536762e582851c76001c7d2825701b211fc022957f044a1e7c3b08f9b272a126c6ce5395800e01146c9538787ae334a7d7c3f3070e0e3466c4fa588fe172c1428f9f01b20114abf8e3b270e3e9425293b89f4b0cd406c957f000e3ebc7d28db4a70f001c77c8d811f4b126c7d2407980f208927d2c053051d3e7e12a800688ff0a147a740798c5612740788401000e083c1f387970f3e1e74410877510f211fc24093910232197432f8679026e1aec28b817503da1cac3529387112e014c3f781cd0e9601e42724f9b80a605540324f79893a3dbe31593948b970874acf85850666172c6ed8eeb1e22212475382b310923a9c7888f6f10920b4a7b7c00711170b6c1fa8c1c8b97001c02285cb11161e84722c2550449172e0228333067655fc00385cb1bd6380c6e884991b2538c600383f505b632926c9c257277121261f895a08b97011c022833301f20cecabf8b07044a21243ce87d90b96364c7228499093e3c747188f9e9c8b364c0228b07044a1e743ec80471f5e3cc42498fbf1c6306dc096814f2ac1364e0228b072771172e199959f0c4a0c546c985cb0cb92c1e003825704b23602424c693008a0fcc199833b043a55fc0038235044a1e7c3b088050816172c424805300d6053c13f889a9093367424c8db48b970cccabf83151b26126477c4285aafe001c12d85b50b960114142833b2b3e189419988490f2e1e7c3ce879926de1d8443c8751160e014c6e2c0691dea08f2583cd9d1b6a54ec24c865c850b172c022800704b60874abf8dc51c623dbc24c8e45066a212470b87990ea2001c2da823503c607541f9816b050a2c1c9f94f6f808a001c12d9497109137162e58045000e096c424879f100a3714022800704b62124abf95a71f5e0cd477c8d9d00a6531a7b1c2db1785172e6ed800704b6172c11082a92aee56922e5c79d0f3221e43a88f570c3e3d5c00385b504b6087411a87250e26172c7b18f5d066a3c44775862305020fd45fb4f6985b63a9a7b1d57f1e821a6c3158eeb06663c4470f849d11613bd617e85cc9de3009c1974e9380d23a469fd85cc9c930eacab44e3585de0c146564dc79b8e56146f34e0d8c3e172a6f0c5b30b9936b617e831115f536a631d93fe9b330dfc60c4d939e1a0cec75e4d6dab0a366421b8dac99af16141534bdd87e20fccabf832f0c7a3eba567c0ef01e23934abf8e6890034f642054317836e02ca15ac045292e088a147c03908164f6403440c7808a4ee2003c0c7056a001c114828f000e2004ad983f30492092c749804f003e00842be857f0b5a0c5c6c68d811afa0cf419f8d6d1b6a010c07784a51b261ed60a78cde862f0fc41f9824b0afa092400f82a70b5a013c749828f000e0aa4ad983171e6a3bac7628ea707fa0cf419f82131c3e3d7478880ef0c5a0eac626831f1e763da43e4431787e20fcc125857d0492007c15385ad0afe00840278e93051e001c15488012b66) (ReplayFast.packedGroup 6 0x152c2a68551088a3aa4aad8f45042201cc15d85db08021dac3b388710a6e14e46c886d3032600cc2fc950f01414dce6fd93730b323d6a9b9cdfb03d2390c01e8e7b26e63eb49d18eb92ade15342a8842b0baa3d6c01f94110ffa102c24c957ea8230844a0847a785b61e9aab7c5b31ef9504620087930c6a18ac771833b1fa522ce02988b28ed7176c3c986350c563b2419d8f60807b07a401e87691f7a110c7ad4769888a111c7a5403d8e461c443118dfb087a1e7c3b582bf007a152c2a68551085a14e4038819301421d7606c8470887b00f42cd82bf04da088a0f4c1e9007e3d6c01f843f1e7d07a621e94112af2561c7cc80751e323eb46fd875d012a07a42a781d70a9a36c4073827901ba2934527847514951d762a5854d04a636c406e956f00d21d743b495750141561e1618f2eab0b03cc18f557f86863f4aabcc43f088a3cfaabac1930a71170e2e18792aae316d4029826704794e7e2cd939eaadf01547be55698b663982a08d411087955862d98e28aabb059ca074f678b663d9a40fc81f08a13afe19b833d1d7d556e2d98f38aaaf3c647d1553b8a96154414785cd2a1f036430b8470887b543c21e84391e9510f621e950f9f16110c79f4c998b4e3262a7bc54d0aa24f4aa7ac89310b952d602b85b908213f263158fa527213e4ea1386a49ea704dc0fc872f28da512a6fdcdfb1f263f2421b8f52a8a715d4152544381e253da3a9c7531005504604a8ef98a96075c0ef854d1df14dce2a7854d0aa210b421580270b0a12426fdc54d0aa24dcc9e98dfaa7e30bec66253e39a36351417d8cbca7b34ed438c871106861bca9dac54b0a9a14da9d1c54d0aa2024c2f38432a6e73f242228f52822b013c3a540c981e2518408a40c5818a03243a54faf8a9e15347694fa982323e96a29865e9f0b19ac2684f2b8ed21d7278ec69309a13c662a7854d1dad3c560778cdf029e503a783c63b28193be60dc85389daf03ec2454ed3880a4f6a767c72f0dd53b2e5cb850917213ade368818f07913abe1ee83d716213ab6350942728953aae10b8215050139f62a1851b0caa1564736d4270d4139a63a093a29cc70e741bb4e4da7c60c7a725c0ff27fd391613c955a9c770ea41524e2b80ae08f270fc36304a1387636284f89c1b179c2184e07829e1342701c16902c607aa6fec537030a14fa6f8c5370a7e37560c285009b97218c1b04dc78b6601542084dc19ef206644448775272135b636386f29acf16d4a7a4d658b66173a6b0d3730e9d357e38a870d1a0319bc3794cfb8d1e543a64cc045044d1efe14d818b07850c6e079831f0636089a3d3c23d06261efc3d34b5d84aa088a57cc4e92821212618f88410cbb0f5c32f462f8e6e0fdc3b886a08843009c05a43e78b4a18b41128359863a0c6e3e08796863310dc6fe42e386a63c1a159c0f30c6a1202040c28501023c4402285a706321e7c402840b1c3a1294798849b1e3a18ec2508f211e5601142d383190f2e1d3400384371e3213a424484af27663c52040c28500f202046ed8dcb008a169c15982270f2e37f43d582e3086e371a11cc007041e0fc411d82390f221d2c2ea8071054d0ace1658dfc81030a1403c808105650b96abb8ea68567387c0208ec5000e0d341598f570b420b2c18c87970f321eac3a882e31d4e21242ba85850ce209543498f4f0b6a3832171c0070756176c21042b39c3e1b4c7ab80411ac2168416583190f2e1e743cd87ab0f821fa443a82b31d4e21242ea85f90c3e3d3a159c0ef000e0f9c1d585db052a0a6418f83e307ca0c6c2fc82e505c601ec31786330e76065c1ab938e8103001c02285a7068a0d3418c87970e9a020470982b306b2197424d84a11da63b5c76f84371d9e13a46be93d300a6113c76e88671d951976145800705a619721accea12b0a3b3c21b8ede85670aa415995771d41020602285a706321e5c3e087ab0c9602041ac8af905520accabb8e0e95f32be45ae8e0e95f30eac77c8295052615bc3c5c00f063d0d6602285a706321e5c3e087ab000e03bc1ac82b307560c7c2b7842185b60a521acc0450b4e0c643cc87510f3621d43cb936f0e9a10843c59585109217542ba858506b2001c12a85a71f8a16d42e68d6d00a622cc17e823c86b32be4369835895f317e421b861f1f1d1e2e250849b000e3abc758863b1d6e10dc75684e91af64f4c2448053089e12bc2078eaa88430aa416595771d6d0d6635786708633391400340818b4e01140038d6715f2391407783fb000e083c1f383f30f2e1e7c3ba811b032e06540cd8359079e33646528357063208ec11c87930e96175421080c3109202046af878a86b31f041bd8007041e0fc41f383f319aa3264677831f06ae0d6411c823707ba18d4319874b17c6340c06183a31a021cdc35088b7112e33f43f781cd09c635942978cfa9acf001c1f88b5d1c06383a5aed5851c5610dc71f47718ff22262142c0791cb237046ea8e4d050a381c3b88b5c9ab321e443b47719ca20d0473e87711caa2be61d5800707e237c23b8c0470932127c7348e6d01f6059cac442859caa394472681d503ba04240778043069a2be40c981bb1ab2053c1d281130ee20a146b34dbb8c6a5572142c7e70da639dc1428e4b07560ae41f24d598d5e356415495771c76392a6accd590da6359e6dd8e770b3e03bc1fd8007041e)) (q (ReplayFast.packedGroup 6 0x17142cc854103d2370c7428e008a831664219804301e2102c40387770f4208942a04631807217142cc8433100256a221ec0f10c6a337c1c1831c8827172c21e8ebf1aa203c4219841306b2010c2cc840b100e1ddc136833f0a83370c26d8e56887b172c1ac85991ba607a401d843301e2102c40387770a81104e1ac8599082601143188dd303d210cc20588070f4210f2318c413008a166475f8d5108664ee2209c3590826370c19f8dd28827172c2cc81e9007610cc078840b100e1ddc20985419dd2136e0cc811a882717141ca859903d200ec219840b0ffe1d442e785cd0e66201c3b187fd10421d342e580f10c96150419f8d5b1aee01546e3957308260a3c300815102a612c4a8580c1111e22643bf885b09b618c4240485da9ea542a2e5c3590b323c1c6f781e9007610cc20588070f42172c77d843d067e39aa34cc82d111d172e0f4803b0b3210cc20588070f421ddc34c82710b951a6601d82250b9739ac19c8f1f1daa06649db43598b8a0d642e5804308663c1c6d0859908161ffc3a8839500aa09e4a9d45cb8b321dac6a88f191d7e3eb47358efb008a09c4ac643598d32172c2e2835904a616642a5854f1cf601141128e9b0f3e1a4c3b084d1029e55cc6d843598d32172c2e285990a9e153442e8d511d7e0cec73d8f0b1dc60114138941f0c6a03cc1128e9b07020d6242ec6990b96166421980430816201c3d08e7b04da089234cc5cb0b321dac2d48433008603c420587fd100e1f043bb83390232053c34c93d71dc63cbc6dd8eb88d331dac02185990866102c3ff8751072a152c2a782531e3a173a2e5c5cb1d7e35440788ebf1aa2010c2cc84330816201c3bb86af0a96153c70381188b97172c13b82791b09172e2cc83950b961dac21995668b9717142e58599018e1a642cc83950816201c3ff87630ea2173c349940f029e55cc6bb45cb8b8a10cc6a885cb0d3300e40228d768b97124c2cc83fd072a1a642e5874d10ba1e4c10682130676393a42ec39508ee18d42098055067635fa2e5c54b0a9a1e5c11285cb1ce11a662cc85d50bb23aa4ac68e66886710cc42e80410b3617142a5854f161a364413986990f3e3c543b086af1c0e55ca586cf070082166c2a5854f0936368458682730d321abc3cf84d10ec24e9a219c85d008217141ca854f0a9a15447238f61093a3d14245940d01d2009c312858508663cfc7478d909c8f217410e81090a9e15342528e47080a4f6c1a64e8f8b3608341fe80550d321e5c3a6874b0f26108c6e3485d9e723bcc42e8e5d094a3a0242ec1090a96153c2a68f671d1e1294723885d1d3d3a3e2a5854f0a9a3a3c7a2885d84fa122ca0680210afe2172779cf390b8a3c1c7a28e6b0b32010c19f8b0d9df604246d08b0d1de53ce62e2849b093a39747b0833f1e2b3c542ca8f5a9e2b364401a8109161a3bbc779d40f04f6055434993fc9cc3371c71dc80f0f3d365e01a95a88f6b1c442a5854f0e3e2c349b945c58b8a166479c45c59de639843b587b50b8a3ce23dacf3907f6365c45087ff0ea20e542a5854f0f6a1344349827927e51ed67798e610ed638ec3da4ef39b2e0e547be8ecd806e166c72282c110de1e849cf4e3b81e203bc71d8f6d0c8e3b3271dc54f0a9a03a407884911ed93796ac784709ac71f041098793063e175471d4395872a556a42ec24f07320e6c268469984e608921cac5b31bca0e542e2c4a509363e0c7838f6c872b37942b383950b6617147c186af1e2a0cd476645c59bca010c2e295690b6616d41ca85b10b5e159c2b6945b0d32010c205880310f2197ca2d8d630a823bcc42e87cf1e2e0cc47664f178086102c3fe87c101de0c74a8c8cde9de71b5c78b45c58ace15b42e24de58b660e542b3856d0ed63544ab48f191d7e01147b68f8309321716a2d840b0b8a52622e5c1b70a710e562d98ef30ace0e547d78d971bca3db4aad80f10936172a6f2cde5072a0cec6a84de58b6637947b3c7110e3e1acc2a5854f02122c342684b1384e208921cac5b31ece55841ca80351b2d0e562d98ef31ece55846cb815504f60e54ab48b0d0e321c440ef871f281e1acc9ec8ad70cd608a41e38f1716522bac1ea8b12a7b316cc7838f6d0936556a1cac5b31de609c42b382250f321d443ce87d90f3e1d847b38b0d2ac2365c0aa940f0d26174c1ca831100dd3d9e2d981091bcb07a46f2956f2ab615342a8843727a63d9a9b9c6b309a13f4e13995629e674dbc3ac4f01810e0a8a75fc6af2ab936fe3b188109aa3390c0f48d511b7d3aa62a68551011210ca3b5c4d50ed6390c6a8ce230a9a15449e984371c5d135626a876b1a4706dc2a5854d0a711dae26a81e927b236fa3b4c2110b2a550226ac7190e221bdc3b484d506861dac7e98fc30dc63cca3b5c76b0dba1b84797476b9f7a1b7c79244d58ed207a46fd87230e321c440ef86230ed6348c26a8df51f7a0b4430f8f251d660f246968d0b07ea0eac75f4d238a9a35449f88d2289ab3aa430f8e0129ee3c6426a4ea98a963aa23b5c7230e22188c6fd871f06860cf4359876b0c3e3f4c785869b19120c1c697476b8ed6152c2a68d511d53141c6aa476b9f7a3f0c780861f0d36355a26acf9909aa3eb23b4ce391c8607a46df854d0aa24f4c21d8e2e8ecf03cc31a8f5c83d34dcc0f484451c4507a66fd937303d21da478c85952746) (q (ReplayFast.packedGroup 6 0x1ea4715486387da1a044319530ac671cbc28d944aac6311d425a55a5830e56941e34dd38406374ab17c52307ba4efab16c1f92bf158ae1c09586ac53130462a562786425002b12c1c90ab5588e8d8826b20a55886290943a8eb704d4754474f80d21d6c3a7561f862a3aa2a1dc1f307a650eab0ec4ff09f206249ff561b8e6a58660fc951cac2f1ce42ae5615826a0562b09c7390aa9584608783d3276d583e1ee8c3eac1b14e437a560b8a6a1bd2b04c88d294a53cab03cae715c20bec5795605ac0a0bc41838afaac0b2c7c1768b00aa7354e4032560380aa5806ac68de0abff4d040a655fd877607aaafdc67b070e1a92afcc7392a761572afbd5d30aea15ccac555f5aa62131c63b55f38a4a1baaaf8c51f18e557be1cb8250abdb1cf4a5055eb820207aa9c2d38502b94d5e9ab90bf216e10dc85c55e9a0e6418421f8fe0abcf3164af2c2fb184d4dc660e838d15c1221e16d8e2b26e2221a20ac5b90829578e0c78187091d578601b8ef300aa4eb2aefcc2905f2316aaeec14b06ed576e0228224abb338d4ac455d785820aac90955d58e2e1c3c37b55d39c6a5624ae8d52f18b555aeab5879aa6d34da40704e2b8b7238aaae7d32321ea10e497d556183e20f7444654e382ea538ca794babaa1e2eaa680c55f2599069e0d381c303510716020822282bf1c5c3878d0082b7057c0e2815aa76f05cca1b41a38392068a7bec5231daa4f0c7be48af915e55845dc93b714d538d671a830706120bc453a55cd871e2c7aae5d5cb2072098480455cb84f2097c8ee55c195b62fdc1bf8bdaaac7022405a5095a366425421c91be915f558c45783070612291aa87d50f2b8157260c783caaaff55fc8df91b3086a471aae0d5c117ee0bb45e555c79ff2098480255b580b656d23d1c5b52ae21e8c2e655498e6e07dcaa44ce5826e04d467255c58cf639f2ae1cd2505da331a71ace35153e0bb454055c185fe0bac6565563aac622bc5294f33806a3ccaadfd1571c0e45fa9cdd39b0bf156f633d8135271d56ee39a95b983f21572adbd37104791ea63d4880f276556d61b3824ea36f2b9c17d8ae0a35346a421b91b6aa935464aa483f6ab670e0457155b18e1e1c7433686b2ab5f00d47ff55a983ee5122ad3c30d15cd569607e81eaab3f51b42ae559d95ce0c44511559783fe5122ac7c1e101cd4efea1793bf0ff5512639e94490ff556369fd8068ab17118430a5589ab120bf417d8a5eab1330741888a58ab0f19ec352557faafe46bc21d91aaaaff10dc22091baaaf31c5c38786f32adf317c17d8c2caad30ccc0dc5567831e1402ab1c30506022fdaab0d56114be0c3451f5561861e0c445d7555fa84e1572aadc183078d55062f88bbcaa6729bc1e88a5c97572eac5dc8c5b05e630a25d5d533061a0bec5d5553b90a221fe43f8620aa672ebc17b8c1caa5f29ac17c8c28aa2309e4817550f860e0bc41818bc2aa1b0c1c1788caea9eb3214a75cc5d05f630aaa6ec2792075533686184372181423ea6691ab087e423aa66c445086e4242a5cc439219552b604380b4a73f19ec3e6939ea9332d1c17d8b4c9b27364c08d5495839e076c0735491a5fe4c9c21c90f8a8cb4f641568f012319516e01c8f3380a655c47998068a847080c0dc541f977217dc60a541188aa4f1aa06c13729414fc61d18c84a7b718b4077831ea7b34f6416282c321294f6684682c7234d4ee610180e689b703bc26d53b78616316a9d3c85b273f223c3504dc580a61ff440387ff26de1d8c3a88dc4a71753747225373990e312c1e88c5a8df7085c37d476788021d9a7e4c49d1f910c6e31a831a9c973c1c7254c4d87fe3132318c5050c6139f63958e7c9b8316746e04e458b2a39129b1c59f2b154cee284950c9d37166474d4f7d8e5a54427b3c1f32a5d3ce639794ea9b7707cc6dd4f2f8082089278fc59928d139a61f88e689d170fbc7454f1d8572557a78ac0cb29713c2e0bd94909d871444a1145598a86156215dc2bb1d85399e0a38e669de700dc9cf4d6784ce359a731c13f1cc53ba61eb95329dab07cc99d48a187f62282443c211110d215610688548ff71cf43fd44d582121352766c54d26c524be49782ed05e62492497c92f05d6255a765c61f177109a6a91826904ee4012761c0730bb60a5a75fc4e908613ae6282942e962716640228b129d5319ec1af4e9fa89653b42294e8f804e006407281b501653a160c284fc9cf71c7438b86492855399e12083769caf09d4a914e478406033c0f54e07893e12948bb4def827a517a6e9c55101a207aa6e7c1f702b136ee285944a943f07c40fd81f7143d36c66d88441086e4aea6d8d2ab08764a9a6bfc5e7012614cc2184d5b8c221642152c08705492c3638787170de1200610094950152028c9b2816a8c6322aca6985568b9707c4a5645418e6a542a26dc62d063910ce39a81f9299a54b21acc35908663d6a21ec04127160892219c359086639741ca8ecd1b2110ce3b58433087a0d6478385c51e8a03c46c88035067e3bbc0aa95a90ebe1dcc08c443d86b209e46c844139d962e4a1acc59906b2172c209854104e210f472b8dc303d200ec0cc843328c910f62cc876b0866010c078840b0ffa201c3e08777087a0ce476184db1b9d150620985cb06b216642a0876b0866010c07886310816201c3bb8d8b09b635aa2a0c5cb06b2) (ReplayFast.packedGroup 6 0x1c3c38e86b30c9617c43724611a932579cb5996d906f61844a8e870f0e3a1e0e33586b28c23579ca4c956f0c225accb6c95d90f065b541bf8ee908c23142774d6b32db25b541bf8c1d026a0fb428e873901965b740b688b68f075b641bd8739284a212c3ed851d2bb21c5c38e8ee92db604bc0ec83c72d7e0f5c3c14611abce5264ab796b30e72509438e884b0fb65b641bd81d12db65b541bf895b12ae073c30b8bab2a3a0c04b6e8c510c261844b4d8590adbb5accb6c96d506fe307439c9425026a0fb442588190a3a547438b80cb296e22dc20b817502e6315cb5f8501078e131c24656db9dd20dd2b6cc7392a3a51b409b84c72d815b26a35944aaa3b185caec951d0afe1614ac556b183f239f2a8ed5d92d6253acab696d52a3a5b22b6bcc2505f6315aa8ec67b0e661c5c38781f92a3a55bc3b6884f112659a4350551d83f2150c33d813507da1ccc38b85fb0eda567ca8e884f1096083c3e788932a96216c75496590d421adc35c80ef05f608ec32989591eb95b5660c82fb1861307e17d8c1eada7060cb68c321078d5b3e10b821b06e55b362f08f009dd30c541908ee92d7d1a8ea1386a2ad9707b4a25884f109a1dec9e581a383460562b61c5350ded5ac6b5895d92d865b2623595e69d87151c38b85fb0a523b0c62b96c718820c84a6b56c7aa961af41eb889f0dcd3b0e2a38ec30d765b1641d8860ad87053c2a984d0ad83308c17d8c54ad7f310417d8c1aad6f157c94f56b1ad621304af356b585ee309ab58c3010e4a1c5c391870f0e3a1ce40fc96b129d65accb5b94990aba213443d96b52bba4e4c10b940b06420c8cb5f838d12b631042c885df19f6123cb298c5f0a3217c432a86bd0dc95afe0fc87390aba213443d884f11265af4abc833905115af639c86550a365aac35187010c3e1b92b5dc2fb168d5ae601b93ad1de55ade38796b30e721c5c28e810f284a213c425882b0fb65ad49c9831506425adc17d8c411dd2317c67d86f308e6192c25556b79836511c60e56b5872e5ac2b59cc2105f6314ab58c6171755356e3098d5aabb3185caec56af82e61dfab56cb5707ba321ab55c72b0caa1a82b54c38d18b552e695f94b9255d5a9e00e802b01715a96a5283f68d4f224c353864b2a155a8e19f86f2ad43011c096569f8c9619223d2c7a5063d585e38b870f0de51baeb0b884d10f61ce42f8851f2bf21a6c375569d8a02315ab4dc70f0e3a0e8c33286b2ad33255c4ad8590aadb3dd4ab64f33826a540cb0c8f332b0d5a5e10d84050c8e1642a6dd4db2c315a5647688ef0b215a4e4bc897b0b215a464b5896f0b21257e4af89610b215a3e0d780b8ad1b0c941ba46a78d0204e438b871d10621f3c353568b864a5202b1bc1f90eda58dc427546d83f2043ca369424ad131afc0bd84e28dfb08d4a9846a7896a539423983150c911a8e35386fd0d455a1e46488c70b2159a632586f284d3395c1344ecf9d9e32c2b25d669176d591653682f9185557deb258a68ab5759741778caa976b1cbc5da441b858a0b0c2264301abee0c04afb846d08365914ad5568587a21af432a86e6ac8b0e8411682888603094c180846d2c895a0e06b81eaad0307cc51b4bb58a3e15525d8cbb11e2a2ed220dd5f708da106ab3fc08b054559f662c8c5118ae07e43b6967ba9da3c5217fd3ff0a010baeb3d82ff05da0bac5fd42ff99620bfc5e7567b985a2ef41798c5eacf307e428c84a52c9159de785881b90363c52b3ac1f9026a5922767cecf195d59ce35e83b4ace30f6c1c6888ca9b35364374566f871a56a2b36cf010546022c073566b977631741798c2aacd3309c1798c58accf09b412a9010accb1cbca50566387ba2d52b30c6bb10c558ee28f81f92c7557ce13c825f04d64622ad8c72b0caa57ca3c4c09f07be043c3c44ecf8caa329220dd5f708d2106c767965d14d13b3eafb841b2cc2591c0fc8ecf2cc60bb4ad88a83071a51241ed815f1509598e0fc860f0e2e298452c95b114da1db41c6884b2892206478a8a6702be29bca99818f078e0c8453195c514b53b3e20d966103f2591c2ba8a5f045a56c4550876d109a21ec54b8ecf1546519633785aa9d9f14642fb86551d9e0af4a325661acae288ab2fc1f91cfa19543808f38acbb2a741768a7eacaf28941768a268837591c20d830505de2bec655822d2b6232bc39a828905060e5c11a96191915106eb23964d0836057cb274593821e069a20dd6572bee592c0fe876d109e1f3c38b965905f202fc116841b06f60a2220dc60f18a207f43b6884b103217ec228841b08a625644aa884f11261cd412986170b26314c32a8e7d0d4e19d433b965ba9c23782b2ccc1d071a56a41e883dd18362d1c0c183c7062a0c843ad8c18acaf595c17c95b118b9595e61595b1874656c2b2ac3972c81594e2999476aca3314417c8c1eac9f30b417c8c5eac9b2b8417c8ae6ac97316417c8c26ab2b565435047898bee14ac0d387890dd51db639a855c81c31db40705649a8da155ab23c3012b565916b2282ff05d629d2b22ca5f05e62962ad5c301147e29041768a46860356ac180830b05ea3072ad5d5ab060a0bbc5e1564386422912b20c321272558fe0a58378ac7b07b439585232c7753647675639827212d2b1bc1350ef6224c0ae82792b0d3cce799959ea86b50d4a254dbf80aa55546df8068ac6b))))) (q (q (q (ReplayFast.packedGroup 6 0x1c5c38785fb0dea511428193bf2896213c425877b0f9e20645a581350cf60564754885b0c6603bc1d78e5e92bf385c1f247d7860246dc306860b0e3a579cb0b866712be50ac20287d712a63b3428c88b512cd25a660e895712b6164433394452cf9258e0fc839318b60e34b0b864b0e6a31bc4b18c3b0cf61464756496398de1cd438b870f0e3a5b4c6258519278a512c63e884b116a1afc0bd883918ee138c0a58473097d1f5e2028cfb12c519f60b7830112d255b44b6867d0fad2d2e60c8c331e2a30da33ec60f07d21cd40fc85430e2e1c3c5a986672cde1bd4281944b0a72213c42b87cf188e19f45a58b49168e2d3c09a8ea901960eb43bf467d879e30bc33e8c44988f0ca4a6b4b538c1a182c4af8def026a51b4484890728551f5e39a83930fae2d5a4b6c73529d62d324b4c39306021c74af3896912da1cd40fc87170e1e1c74ab78eb90cce0c9437a86490a0611cca258539109e1214418952d18d2311ca238b529d731834305895f28562424a238952983f1834305895f28565094484496d871a1c7439a839317562d5c1cb8c6f288e51b4625812f183d25a639a87170e3a316c4ad8b4d2856199c192864908e6314c4b4942506f6213c9c988312a5a31524b4cb4d0e2e1c3c629946d026e3154242960c82df0e4c18085fb0e3a3ae463f8c5912d625bcb258c830c1e1cdc1c681f72856318c2a4816f236e31241e883f70fe2552c33d8679187231d41cb823b82965a320b7c5490c4a31640fb838d0e6e0fa46418c2712d225b42fd8b5507ba0fdc3fa87f70fe21f3c44987b72c6a30e409a867b2a923aa4745954b10b608ec0b786b91eba194c350563581961c5c2fd871d072e0c94b468373025e076411a8e8b05d205cc14583cb18913ba60c18ee8abcf2514b678397125d562e1ba8373028e09328dbc183236d55e6abc8e7d0cf630c4b178b489d730e4c75c846d00f955e6629962f16a155be3058717064254768db83c526e7062c1514eb983f21c5c62d8c8718de0e34b17965f1cfa2d5c9b9867b2da630ea6f7c94f129650aa42ec3ef07671af433c885c865b25f44c0859080fb0e4c18096472bee05f426e807d1bde29ac52f832d2932296a196ca590c1e2984065838d118e2324a1583ef0e1e1c74acb83b314620cb4a99968d064a199ca22814b0286122c73d43b3871a0ecc097968c9bdf05f426e807d2bee07e4b23825307260c042fd95df0c1e5944060876d109620642298def2ada5474a4c82f9186137be26e95f703f20e4caef860f2ca21db442587350bf653bc20b80c10a860c0438b871d2d9e37bc1c68c1d12b60fbca15968d025e07640a5875718aa10cc23984d92d3937be38e96cf09ba57dc0fc83932bbe1db442787cf0e6a0c0438b8def05f2251cb2c8c2d28565a341928667025e0d24084959e9bdf1c74b6781f90eda213c449871712b650acb46832502963154219854108e65a7a26ed64d144505f6b228c5c80fb0decafb964707260c0403e8a6b14b223244638a5f28560e5c52d81350cf605f453143b38e6a07e42a1876d2b2e567c42581950ead05f63078a610e6a07e4387946d1cfa28c45378667288a299cb3d8eb880fb57dc39a81f906f6150cb23825307260c042fd95df0c1e594406094ef0eda213c425877b0f9e224c40c84531bde54741f782f912ae256c618942b026a19eca8186a71d52561ca7581590eae216caaa80ef00fa0ecc26e880b02f954760fc876d109e1cd44a38945183250acb0c86a72c6953ae629867d186137be1cb9646865b182c38b818329fa0f1c10c82a3065a37baa6dcb4d05f22d1aa4cc73529b546de3058717078e0f2410d8329054637be015942a983f0c841ba47d798de30ec33ec13528d90e4e33e8393099a46da33ec393236e133c33e96b32bce57641c991b7040e185c5d594eb07421f5ca4c812728125054a0981411dd2140c29996c12d7e22d4755896710011f5e33e86d32bce1f5c30b8bab072646dc1d096b30e7257640f989598a3a509442693cb12ab0a1c10387250e2e1c8c387940b04a2016409e948303d605ac04a816d021206823ebc61717560e4c8db83a12bb2081c38e813f290205ac19d95788cfb579c1c991b7099e5accab7851b0e72150caec8393236e081c2fd94eb0cfa1f5ca4c81272c265024a0a884b02823ba4b6096bf0cf2552a3ebd5d90726185c5d591b70cfa195428d87390a86081c39287170e461c3c2fd871d284a213c425884d11261f6c43d96bd0fae5b541f6867b07025b1c42d96bf0d760a1c62b940b04a2063c6f747d7827e5b6a33ec51b0c2e2eac1bd839d2daa19ecb55889710a6584a1c9d51d09960e4a308cc1f18a117be1f7881901965234a5b875700aa01f43a74393aa3a0e4c335961687275accaf381f90e721574ab786110c2e2eaca8e83a32bb2579c39287170e461c3c143940b2b16185c5d5951d07461c7438786b305120ce432584c72d82146c426887b10961ce42a182530d2617ec2ea85e126f65afc35e954b1e721b94340867d0cfe0fd42f7895512b20e4c3eb87948ecf161c30a46fd84261d9a308c617175654741d195e703f21ce42ae884f0f9e184437e96d49dd31c5ca7e96cd03711bf630b8bab2a3a131c14386fd2d811846ab795e72d66146c30b8bab2a3a0e8c0fc86110e721574426887b0e2e5b4cb5f86bd2a3a) (ReplayFast.packedGroup 6 0xc0442e82eb06f60e041fa832d024e0f2c4a7894b10022bba196c1ff0e6a1c741968b0d16922bbc4ac8b52824304840b5432d86021c744b68def040e04fcaf3948102d650ac190810912124edc4a942eb860201f41d9884310ba07fc38b870f065a049c1e589270b16163417583a110022bbc33d8e7d0c66258a175c301236e07fc1f487350a86183c38b870f0bf62d4c33d8e7d05d6199ca2286f50a061554425881910b62d6c1798bb096b7306c35f8c24924f0ecc236896c8797049c1008812865b0c0442e81ff0e6a1c5c38783cb2af20cb4319892696a730641798bac924f18343058301124e0e84755942b16974d3c1434927924e16444978944924f251c1798926865b1834305832d16b614749df83cf11de313a1e5c3010e3a04fcaf38399161a0dd460f942b0642215c48483cb0ff20f3c3fd485d8e6a150c306860f0c161c5c2fd871d183a255c4ad8c5107de16445868c310cf621741bd8b4b169a46dc09388011882297ca7788a9082e212c42d954b0d7e317cb298c5696971c744ab860d0c16256c2c88b0d186230743078c5101960fbc39a851d11de31040b988b702722d2a42ec71d12ae1834305895b0b222c34618867b183a0fbc3078c510e6a150c38b870f0bf62d4c8db8c4110ba317c33394450dea315c2818aec90bb195442e4b538e3a255c306860b12b616445868c310e6a2d34a12884f0d4e2d2e2648c54961b0e64b454649890a1922577cc1905f2296a454c1fd0ab9224675b8538908711b44b343b380fa0e4c4b98977190a31fc6378bab2bbe29ac1d98b57106f0e843b8c12710010ece1038c5b03fe1cd438e94250a3a21349e583a112aa04fca40816b06420424a208c4a80fb01f41c98af308da137211dc1f107ba22343b896aa80fb01f41c98c8508da05f203ec07d072608ec23496a8847701f411d83b308de20da1d9c07d047620dc30783010e2e1c3c8db96c312ce591c2fd89630e56195442196510a9214941d9885d07d20be460c8c1b0cf61af49f0968490bb1cac60e8c4118620fbc35e867b274d0ece1cb83b290871cac52f8a5d2a661494b4288a90ff207dc1fb43b38caa1cac18085fb2ca2152429296b70ce218f49c9884307d20be461183b31835210e3958c1d18aa21746204837840a0e4c38b870f18de316c41b96c3190d20de0fb87370e2e149441b8c3b2da6312c1e896a52d0920de32a81f70e6e19ec0b786a102122244774887b2d0a312a33ec57f0b0a185211dc3010e2e1c74421860f047619f41bd838d1eea5b3c60e895b169a3144a1583ef019607b42a48667064a5a349c98649025e076462a8473280254b462096af106d2bb62a48f0b0d7e5b1233ec07d108608ec23788430c1e0c044b38a31021e19f4576873712da199c586850303460f3c4778a5d05f2306a0d1c1ed03460fda4b6c60d0c160c04b43896d05f22512576c1ed183a314461883ef0196152409a81590ef21f343ab8ea902da05cc18a9401188128c6a6d8a308cfb591c1cb871d2bce259c18087170e1e07b4087867d12da199cb4683250296050c324848b15c714bc37a496d8c1a182c1809687285625a617c89468cfb1c5c38e895b2856199cb468325025e052c324815918aa11cc33e423b90860c0438e823b06f60e347ba8c1d12ae256c5a68c5318be0fbca1586550e565a340a58c550cf23b0a11dc07d10862b8c4b6807d108608ec237896312ce043c4b4423b80fa11bc38e95e703da0c044b189670e56043c32a87d72b36256c62a823b285525b603e884312da2b8ea6d846f146125b603e884308de25b24b4c72b03da25a24b6c1ed2c8e0e5c4b1872b12ce043c4b4c6550fae05bc618496798a6308417c8a6292c7593c53748ef8c161c5c194951c90870e4c5d58c5b16ae5aa4637810f0fae321c4218c3b072e07dc39b87170e1e1bcc325959b18ee4e4c190833b18960f3c897484383ee1cdc38b870f2cd205ba3ebc10f03ee0f74294888d03471fd43fb877b0f0e068a1e5c95112a650aa0b7c1350cf6565203ec393060201f4579860f15d22bc457381ff15ea2b8438b8aeb02de0f2c57b85190ab2212c40c94b71e2a105cb298aee87972b9c0ff87350a361564426887b2d0a46dc572416f95d6183c57480cb15e21cd447688ef28562b9c38e8abf284a1474427883102de2bdc33383cb277e0dec1c08ae3064a5a349c98e7b025e2bb4239952a8797199c55f87170e1e0f3c37a8ae5188e14e20b7c735284a213443d884b0f6e147457387170bf61c74b17968506f60e04572832915c60dcc1ba823503b20ba414583ca80fb01f41c9816f08da3212319c6670de505be1c9830102de18cc63f87d72c95139e20c817b0d7e4ef44b184e68faf316461387d716aa183c63180cb0a9225ac4b7942b03ee1cdc1f487170e1e17ec38e91b70cce511437a8c4918f6140c0bd8f0b0d7e210c3f7885f0efe19ec0978c39072e5a323ebc60f18c6032c0fb838d07d21f5a4b1c473062a39ea3ebc96b12de50ac333860f18c61524636810f0fae30e409a81590ef21f343ab8ea902da05cc18a940118911f5e4b5896f28561c741cb83252d1a39ec9c9812f08e631d40ac867da74254b2319c16f0cfa258c306860f0c161cd40fc83010e1e25a41c687d70c66192c3338def0cf61a8444b88530ed918ce1c683e903261cd40fc85430da6)) (q (ReplayFast.packedGroup 6 0x7c09e816b0766033ca4143b38e4a1c8c07181eb035306ac05c419f80fa067c4ba9604833f25d45d5897500fa29f417683b306021c5c3878d2b13b627740d4819f2c2e199c6ad93c50dee344469085030a6a106469294b70e6a07e42f9d4ed2895067e0cf81a912ea01f453e82ed07660fbc1808d2b1a5a080c38b8d170caa17cc692896f19e62c34a7e45f39a5634b468b86550e561c5c2fd85f70a4a1e0469085450d761b9444f85f310b60f5433d8cf32da633723c0c5311d0a560c99b45f38fb61cac38b85fb0a8a1aec42d86790cf6347466e96d3072e4e4c6798315277906a64ba807d14fa0bb41d98d2b0e3a2e1c3c08d251a2e17cc1bd8927035234b460f961119e5307e1909401176307641ba495582e633ca0d4c735284a21349e5851d021e07b41ef86552c7a0b1c0d4478d8bbe4f1a3c0c07d05da1c3c5c381ed13ba276c1f783010e2e345c08789551a5a027c29386f70de614bc3338d211ab615140ba8d110342032c3c093cb0f1a20e409b81351e16347466e965519e52d6e02380b916a7009c0964963870e258a571c8ef0b2129f61d9819f00fa25d46668a7d16ca2b8c5a9846b2b852d4e65c8cad071a080c28c93bf079a3274a628b0d8bc259b2571c9750766333403e8ccf0bee32b40fb83db2ce21fcc43d95b1197125ee1c6897a94fb25d41d98ccd00fa32e46568737071a068a53bc10f0a521cbcb65497b8a424efa4bac46d033d25be35e83d51e71255639589548fe30e343eb419f80fa067c27347878a4652ac3f887e1058e1e1ca1d44e7acae0bbc1828afa833f067c27347f187be52ac3f7d3610dd1139e03e8e350dd6139c17782ed0fde11a454e47ef860201f417782ed11a638d446a942b0e2e07e455185f70eda213443d87f1146e25b43f747f18bee0f7c3f7d5b1152d139e03e86eb09ce29d454283db0fde29fc2348e348fdf0e34b2f8a7889cf01f471a830509ce11a465544e780fa1bac03e830519621cac454884d10f601f471a830519621cac180851f0bee139c5af91b7192e0f5437444e78bee0f7cad88ca4833f01f418087170bf638d430786eb12de1fbc1828ca31312262ca15819f2b561cd445494ef109a4f2c4778c97082e026c20c8ca92ca658845af419f9312262ca15860f194603040fa87170e1e199c04d819f2c162d7a0cfc989131650ac4778c9707d6199c3078ca30a921c5c2fd83d302e63294087819f0f021f6c40c88390eae139c22881371952105c653852f090a13e23f7c96f00fa1bac71a8301119a29d4465942b071a1fbcb2e88ef14e60f34ad447ef871a1cdc0fb88cb119a50ac3078a770e2e1c3c33388ef14e60f341fb87f70fe21fbc3ed84e715c629f24b7c30100fa0bb417788d31c6a2354a1587898cce585a375c6eb15060c1465746eb85de0bb455046a78a3a5922285c50b02ea22da34bc5212871192629194331ecd18ce0fe95c48be71cd431943b3abb211ac03e830705e232bc2f98cab0c92329403e830705e20e1c64581f90e66262c4c483010e2e1c3c2fd83b316be5b4cb0b8c970cce17d41f58d5b278a14646518ca92bf21a5c57643b383f21474a12810f109a4f2c35383b305860682353c16d02e6589c64b464980fa0bc41838cab195e0c24181864900fa0bc418386a716be185ca878717072e5b4c375887e8c93192464546a780fa0c1c1788caf0e6632ac3198ca48be701f4a86807d05e20c1caec86a7196217cc1048733194a3b3c292878916be340403e830705e23b3c65885f306021c5c15e83d5192e17bc0c18ee90ce20f1c19b91ce8dd7178415046a780fa0bc418387170bf632ac65881f912de0e1c64586eb0d4e0f545af96d3192d25be1788307176a213c426889310f65af4652463383f21474319810f284a51b4161884d03924f2c0d041a387b2043c29381a292db0f542f78a8e92c71cac0f6810f0caa05ba4aac6550f11249e1c3838d19b92426024938090ff21fc16282ad241521fe90182b124f921760fc876d109e224c39a8f3290870ac48c5477da6be429a3b8c5210ab51a9e2f9873907be3b547be88510d3621fa324c1f90eda213c44987391e6518cea3681c9076517be194955a8767043ca1b439391ee0e1c4d2432d8eda19e47c941119d521f4c3e688530efa223c2ac815909461a8203ec11108da01f4196969b02221834305830112da5a62196c11105d711b4b23411180fa133c1c98af318de0bac1c98c5b03ee2eac1298c2900fa17ec2658c7f0e7a0cb461d813506fe04442308c64865b01f45d5839f08c20e4c5d5807d098e31dc09b870f0e4a1c8c38b828728161c74359864b0512316c2658c7f0e7a07dc1298c290bf6319430a85e102220fd43358339190e0f1479c86bd1895044606c897512e2150c2ae959f2942212c08681110bdd0bae1c995d0847704fc1ce948102d60cdc144407d8476133403e423b876608ec6408c712cd605f4180860b0c1a5a4c4bd897900fa0bac41b8b5885d7317439e81ff0e3a1474a12884d27962c341d08954847701f41d9884306020bac4b5896f2bee3164b258207074208ec3b88b5484771c74305860d2d222c3461c83810cf60e8439b860f18c6152461383ef0e2e17ec0f8823b1906199c4778c49079e05cc1fb87f50fee1fc43538e8b10b631d409786bf02d631ec14483370c910bae03e83b31086) (q (ReplayFast.packedGroup 6 0x4cda3c3cab10e120d6c0cf8ab3040a029c31e839704520b4c4cb818305061e1c4724c9383ee07b451b4c91a6c20be46674aa9952e2aa417d8a789917021c169476d83fa1db23c0c7250e2e1c8c0c284ff036a07aa1adc19f0c7a067c558835b045223bc012860b0c1a1c5c66082d32b42060c9e283c686b71e041ad4b21ab26345c17c8cb893bf3334551435b86b618f40cf499b90f61b921adc39713be067c384835b144a08a44cd8a9199160c4464849df872e067c384835b144a29c4114899b8e6a527cb0c435b833e1d9c1ad48e793be239a472c7250e462c34a2f825086b71c241ad8b2114590d6e0cf8229051223941bd83971562067c3848ab713be266c41b8a910e5e183c65a81f90c1608a42ae884f10961f3c3db8283046a0d6c55dd5a105a50d6e38b85fb030653f41e3828b062a0ba41ad8c929563067c3849202954f4da4a254a9199a20be469748e58e12067c55b822915060a240cf88e711ca20dc55d860f154e032c550873d07de07e411485430e2e0dec1cb8a8d026a147ca25884b10ae20643ab87f91e2a05b41fb8ab107a22a4462383c728564f1619a85aa906f1c5c41b815f28554ef69fc8cf2865b1cd419653b785f628ca9d3c105091d322e6458cdca743049ca045381824e0d3a9bac2fd16bd172e2e594cf1cc52ec61908bb1078d4d8669682fd19612a2e9039205086e482a20ac057082929c65438a711515322e17e8c8a93bf278417c899c9337277c17c899aa67f23dc17c88f09a3b1c9438b87230e1e1c7416986f30432199c6ad85e126e9324617c8c9094e30bec5384cc199820b4a666ca8505f62ae2660c2192b4217bc2c84aad8e5a53c253dccc1155a29ea559cccd1565330666082fd05f23472666cccd06224e82660cca706223302559d38115652ab654c82fb15593a5617c8afe9b5b332417c8d2696432c8417c8b02999b349417c8cc6956f2adc6d68d2b05f233326d6d33f280d2ade9b08ab694573a540354a25945636b451382fb14494e8617e8caa94572c7c51582f916014e0653f82fb15394d8699f8aa0a6bf006c01480b2a4072da447751cf87ba25ea5b4c01516d146de3169584a25f067451e50a7824606e27c9c3dd29c53df606582e89eeb0e4c1c088f29e671cac6944ee98a465362767c3210f7d3b0e0c19569078d3ae638b870f2d853ab611482d89d534a8485e8445250d3a2e04789969d0b160c2c486149cc71cdc1fb4e5f8e4a1c5c39182d32b4a265a70bc8932c5537be07d812c86b704d41ad4ce785f632da654c5f1266d318e21c915898730bec6654c378be24f72384c46d033e1c9438b87230e1e08a4141940b033e11843844c2f8e6a1cdc6924c27819e0172612c5b31c89308e02a8c1f806e4eba5cdc037275a087a586c05b04652b8e290850717352a560ff8a9495373494aa48ce6952b07cc0fc8ac294fb399ca8d49978bc20a9a319c633170925d610180ad01cd25be0e8958e92b3033c0a3805c92ab008c00f801504824d9c02e48ef84520a0c14483970465232e6968b8707ae33ca41bc6671f651fee58e81ed17091e2610c821505a91e1e2dd82828f03067c3b3c3a10c791c2630a85e105a518f611482888c672e7c17d8b628a171c94391871d00ba12fc202951e876b16043b342338e4a1c5c391870f04650ece2ef842e873b021404181ea8477005400b80d6833f067c11d964686030214b47423b833e070e2368baa8383023c0f5419f80fa070471a819f099a070a119d40b04a1070e03e81c3060e067c10381c10e3a570c11d807d060e0bb40e08ccd1332265c0cf8c91070220dc5b28cb907b214749df41c3833e081c38e823b038632ac0e1823282434d94090802e8467067c1d081c1195a32bc4c589890e6620dc5af81f312b232920e1c19f040e1c7411d807d05e2070466e8461033e070403e82f11a56570c39a84c90742070c30a85e10b0a08cc1788d110196276c4ee8837170e0fbc38b8d1d0272142c690961d0a0622dc75b8954838716ec14341c1833e13340cf807d06021c9438b87230e3a070c1d986eb076a398c1ce94810c661e1c0e0863d2c2d18ce38e87250e2e1c8c17782ed11aa5a2c0e043b58c16183403e830107421e0438487870c660c141da8a71119616444778a73079a1fec3fa87cf050e08d4a9884c914f518ce03e87810f0e182c3068301131218ca3c0c60b0c1a01f418082ef05da234c46a86338f1216421d9c3b3033d070e305860d033e01f4180871d07420ecc37581c30f0e18ccb4596cf0b2118ce03e819f06020ecc1d086eb03861e1c305860d0c663aac571463380fa067c1d983a10dd6070c38485fb0e6a150c31983b514ea32c46458c97194a07f433d954b0a36212c2ac46338c660c140ff87808c6729d46588c8b0c6632924b6c1270742504a3c3c98b060a23323c0ca8514e2571453c470994fe0c14ad543b5860a0e0453841c38c161834307807d06021c5c2fd871d07de0bbc17688d52b562a8c4698a950b22150c39a80cb2d162a1c33d81c3146e1e1c5478ed5109e212c418881910b6114435d84171536063c2808473090a58e454c41c38cf6183c54a80cb0e6a150c306860b11a623542c883ef0e2e17ec4b691b7151e0a3435e870910c21ee43ee82e9076a0ee41a981c32b8a2a5a1d9c71d040e08ec10383a10c1a0a24143822b04a2) (ReplayFast.packedGroup 6 0x4cbe249849f265d570e09f816aa71301041129389022556ce97a849725dd56c631d8488ab57347497e50a783a6076c0569423214e04aca9a55a98bc610aaad2c7170e16188aacac09505ad564e33586f8823b0d646fd4117823a001408b558f80aa187c2ca82792c0156165998b4105f62ce2abcc3d1166d55be59c8bfb07ae2f825d3c3d1174d559e39c872f1a59504e1da9412aabf129489b4f798b3a3de26e0c03b1b8122d628288b4a9b7169ca6d5465836e51923c0c7350f01324e0fa8c92985f1ccc617475b870e1d6a623c6d1188d5236303948caa8f1b14b2954ed8d1e5772a08c5df2821207e2a4881e9ebb084c7ae546f8806551a593c38907162c9aa2cca05141a11d44fd5433893644da8f9c5150a4234f2881c49d21a53476997849b22fd33c6678946f220d33c624c84a5220533a62d18043094a51643304cb985e60c3465c415f88da057a596c38b1659336e1c08bd682bf11ac0af4cc799b60df41c58ce884b7096c68e827304b247ca2ddc5bb04951c2666e8383163d0ed6a1982f3061a331a0afccf12abe057c38494ed076953c65e194b717d91c263878cf10e2e557c379866b29e2559c0af870908c213449c9889b2adb0b5cab4d37f26ad559ea76955f99e2057c16c5413a8262fd2aadcadb15a60bec56643b5840e25bc3c480e7286203340678129076a0482a9dc34506ee0cbaa95c321282d547e39c953b2895547667d84d0aa33506c5fb550d8b3601549d64fd59fc209947ea4baf975e2b2c1c68bbaa027543483982652025543613d826323ed53c638b870f06721bcaa76c7170e1e5a8aa75c1350d4f07cc08786a699e31c245d54b7996f233c266dcd27070a336aa4bcbf517b20e04607538d9996316a8e6cc5316a20f3c6225187893e124c835425ba01e400c12d906c9d0b127c9c64d1da38a099c8c346138432085416943b3a062067e21b903282bf11b40af91cd2c2e19ac0cf80ab014a34741d9821506860ed430991dd1d09480e16d945a9d0b0ed407180e508d63a1426851dda6ca50c21d9cd1d2c2e19ac0cf87090cce0eca68ed6170cd6067c0af8709239a347419c91dca39b057c38496170cce19ac19f819f1a3a0ecea0383b2a31357ccb3395c6a3072f145f782fb180144de64c85a7008a525a7fccff9074d40262d191cc9cbf09ac5cd45e1a26244fc24c91368a1703c424d8cde87670b4c2f082190e1e1c5c37b80ab015a029490182a70766038c072846b1cbe142c29c93ff2acd34762dd944d1a3940161a78ff986c60d3212bd18304ae40147fc82651ff5095e804827104ae4042804d0092071460e8c1827b04c609bc8c451dd8e3a16ecac5824aa30747748c1826723354776139825923b9536e2cf8599239553662cd85a10b4e4beaa6bc5bb0499402612d9008a98b00e49c6545b84ce516a94cd4c5094a126c94c54c5a516127494154ab8c5618b481254a981de03c481254a1a9423fb47f884991fed5286a5084a5093641aaa50d057093a413aa37c49b23854f1612c93c4a8cb011c6f7545f8c56197aa22d1ad21fe12748da46138e2e1c3c37986670c26356c10a8d1ca87707cca4d543785ee2beaa19cd2505ee32aaa0dcbe7079e2d02a09cc0d05f62f22a03d4072826277417b898aa8270c341798998a80f24f449482fb12614f8604280b89d0b3a14285c1450a154f1602993ad806e4eb411253a7808612949c6538582aa58129b9c647274d4da60aa911aa6c301047f64d0d8b420892678ccf117092b1611694648e13343438447fb958a1fea901c7170e1e1bcc0af9202a69f02b47565277aada2b9a901c6671ab50ed623083b4a2df07cca4e50f3a9da52da678ccf107a631627bac215045600ba799d56d2b662bd274ac10f03da2a561c3816e8ff72a543fd4e8b81fe122a665cccb16ae0f345bd4dad803600a405c4d47a2de12648aa43939eea0e341c9435d8cf60d720abc1f702ad3436387871d07461e0a624c1ed29a92de66248b79079a2d52665c3d9079e312a624c3d9079e31225d4d41726e65002562ca9503ee07c456247e39daa1f8ca544ba19742506c6a34b7d97520f441ee8b7c97532ea41e78d0c99872064a5b4cc18a3e512a65fc7352abe150265aca89154532ce2ef845508551c8e39287230bc20a9c745808b03d53246648831126c11a5e0fe8696961b195428d94e8914743cca8488a3088e110c9744add9e2a53b42ab469781321a5a55ac91505f2242a11fc057047d2ac610e82d8954b04dc9c2950a952314a4a374a8f8e562b72544ccb5146e0f5c5474a718be21ba23f7c7ef29510d6e0cf8229033e0d6c16c48ef952229c21adc19f0ece33041ad45efa4ea49f421b927686b70d6c38485ef163a3a5451445ef833e17bc1cb863c8fa3237c4ca82f913b11e1e3bb886e8bdf067c3dc934f042e1e1c41b85ee8f7308a414145ef8e121e1c307819f15620d6c55a860b0bf61f445448aa50bdd1e0639b8f328bdf4f1c05387170bf61c7411488ef05060b4c02c8b0d132e1e040c185ef078e1ee49d384be954b030405f8cb29513336c17c8c8e8f7308a4141823505120dec3dc8cab1966332c6618cbf0e6e1524b3047d194fe2a9454480cb0f7308a414182d3046a0a2ca8c82e90f721f4255acdad156933462868aec999b0a241b38282998311a43c34cb587a20f7451a48e58abe)))) (q (q (ReplayFast.packedGroup 6 0x59464e794e713ee141c39e94e713ee1afc0bd83eb2c7e23ecae681f92cf61514a25884b10721d5ca3d965102be236405f898eacf7101409a813713e9594620180bd08b610644f355cdab9a273ab22c31506421d6c4d455cda9ce27dc4ff85092bfe5732b1fc201024e06eaaffc9ff2ca225841ed85f7259957f62a995fd0b0e100c1bd838d06fe27f44d496d306421c5c1e18d6103c23c0422d80ad2a8611c2afec1bd040657ae4e795cdab9a2362af0c3211ac1573617c898eab2b0c444fd416f8c9619ac4fe838d02de566c4fac9a919f627d2ac4c9fb05fa263aaabc5730afe2bbaaa6c17f024606eaa97c64309111a6633c838d2a5a1a6435054ff83f22a3c3ea875aa12b0804a7f508fa11e4252a71c38f07162c8a586c3d11619536e39384f51f891fbe1eb87ee9f8b18fc2474df79f8a11146fb54d987a21ba25c8c5070a4214645c84f95888a10e47ca54d38a3e14646025461978652345f653a38196181c74f538fac5e28ba685c39d2d050ad62d382b4974f0f6451e4ab995720c2c696436b86d657f25bdc66d0b55232e4658ba716f60f746854ba7879e2e9a51dca3b05f22d928d9c63b091d19a6a6c94db236616548d846638cc619a42c84d1785460a7c2f283c69973113c9bf4a9f9972329417b8d1695032a0417a82f3152d2a06652830b14f1225644a8a8105ea0bcc54f4a8195020c2c65652998c5a0c7a93bca470702290a645cc8b05b140261688f00832b0654076811a9f870b749c7478b87561e2c14c40c78b4e031a419c679026e18040608451106612d27ded461022d3e8e03e86229f171a3cb1f4f7389d24dca3dec33f06724e4a3d6c445249e11149238f6920410c4e3d687bd06253da6019955689df178c2778430811b023422b842c9eaf13bcad4423d85b608f27a7c44f1b8d3d2e31d84e9091d3d1e96784a525553d0636896d09e7705cc1eb81a48a2f145ca714f3584e65782187c30d061e2a8a41fc4e92a99207644580808d0f161424744e58a9e1a1a0e3c4190d7e05ec78584e5107e071c40e84509e67080c0dd4f2587da04d43bf4d739ae6001a788c1d9078d3bc6283841909cb512ca6984e49dd7098c13386a494e31cb4538428f8b320a3a0e0c29f01160702762c4eb0911178694c85e09d674dcc67d431d81e60c72753d0f50d3643e2738d5ff03d5396679992769c73167c2cc85a3267137d62cc90089bb70e2cae64b2f965e0e246954d8d87e6050caf58d618d0a0dd2577d42b0c450b962af88a2847b358411e423985ca01e476282391bea3a9c7ab83f10e4a1c4c7a786230c3e32741d58f1085cb08e4aca82e484730fc4ac08f3b1eae38e47ab83f12b023cec1ff82e50552001c04a82d1010e01e472c80811d8a09542d0804704421e5c3cf87a10f821d84577843b1e8e06dc0598d8d01b2014c01b8065029e51947a0863504712bbe00382e505a2396412a82a91eae1684110879726de38ac79a42e59eae2bbc16382b105ca376a577cf571ce237d45774e7187e239c271cc43f1bb52bbe71c8eeb1d662bbc00381e707e630641a9837f1d8a2b8403c809529053b6e1bf8af295df1c94ac48aef2a8654ba759c00707e20fcc60e8c311bea0d4c150829f1d8a16147784aef87e659141c08aee9c730fc47ab8e391ce34fdcabb8ddb087e3cea71ccf571d4e37d41588f1107e2306c60e871b0e260f441d58c2d1d8a0cd4379423981e608e418e4df59ed2001a514c1f703f628a26d3ce391e96369c738876b008637ec1ca859907f6102c3fe8edb023a3f0cb3d8df51f164e8c75987691f793b6e7a5854d0aa23b6c038842d1e4938e66d38e710ed63d2c71c849b1f463f0a76dcf4b1b4e39c43b580431db60fec107874b00ae3dcab3ec21100e61d2a7d1cf071f45555e06e958e9b4f3d2c6d3854d0aa24f4c792cf8b1beb10dc7de4da79bea369a71cc4a50932555c71c4df59bea3c9413580dd1ee657846fd4f25857a3c9276dc0f101de3b6ab3dc62d0c563b6e76d8faf1f45499e078849d090318ac240512da4ce44b424c9124a4cf129424d9266ace3062408355b7ab6e0a5ab36c59b04e63bcca598d64a9d3148c0f994e8acd706141028531037520ee28788aa905f20ec4175651840602b40de543983e650e20c6c18d2ca1599e19c83c6a94b1b9ca528e62acc35a14b2ec381114a224cb5556598d8a1bdab2bc18f0da20f1ab2acfab09363d62b29c1d1037159460c4802ea99f533c1fb548b8d8a1402366c18f29151b2636486cd0b21593e01c93ed8b464fb25a9c01716a5592e010812cac934ea4789563d855202dab1ac4a5022d4fb624c840b27da58ae2a285470c5611eab10c27500d950662a48547283158769f696118a8a151c078847cac1b1d34aaa560b80aa103ab00c7a11de501ee3d5807b053205dc3a5431d8c6a0c725aec5a716b957e60198068a75f00dc05c80b3055203649d755f38e72512aaf3c6df0b3a17e2706c0931c191a0e34186b2884300642105343a6860942aefd17922b210d48b5463f8c8618fc39351ad892a46b28e0c499238118e69be8de08c6f18e431b8726abbb0f1c08386d10d961222ae8c229069d571e1d1863c8f0f1e1c08d406f812a0202036c06f000201b25e5c5a3108218b47d24b21ab8e2f2c52982f917ed2aa65908aa8ab8f571c18882fb1481571e5e182fd148d) (q (ReplayFast.packedGroup 6 0x576e50388e70a7e11b4aa255cd880610142808dfd09f14df69be8d64940f11a450355458b1615e4ae64a0793fa162c2bc845d13e2157c2608a072a8a283cb2295cd8ce25732aa2c403080a5512ae6ca1913fa101450e85250be24cae99592f709324cdaacfc1f92b3d398e1e78e62a9170d6c311546f880603426ddc7351b7551aea358558a8530bec4784451880a19e42284dcf826e373a9c0c3a104524e029b6c4050cf219ecb455349932a0bf446f533f880a269c67d89e8a6771014b41499d9e2a267294cc67b0eb64a6435044518cf611424c1c405130633ec4c8531f871a032a48dc4050cf219ec48d4f93a85e032a56ed33f117928065008cfb1359266e4cd884c93cb0f7406549e18e7a1cc450b49dd83e21cec7c949d9932a0bec50949158c6a2452068c0d108b52756301899493a31804a8f49cb923a26fc10089ca939f0f4406549cb824e51724dbc9f31e2a2842440c4191101269635d87310dcd262e0ef8726913b0deca148931113925a62d395da92631a141b9491581e623de1d5831f26da4faa46ac1830785120e078938887d3151c2a2848287230fb41f4839081c307f407044b3896624f218bc02b003a0c5a324c72f0c91204e1fa80ca8b1f0c841b983710e2a3c42284c5a7044512ce2f88942847f16e411f44538e2a1bca228c9b319f628220d0c5072ced032e2c7846111aa27642a1850913ca262c1f784051396181c065893113aa3b34b228683122a140c4e7816d039e07cc2ab884f1096213441588190eae4f2c229845112d2274409b84b3027223dc4d288130212068421c84a892d3101467d84c913c124c646a89cb13b2163c4c585071e2a2064425846d2c26277246ac46b0b1f4d242c795fc8d07100c202948a8b1f235423489d903fa24c4281858f131625a43418add13a924c699d858f91aa00ac00e80b3139e100c28489e52a8e27544c5858f0a6a27640fe95fd0a1a2b722c7c50d0a1227943a0898b0dee1b1c4db845f2cee272a284c5090b1d1a0e20184050d9a5a6a284d31f13b21a0c48a85030a1251ba2c7d31f13b21cbc341891513165a7498f86d3131600ac2c38403080a163c46a896905ea24c429b86cd054e256e11482d28b1f57342c7931f0da600ac2c38403080a14dc2fb86cd2d32256ab4ed4e726762754ae688d503fa0bf4a25969d13b957362c78683122a02b42fb895a8b1f57344ee8683122a262c2c794e713aa5a74b4f458fa63e1b4c2c784d30a6d5a7e98f8bb513b15a7642588191e2a57f622f89ca8b1f4c7c4ec851f0e5e1a0c48a858f080610144ea86cd136e273cafe944b27ba21341ea881510f6256c37286550ca25a6c04a81b7089a4e9c24c9172ad3700ac2c39699854e0b5aafed31f13b257344ee81fd08da2352ae6c6172b9a57f44ad8ead280d57f6178898aab9b57344c58683122a02b4178895aab9b185c9a4531f8abe11a44ee85f10d06245429889d50a26100c98f841908ba272a4f0c9a5026a23da2c7c403080a1af42c7468393c257f434195cd08ce2772341c9d903e61cbc295898b080610144e5944b1096213440c93cb10f63c54a5b89d50d9a26dc79d843f0d0557f64f089d903e61cbc29581930da600ac00e8403080a235405988a3289614ec42686cd279657f44db55cd93160bf423088d493c3262c201840513c20f5c4db86cd2b9a272c23189dd05fa119446a55cd93aa14ac4c58419103622024f0c9e113ba064c015801d080611bc05982e493c3262c17e88d513c211944e549e19316180c396852b080610142a4947313aa1b344db8a71113e552cae689e08a5f14bcb22424f86d2093ab47c0951e755a3638684bead1726bc67d8a02ad0f100c1725683919e33ec46d567b8e6a1552b28d651142a1ce450c56518e661cd4509491b921a33ec48d56458806101470e563fa90a3b52afec0991e755736202867b0cf2269467d89d0a8df539c4ea45318a62539a4f0c4cb13c11a0e1eb86e88b1f26dc35d86cd13a9096ea37858f04b60a241a195fe84b751bc2c7874529ce101412d834327ce1acc341868508da117cae695fd2c7e0e241be88f2ac7f1014942929709324a7a12dd4e7098e117cafe944d04b557f62018405127224dc499847508324c522c7c10906f60e8c19e839b0b1e096c49d88eb2cea24aaa37c1bf28de57f41d195ff8e8a1acc38e9542abfb00ac00e86af051211b411480b4aa7707640e881baa8df06fc2c5802d28de080c05681bb289e07640c1944d2bfa1abc354953aabfb162c016834f069a0e6c19755cd91aa23dc0318930a8df1d14a7386230c1e131ca37892992520c2c17988cc9253231417c8928ab2b1bdc38b8622ab134ca424d9176956b125c2498fec91832ad446054e7830a539a9cfc5250a1a28424b4c8d512b60bbc4c548c992d2232417688cc92d30c144b4416f923205bc99dc40311453bc617d898e91f707fc1e8933a82df05bc0c289f7030626ec0ed816d11f627e44e78ef111b202b44b082ed131d3bc639e81ff0d7e4e7c77889e6a73f100c22d860f2b1123eeaf5846f015a27ec4b08307139d05be4e794e713ee4e7c4fc816f13fe144caff88d908d256520b7d63f11f64e7c4fc820503760424ae686f903ee10140b755cd8e6e564c4fe539fac7e23ecae696511376589ca0089a9139e57f437c873d0c9619ac4fe939f2c89) (ReplayFast.packedGroup 6 0x4514a2185708f1f05ec2c585790ce2071c05f88e70e5600b433a89f90a3e24643c785f70dbe25849a990c1015a57aa3c7c9f90d7f032c33bd4d9278650ba33ac9f90cea273c95846758d7a100c20f89cf258114f637288a710a63e4a20fc51f086e266c5da402d91ce02fc292802d083e032c228936d0e561144b42965d135d1316a4890e925d610fc86d441f91ce05ec0e380bf005a14f4298858b0af219c420f84c50195107e29286550cf219d433b867b124222e42af841e898b149432a872b2d0a229444996ab07020e4c4d684c5107626aa29ec5250e56246c4869661019500b605f852511ce19542c5857902f619c4016801d080a14f43c794e7265a04b426686be8f1f157c2028cfb017e149447386550e5605ec29f84d1027e032c228968514062294449950b06f64e8220fc3f908064c8497c930f0832107c203878f081914f605f852511ce19542c5857902f619c4201853d26424be421b93368a7b101405f88e70caa162c2bc817b0ce214f429b9687036e273c8a6483b8a4a1af4201840508ea20ec979931b107210dc44f86e48d7f071c47380bf123a246422880ca8c070e1cb5844518d7a07fc58640bf82f6101405f8cfb1412071c49188e713fe235c2288a11116a22ac23a8a17107a20c4a96885c88a305ec4ff81c71246235c20280bf19f628242a386bf11ce11441f585310c06285c4f987351209235e28194e7273d02fe0e3817b124627fc05f8a170a624e7c0bd81c7124602fc50b85311422239c4ff89b308ba27cc2288f0b107a20c446b40bf82f6071c49186bf11ce11444ff83eb0a86154c39a89171422141445a8a0911f2212c42d85fb120227cca37845f017d240628288b5141223e4480884a922f239c39a854302f6071c49186bf08a20faca7386030a0627cc482c5551096216c30389a08c0705ec0e3892329ce239c2988a170e6a150c28186bf08a20fac4d085551096216c22f86031435235e4e288d6920320e478548f98ab207e426489008d7f100c20286b50d7e375450848e9812a5a1a46bc4c11411217626689008d2f14ac29389fe838f071c34b802b003a064c05996868d2f11ac0e3c19302f614fc0e385cb880614be6d892bf255e10d4966417b91ce05ecb22850310ba14bc2e588d70d2d172e04a80cb03e20f3c1c585ca8a5f21740bd96450a061a0c0b684051d9a14bc1d488e70056161c00e88e9012a02e40658737079e50e449d8229054e0b32474c69702f6235ea4a868290bb1a5c0bd8683080a3b3429788d708da2414473891d01b200ac00e8405123e525405c80cb05f61d9c47484d1071a33ec42e890c91af235c236891e91af0bdc48546978d2e10140bd8ecd11811a5e473899d005605ec00e84051d9a02ccb2285030d0605b4297858b0af2161c2c080cb03e20f3c34b8109286a237c182969106163ab449d4697879e07c434b802b02f600742028ecd01665914281868302da14bc46b88df26a6526a46bc4050132431234bc17b0d0605b429788e713f2236439a8697038f0f3c065417b932a071c0bd88f908d61174015801d032602cc28a840513ce235c04c855f13d211d487548f9932a05ec28a81c7083211ac0c9802d0056007420180b30abe1334871812d013227c446c417b932a05ec281850d02dd05ee0e388f902f6032a47cc9190a6a05ba0bdc99502f61afc0e388f9122d27a622e84c113d123e629a88e7099a117423484c108d623e423a94590622236a47cc403080a138c98a883d083220c44f4952d11f1245e4ca81c7099a00b400e812d0abe27c420c845d122d27c6201840525ca4c5424d9166933b1cdc065499191ce10144c84995933a11a40e3c1c70e82265423688dd01960c2ca458938932b071c4ca80cb0a0e50bc42588391e16117c35f85450e820fac47389e7116a4cfc33d89f0932b071c4fc850d08be27b4b3b899493e31cd4a17884b10b617ec31149c588ea58e24c8c6790cf627d20e3c9c5017f239c20281c713f6284c506899911c622d42a1817b017e07f4502876d19f6215c4d88f2511ff132447e41c7838e23fc4fe934902f61afc2a2965107d6239c20185070aaa215c42989f110be17ec301845b131e233405e88b503fa260c4c88f25099223c24f8c6790cf6260c17e933a838f59444f88601038e27f64c982fd11b927c65098a0d034226624e2c46111fe2714300860713312716b2881c7133b28344c9898d85f6032a490c4050cf219ec50041c79242141c0e3492187d6239c9b68cd113f123feb2883eb11ce279c4f689ef13d6150c45a85050d7e4cfc2aa867b10a6217c301898c91cf100c4fe8a07142a146447388ff12422864b09884b109a20e443d899d138a287453889f0933b24845038403080a1b344ce85372a89267620284030d9a283c5038a15124228644fe85192c26212c40c899d11cd28765038a15124228644fe85192c26212c41c88ff11ce100c4e789f1943a551c5078f0b08c227c2490c46d11cd23fe473846d124223fc50795db140e28540f988e713fa146450c95f3109620644cec15f28de26744f848ff8806101436689c511fe281c50a892103e627f428c9405293923feaed8a07142a248447389fd0a32100c20280cb285e21349e595090a721b3434189c525920764a239441277e23fc084837b286154265038a1513fa146404a84032a11))) (q (ReplayFast.packedGroup 6 0x239c2018405137e1b3429c819329f25b4c4e5833507264a02033c1c7013e00b4473858b0af2161c2c08403080a0254224881710a259ec4df96910d9a14e405687d0803b1b4c04f8403080a019c95c9319058a100c202809f088a438405f840702d2185c016802b003a0b2423780b303260f943f4879d10ee32642fc91b90bb60b449124067817e101c369809f02d2185c016802b003a100c24d8067228a45ac2229081058a0b2423780b303260f943f4879d10ee32642fc91010bb60b4488a42c98056007426b4067817e1024203809f005a100c19d83410686019c95f925f237e0c6c15482c9062e439a033c09f0806111403382a9062e424416590c2862f06dcb534067888a027c0338403215a49548c7831701b2408c02a8e5e80cf111405f8409080e027c01688e7080603cc31a831b063e46a484891950f920c5c3b080d9263e400402a8066813f027c0e3c46902d1027e05f809f034b140c1f5964507f1027e05f802d11ce100c20281c70d9a26fc39a8555109a4f2c2318ecd0d0624440b681f3013e10e4a6a81a50ab623d424d84a5099226f44099514813f101420186cd005a3b3448881f30d0605b436288e70e6a155442688152796027c0158587054e05a4015801d05ae11b4059409f880a100c3668911004a00744a995132d4e027c851844d05720692231c1c702d25694ae641c782d2117c0e3441f88be05a20e3c169005a239c0e387350aaa213c4498463137227ac20f85390a6e032c36384d90c965b4c4d384e18cf60e0435044d98d8e3eca26bc46d0169107e4738735017e162c2bc84d70ce227cc32a86bb083e4be226bc02d137205a43a094ba88df11b40b44463883205a4231846d11b9118e20c80cb05f2264a0e3ca0b083227b20bdc8e7070e19ec0b48617017e00b420287350aaa540cb0c9675109e04343e78893253257ec3508eeb0f86165c24e84a50ea2378496c4169817e00b44738403080a05ec4e186cd141a151428684632ca2284c237945919f626c41f6867b0aaa212c42b816909ae136420c885b13de17eca37845b0992238c05e88fd03fa3c920b4c8e7017e05ec231965114261014201802d13861b342379459141a14342aa884f1126138442688150f9e33ec4d881c725ca112429b80950d8e53e418a80cb0eb60e0447e928102d23b0a237c17b080a11bc5028cfb1362118c5099651038e02fc201802d13861b34506850d11ce155442787cf11261384976853729f20c543ad88fe89c3101467d89b10cf6132447e8135070e59e4350446f82f6118c5099651038e02fc2028403005a270c3668a0d0a1a239c33c846f0aaa10cca8a884f11fa0dec418882b096a12ac0978109281111be33c840508061b34506865514361b1cb6989b1138a20b44258f9288c705ec231845d13dd118e0bd8405080600b44e186cd141a106423780bf02f61014201802d13861b34506850d0abe4c520e3c0bf02f61014201802d13861b34506850d11ce247c0ba84631426071c4f784190982516450284e1107a20c4266952d11f9071e0bd846314261014201802d13861b3405f846500560074059855f141a14340e3846f89825162231c17b080a100c01689c30d9a283448f8175017e1434473802b003a154c39a94250a72212c40c89991e2a27bc23080b311c6071c04c90d50936156a1fcc6970a4a235c49142e5a6b642ea0e3c403080a4c54976843921d505ee473817b0cf219ec4c6898282f7100c202817b0d9a071a0bdc53101960bec4a3817b08de239c39980bf07d61554427889305ca032c05f83eb11ce0fe4231853887f30fe4966864b07ea1a822dbd2ab09324b0a298c30701950fae28c850d14150b9630f817b11ce1ccc172864b0a610b9630f85f505ca05ec1f545318d3e225c429855508df276406543eb91ce1ccc2c585790b0e160437c853901960bec1f586c708c65a442aa96d3109e385c4a7446381964d149a7940687d700b44c342e582f6239c39980bf0b1615e420184050ce20b94366939f0a6e0fac50b8555109e224c1fc861f0d4a204c2e543f9880a4caa1f5c65519510b962c585790ce2239c39980bf005a100c4df89c70a3e19542f8932725fe4cdc20f85370d6a57320bdc02d080610140bd80cb05f60b94366898685cb162c2bc8671017e239c9cf89a10caa17c4472417b82f6071e065802d05f6261a0bdc6c70e86157c37b40bf817e27ec77880ca817f00b44dd80bf13fe1b1c20284030d9a1d040658fb30dee192c4e6850311ce1cdc01689bb0d8e264429a96d313f226a4a1783811cd902fe0e380bf038e00b44dd88e70e5605ec20284030d9a27dc289802b003a064c4749687016611bc4fd89dd0195071e01689bb11ce1cac369817b080a100c36689f70a2627e429b816f1b76213443d89e529e505ee20284030d9a27dc28986d302f627e429b88a302de02540ba89e5287105ee2f889fb080600ac00e82e5017e064c23780b2817f157c0b7402d91ce0fac0e380bf0e5600b448c899102f614c44fb851307f217c44fd846313ce2bb4303898e87f302fc01681c702f6246429889f70a26273c680417b805a26440e388e7017e1cac2c5857902f619c44fc851f0cea194c326878f0d7e147c2a1891911761af41f583f9080610142f686df086e11145da884b02de4ae495990c31072216c0db947b0b6e) (q (ReplayFast.packedGroup 6 0x135c4ab427f8c2609fa170cdad08dd09fe170827f055a0aac2f6427f8892086c10c828d282e085410b890712d6255c49784d906ae0e8413f43578b1a15ec2c4858311da25ecb49858b12960dfcacb42e18af2118c10a821905c20b4c4b542e1842a0864169846309f6150c10d8219051a505c22483ef042a085c4ab890709b207fc39e817323a247ec1708357039a1fdc1fb837b04fd16064ab82f9118d13ee231821b04320a34a0b861312a1118e10d8219051a505c3188219042a13ec1e9918b055236b423144fb88920bb448944d787a611ba146c44909f6160414684d70432172c90945818b0213ec318c4490c070bb44da45cb8432085427d84d708920a34160918a8b03160410d82190786060c27d82a91b59160626b846f09f5135e2c084fb0552086c10c83db07be135c46a89128b0313ec22482ed13c513ee10d82190b02184c4be85cb09f60f741e18183120d172e301861312fa16042bc858d0af616242c185cb07425a522e5c39712960e8c4bc837b0e6208540fb85cb1119180e75585788bdb112410a82170432462c16d91848b970fe43fa458b8436085c1cf893089f713ec4ab4587887641422c0c61312ad15e610a821905a624bc224453d816211ba298c215042e0a0a1abc21b042e04bc1ab894b072e0dc2294c8d311a20f3c45f44fb87a2254226cc4d9120e0f3c4a844d9879a0f6448744d792ae278c1ea89b4896725cc4ed83cd138112c641788aa889311243098945095b0864aeb82150432210c8d3446f842a0864231908d055e462a231c2ab057e4282224c613128a26241e683db130a10144cf441f8e82596220dc0ad0f11101610d8219282d100e39a958687f319ec09a877b0f9e224c0ac875b0d420424a9443eb878e0f0c2f28f00875b1aa43568726872706dc1b0c08928fd0d7e15887a6862f128424d92968193010c064425b83a6076c0dd4237a95640b431a906a838f1444294851d1a9d06960f981f103de2a720b7c1f30a4202645534169a6be1e22065c8951641027e28084fb0d8a14fa012cbff16762fbcb178c04803b032c012809f003a0bec4a3401d804a007430b95c7280d04462d1840a813f14c4012402b956a3fca012c02b003a04440b480250b020944065846d050e1abc26584cf08be027c38b9542813f1f440ff873d0aba212c40c809f2b2e00747d995cd072614dc1ee851f1182096c0b74169803a133c26589fb142623f40fc802b13620c5c50281390d020074088809f01961cf4acb855d2b3e146442693e5102a106c1fc41118056027c00e81c7022205a44d88317034a132c50288fd142604e40fc815d0ef21f34a9882371331044600e84cf0221071e00e84cf0056027c00e8317099604440e3846d11fa26c450289fb1426339434081f90a32155c42787cf04be0d820e3c02b06be00742658317038d0d7e4798063119d071e04f81c700c6236c46f88d9119a07e428c82370aae1f54a984111803a132c18b802b013e100c20288eb127a24ac49b8935127611b41f681350a8e1a040fc88c508be24cc28c80c10aae213c42588310f9e1d5c4e2835f019624e4a2486cd075a24b2015c01d0736101467d83eb140a069447e8137005624f4065809f003a132c4fd8a130e7a0c2ca3688e3123e107c00e81e10221107e04f8975289e548a1f5c02b02d3032c236892882235134088402b81960fac015846d05522322015c1691426032c1f5809f2b2e0f3401589c287d700741f583f9ab8e25da1f5c63d003a1d147d1431b8d02271204fc09f0636032c0d2846d285223f218dc01d099e027c56e41c7917a0bd447841a5899e007204fc01d09960694236831b07d6027c0e389b087d7071c4d7409f86360c5c1f581f9013e032c1bf89a3135226cc1e886bd0a3630da1f5c1f9013e1014065837f134626ac4d48631288e26b4766890c872726dc4d0431b834a11b400e837b0d0a0b2406583eb013e0c5c1c983f90636007434282c92b8e17c44c082ed13410c6e0fb809f10260c6c96843f993c210144df89d51406285c4fc854707a20fe453885f1256e227c96384b12a950fae4f08389034a11b404f84b3125a24ec4a194d30ced0e4e00e89c3140a284c4fd8a1b03f258cc318872f0a361af44268a0d10f6573438586b30c96273c373431b85f6261c4d086bd0e760bec30f93dd11f63ba4281899329ce242a18bc4c700390b2639f8782834b0694065801d2b8e24a20e3c37f0195069646480ca813f032c1bf809f06f60e245a5892a82f7206478a409f86f6032c1c4809f0057007419095e103b218f4015858705460f0a04fc3a9013d05a6265801c82231a141bb40bf83f21cd433d81350221027ea26892d06422272033c6b90d6e1e52016c67b0c05007605f81c7034a071c04f80bf005a239c2c585790806101400e867100ce14dc29f86cd2b9a26fc4e386b50e6a195429e931b25d643a424d81b722d900760168169013e00740e388e709b226fc20f967b1372212c40c94b7130d019e201840525ca4c5424c9320803b027c05f802d0806101400e92e5262a27c4203840906760d0c92d91bb25760af418d401d8c961b4c0e3809f017e00b44738403080a007497192e9254e0b1403390d1059259ec427882b095a03c40cc803b07ca1f943f587e90f821dd43ce8113273205ec8d5831d06721eb2164c6ed005a) (ReplayFast.packedGroup 6 0x4742d38539032606e4a7b88c502aa22949c4411d8186083c71181550239030e0618d77041e09940aa83911bf509960618e0b018604240f488b91b85083e061820f1cba0e54061820f1b8635dc132854f0d261abc0f48e81113e1294a62454f8186083c1328dfb2aba382c1c8814f0aa1083e1ca82650d02369c2a7820f2aba3be22a7c3950d02369c2a781091df1153e1ca81e91ad50e561ca84d59b2222e46b884d5018635dc6c5854f0f3e0af464c454f808a2014a9244d5894a126c6dc8f071b410e5606182651bf60e542a5854f09aa22e445a8d510aa209cc26886931d31154672e86811b4e152c2a7854d09a214dc34986af0da633a474044d59bf6171413280c3029e059c45a8d51072209cc74b8fd2872339742cc850b1cd63c1c7d78e811182393a1acc5a70b8a09cc9d680d90b4e152c2a8839504e63f4c3cc87511bc90d563cc87511bc109961aa8eef021237ec13287b486ab030c7298d850a96153c70d820f09a2053c77783551e1e04766fd811d117a3f4a1aacf191df6126406382731bf5083e34980371bf60e541398e9883cb28b41c58a2681871c640618dfa82e30e2c5be40c3918e1dac26a82651dde075c0f288c709aa05ac3b58265117e3c1c7a2835904ce1dac0aa85c5006a01ac3ac936f1ace0d4c061859506723b8a061c0f1080205541ac82670b8a00d410783950d02152c03587590ebe1d8c9b7874b0ee61f644378d672ae2030c08983910b9e0d541c081710d3a22dc58e48bf918e1dac26a8d9104cb075c0f2816b06b20e54783854b0a9e010c2cc88cd1b0a3684132849b117e1342466c04303ae07940b583950a96153c2e2826709a21a4c9f9886d0ec2201403588a102aa126c77d423d87fe083c03f823c914b03bc07888a5086e3eb2464c7511c89231e19f87198e221c643798681276a369a462ce231c5e10dc72148c18b46515245ed3ab117922fe34994df081522f601b805304b201aa45dc26b056922e63408d231b4d22d645a8043007235c245ace23006a3642455c0431f79227e315862d113e39aa452c54f0a9a3b447698f86913f3ebc727489d8716338a3d2c1372b3d1a0634087a5086a10ec7ad45c580aa17123d2c7a51f31225e00a9394911b18ac3168f451f5e3b223d2c44108763cfa340c54d0aa24f4c3408f5b088e377a340c4410886380225bc68129ca218c25b86350f4a38aa440c27104de57a2058d49f0161194e583865290ef3abc56083d11585218e34096388cdb0f449df46658cda19942c8485d85f20c2c5e448518c5a167436f85db0cbe220c3d587c10f15210eaaa827b26f920ee2d38045093237aa40dc81b0c6120de0c78f40905f063c3689537091a0f1a416c51f2be5024e04985e705451ea63d48bf0902f0804a0a81b881ab035401747a985f22f1a387c0a928451a6614e8d5f0b2117de39885f707b65822189c0af014e051215dd5e328010006000800902310abe15783130575198e36286f28ba7181c7be41a9810a06a22e8c71d0e1e1aca11fc7a9047d159e2e985670ba112c623a8698863712c418d401d803a198a409c01d2aad1b2600e86c890030074577418d803a06323fac01d2995060600e81808fd7007485347d5803a523a3e8c01d23b91f3600e8f748f87007441b47a7803a25523c7c01d14f9048600e81208f1300746ad4783803a20023b2c01d1cf51cee00e95348df70074a8d46e7803a528a35fc01d29111ae600e942a8d6f007437d46ad803a4f3a354c01d27911a7e00e93668d2f00749b24145803a0512017c01d005d164600e85908d0704dcaf644918c8613ac2484677887e11148f4421b8436085c1cd89308ceb03bc3168f5c8ca7001c73982651ca119360ee898a8a5307cc294464983e6192226cc73509b118c628988808c271cc4a6c4603808a2d72284c0450a1117b61cd95e08b97190c762458d9f3e35ca2c5c5a71be916260ff8a288b031cf4ab3457b87da56f22bcc927153514f60fe8aa68a531cbc77444fb8e5e58ea26cc3872c6d12ce0f68a90895b09ccb5c44678a8e218a20dc6012c590d5e31d8e4a85db084462642e18a4e47ca146c2732a1906860f68a8e81630dfcaa4401b88920b841ab80b100360a34014858905de0bb4469846913ae119c21789c92a8e06844e94357816211241ab84670c2616021abc21504320b4c146801b0b1200a4217954706ae112410b821912ba259420c920f05b6478a058c4ad0162006c20d84d912e512b61ab84ac85c3086c10c828d282e0b8410d8219051a505c00d84490836180c4a844638f5a42aa1abc46309660d5c26cc44905f6255a259c35705e211221abc35708c6086c10c828d282e11b4259446386ae106c00d435789b20d5c23144d988c6112430982ef12ad118e23182150432234c1e682d3118d135e09b876488c7086c10c828d282e0b86468844905f226d213fd5bb070e0fe442740b18162112417c82fb11c102c622488d305fa276a00dc6130162006c17089068163006c489821b04320a34a0b861309b1006e30980b10436086414694170052006c13f88c70a5214f213fc27f08c611944ae821b04320a34a0b8951089205a44b2846f8a2a59da231c28d1b5a086c10c941709ae26d426c846e86af0be422440b188920be405841698e8652ba058c0d902d2086c10c828d282e26d4014801b0162)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16d4029803501de165c31683ff00d21e443ac80711ac50cae04383eb053d0c1e9f0949486070aa41e18901060e332a0a0c3030552591c46d814106060aac13e832b05560dbc40b84e711e21f0a1b7c2a92ba61df4049832b05560d0caff86eb10fe0dbc38f48f1858a0b0c84481551fc5236e18188f111b5093e2de824e91e30aac13e814106060aa419582ab2ba60c1417787c38f860b1c38f813a8f870aa43be809306de432a182c01b0e821f0c31142ef91e20c141778cb107be2d7a478c8f911e121fe16282c31d4d0cae19582c5058642fa0a0c3030552591c155827d00920c0c154890b2ba6117c05a94ad003e0214041808910fe08d400381410a5e06dc09d890d8562483421b920e8283064c15682c52442406c9149233086a166401c922f036a06dc320911b02aa139c7de850b0282129491683572469242e181963c8e3f412438f92d0865742d4163927c86070cac18182a90efa024c420d4b906df0b1ca66432b91ba0aa400d84610556012407180e50656022421780b90afa4f44485432b855609f407280e3009211ac1818235000e006c154852f0602075c19588410d3e052c1b780a30a7e0b24268432b85520aac024830304fa14bc18085ef055609f407280e3009211ac2368303046a001c15481d70fb20e54195857f121e009c051890d065e17140a681610a7e14e49ff83490dda14022e2c4bb0b89243e155804900360aa405c802f0242048cb02890f056204ee09d92d0921f40540aa910e8b8b027c29c43038556171416282c321ea11b406c950f12de3f8c129827d217e243c1a190f90d36436486e803900aa5634181490f858a0b0c85f908928624e12480c90105e2243a2e2c8dd01ca038c230846d058a0ab411a800705560aa413e8911014617140ec81ab030650540e089132c0917161558049058a0ab411a800700360aa40eb87d9028a1a5c34f832b2c0a1714489d01b26d221fa488c2ab00920b1415682a92a0202e41958085011221fc91483f512020bc46518b5f121e10641ef8eb727f23312480c901170d243e64b83d316bd243675b93f90a75242e11a800703ae1a7c1ca49078cd6241639f86f292030f7c1e993bd1a5923fe38a870b0d6523f60da81af03ad23ee267869091e723cc1ed83d9172d23e61ed8ba691eb00d4ac748f39a360f7c5c148f1946e0f7c55148ed857a0c24a2d48eba966159a474c26d04d6411a46bcd7f0abe0b0622d8470857f166c6f0886f0f423f4a155c2ab27b20aa416082ad058a4634780857d010e0a7c73b88d711ba0a0c15f80e5072e239e128839503065402160c2ab0552469c158918b0126468421b919e857f3c042be8087053e5b34ae98623016e239ca5642bd80a616d413c80390b321e8c2e682ef2b190aae46e82c1057a235c15f82830556036482492d1051a4ada155c2a92ba602dc15596cd1e02021ca5686230afa0a7c473c0151c3e4d2a155c2c105560af490948e380a616d474942bf857e0b0415e90ca91af0a2446b828911b50cae78080870afa0cac14f48e1844a094246fc39d01690cae00d802f04a2061c19583ea91bb235c46dc2a92c8d23660c081d691af11b4a8746f18d521bc2469c2f91831234652f8a5b070229b2467c145097d233636484f8918f03f40a648c594fe0bcc54e48bf8b4a3cba45ec5d50f2922e618688b785ee32c245ac3f519c1229636484fe8317062c44fc187005d22368798ed490cf074ca49484187e604fc0eb483b9d6e4dca38fd27d06864b5434d8337248618b49578039298a3a1424c92cd258e03ec95b80390d36165c13d93fd10861c7c25790cb091610e427492be8f23084c00987550f221f242ea831f07520a823ecc05b00b2075a3dac273018d04ee8a5904904f60dec95b80550f1e1d643b1874d100e21bc4339555095e1ed4957844f0b6604242cc8f1f27e63784252849b0d26185c96a92c71a0218ec268847127fe04eca1847b5a0921e3c3b18807255e128478f478f84f6365a2e4c59726d50c0e2cc85b32aa60c0c2e447738776075a3b5c5a328d11d7e13c85b51b891c9e252884127d2044238fc14f02aa1a6c8a5871f02221ffc3a89553256d1c7e24c849f258e519496647198e321c7c8ba849f22a51c7e249849522b51c666a3917a8e23023c0eb46b78d7a0f5ca74469d872e1e3a340c42f085a178c27e43ad8b42088201ec03d0759190601e8d0a8c7f00f4a6d4637807a3f122e7c03d21290dae01e836a8b8b00f47384551807a380a0e0c03d0381153e01e8d8c8a9b00f4745439d807a0e722a5c03d0c7d135601e8636872b00f49a14391807a391a1acc03d1cd1099601e864081ff00f407f4225807a502a107c03d0d6d07ae01e93ba83d300f49a041df807a1c9a0ebc03d03d504760f883cf299e5102061c2f305ea2a6201ec11d03ae00f406141d789aa35aa08ec11d041e030c137803706f6077c4b4879f0ec2075c0f4814f2ae63e0a0f4c7110e3e08920ebc20f018609bc063854d0a961a046d385370da604741bd87110e3e075c25281e9029e0896359940e83d325a43cf8761006e55cc7b68f191c51077e2a6854b0d02369c29b86d3023a083c061826f006e3d8444685a5044a1e7443c86590d3637ea0ebc62b10750476061811d021222e46fd81e906b2377a08ec6811b4e3c1c10780c304de152c0eb81df0a9a) (ReplayFast.packedGroup 6 0x89611a822494e31ccca90407b842201ea0c3c1872bb90dae1f9836a8f47099c3d146fbad9e1bea4f5c9eb0a4a2e8a516d50513d62e4a514c2f91671272ea8389cb0a42147c1c48b44943b0e3c55049b9937231724d5c9ab175d075600d81d4913b227466c83851a31286e5408bef14960be45e2464997fe30143248b3a91d323a47fe82792349283e653832d195d260e1ba96cf0d3d25964b28a0e923b260c48e46e780361b9c1784a199ab217e24edd3bf13b5246624b891925e5279e3db88190ba652dc14584170bd1260e4c189e7277e2f848b78b3893cf2cfc5fa8be502e6279a50bc29d05a528566018bef071a2b5a509c38b07122c0a508c38b07122c924b2c96507120e3c6934a0f97ea303c1c68ad8941b411413c92ca9417256435f4a098e5652923ead6cf0fa9281e9cb85f8940b300c66d8bee940710dc94841018202075a500c00704be36024ffc329078926364c68ad693fb097400349fb87120df458449f9a06e09e494d49f780361cea4facb89070a2daa4f9d51124f50d7e02985b506bd27c68188445207527be3f5897493db27bc4f649e997c22f441c08be89327264c591491f923e2b7a4c7c98f13d127beab783dd079e2faa4f6cb452af22ce24f5c5270a56350a4f3c9e72ac207c429594d0855f0b6c15749e998222b645ff8bf50fae2cfa4f3cb6305e62cfa4f2c6f913c7198c29c49e198222cfc5fa83dd0a5d27764cb801f0465075635c81d493b750ec59c49d993b23f7c21b8fe293b3111421c906293af023c1534917a65a245ca1f871893ab051402e49d381fe18da4e7c279139b09ac8e2406f80de24d24e5c51f0a422e2a4cdc72f1336512a4e4caf119020e3462c44e589ca077a409c745102526d64da8af08a530f5c29449b595ce2bdcb178abe93672b9c57889b31369271e3a086f6936326c462c4091812210b20f5c1eb065d27163ec824c9387028c054802e9383267c63649a79382268c4cf89a69383268c9df89a6937f13ac29b407d828201f24dec1490fe926d64da93be93770f5c62049b996b20f7464449b7879e38c24dac51f15ed26ce57b83d115c926c6b318c82935f048c095802e935b1cdc3988c889343268457349ab935631741c48af493570e2c1c78ae68ba3182c30686650ba126a611a824b044b001c11249a799062bc46408c6d0fe22d524d1cc5918ba2b9c62f965f18a526860878b4c933f1464af8499d8a0e148459e499986420faa4c1c51f13050efe1df8101065d265636882fe93272fec1c18ce0932340dc94d82732331263e56c8bf506fe2f624c6cbef06fe2f5a4c5c321124526262938b3e930f148428c8b3a930b302428a8b3e930714ac59f49818d1616fa00ec01b003a1bca4bec0372a7125ee250891a92f32d0c59a8381167114162828b9c92ef1a7c34b83a691c7099c47146718ae615fc3384951811213c421644d58bca0a821eac4d512a22dcc1ea8b8a92e70ae4851496b803600ba4b2cb2d1639255e4ab94cc92c31d14409953f0c461acc305866492bb0a7c38f81c086ef1a3c0a5837706623e2a4abc43f26a92556150829f0aea005c05d43c187e6052c34781d70782077a4a9cbdf17f60e0460b437986420de2090c207024250c24a8c3cd07b62dfa4a7c877159113561ec83df07a633da132c4d504ca0d324a5ce9100d9251e1c78387148525160aa84a5094641424a1c15520e2128482b41d58bd216420b5c1d503c605aa352c7330d4904a6044845a824304a40904913925a06a602381a883d70fc40ef81eb1225210638a8840927b5144359868504a11fd605187f4908317a4420493b8da2572249cc39d01711c7e00f871e926f152c9ff493583aa079c07349338fb20922498c92d073a0642497c681114524b607280e303ad24ae1cd86650d6524a6342839b0591249e03493fb2aa5248e1cc9480924314fca38491f86fe2f7a48ecb4517f62b7c60b897b1821246e3be93369233128438c49178e32129499649138d961642272c4e50d161642488ca9d150e2a84b0d8a26921f07e4513490d8b66596a485c0492959240624d84a521dd23e607f93fe91e341fc8458499210523b6631916a91bb41fc84484372101236e46d84a109464a2a46dd285094a4a7a43fc49f2271210634686890b211f0e2f181de8f2315d4152477d894a128c97b471f804e0532375c6ab0d62077a273d0090aea4f5206bc08b01ad0dbe5c383d319e50bc610081b885df1c4c3928622858f3a949018f26858b00d46df42b19f4a046a09dc13b24f90aae0b0816503ad050646e82ab02820a1a156d4ed09a10aae15682a905560cc417782bd05610b0ea4a9422857b021c1958183053d0ac60a082c306de139c17882c725a20af495742ad82820ab4375877d0e3e0af490882b125a10ab615682c523a648cc80d82bd24411df682482b120291c7e90682b1255d0dbe82482c71fb50bc686482bd21810b0e16282c31fc643d484f90d9057b23b417882bc85df05041778286860f241c38a82c886071b1c48342ef85520c0c236830508be02dc3be937f05de2102181ce3505520aac198833f067a08ac0a080d9060e0dbc3be83030dd602e4044890d25a24124957920324251bae8e882b123c90dbe06c825302820aa4049832b06de2102273d099058e47921b7c2a9058a0b0c87a8fe3211243e487390b1213e)) (q (ReplayFast.packedGroup 6 0x2c62417c1b111bd19060da81af0c8109be137827b23890baead5943d22e212648ab42ad8d9214020b8c2ad099e0ab400d81710e220baa35bd5a51f650f6e47889012206436a193c3c912f10afe60e948d18a105ee75b8c4726fe05ea131c2a101260a7c2c2802705fd05c6182817082f7063cb2b8327132905c615684cd02e2098c14382ad2a7e51e429f817a82e305c415f426382e2098cae58bcb088a404a1e4c9f507160df45b8425784ae26c215fc53f164d0aae534809916a9095e12b8d2907be2e1212bc3db07b22e8a0b8c2ad0556334c0b887412b2905c61569415050e334c236825712125694a9f83c928f20afc0b8817a857f572c4f68bd124f1095e156828719a6095c15f953f28f205ee2368bc512a61334264845f292e28145da86b713d22f7c425882f17862fcc0bd8bec857f2ebc1548cd304ae185c22f8c09057e2e744674cd3855a334c155c46d28fe020c04282ef0555334e1568cd3099a14fc3a094110c45334e2368f9b282a1334264853f0a721d0433186c51b521402668c429005d27a65918a548e231c4440b46b792f22f144a9949713d22c8c32a86b6998b1aa43794381983a0e0460c417182e22b3e13a825d20151c460938710902f049c40b4171959e05c41c289f5270e3382388c0af014e1a5ca04408b81161c425c5c93b01261b32156c469055907960f28b8a805700ac7f84ca982825932156c2ad160b006c4b04383960a0e241c18cd2960b2c441be8b0498c7295c52383d114893136b2b85368767451c0aa9044855b0ecc14382ad113504a6041812885d70a1c17547a394a2291c52b866d148914a65288a2f14ae14a452243b3850e11b41d98c4d0d030b5cb2343b3850e117ca9f95cb08da006c30b8ca90092242c1d9808927a61f540598eb727a21e8c340957d119e2e7491b91df24fa482c1d582db17812e76220928719a240c2467cc6323b60b6c90447a389d2233c26843b387664a8494491df2076482c5ce87a287670ecc662928719a3475c90285950f4533165ce84372526476490387a385b61e8a654c28708be572c2368141057e0b4cb2342bf8cd2185c9bf8c0907660afc943919324fe2f665ec8de0994f06dca3f42bf886e4a4c94682bf2329236e5238a51271e295a43fc8db226221fc89f49f193e23f62157c0dd055d326e52f8a6d071a288a631d285253640dc8ed85990f452c9e5938c630886111494e4c63a17e110485d4c4da6ae117c9bf4c3798a2307478a8c56982f2d3404c8a5e97af53f475b95a8918f431c86092af088e4aaa3b9c8c70ee5280e60b8bd70882280a60bd289253a10d494a4c09a51e4a8481d82bf2339300e0ed805c97bf0be41c08bbe97b358044374bd7a50a10ec9404bd5873a02ca593d289250a111c85b4b1b846216aa50ecb7d1441285650a8b2716360e3c68c41e583ca0e2450e4b1994222c625e8d275088249f25e5c25d04ea40325becad305f22b325b1c123041d2c8e5fc82f91799281e2cf8a0708152c5e0c988aa961f2d8c64d83cf1955253eab5822290ef21dc4a78b23079e2c5a567cb7d159d06460108190932755045dc491f93262c3c48f4bc7836e02da5e2d27714a92ebe23680b69717288452a838d148d098e5c58fd504f6098c84e4191803e06443ec475d889e1d725d3c5a927a92e762cc859f25412e4e01c80431fd12e2e85e8fd904ce425a5c4c3bb032119860f496a08cb719842b4865a8beb17d4a0f4b0d83ae03fc5864b7393da232c5c585c7159d14165c98d15079e33f20e3c1c70a361412567cb7319ea0f5c697489f9d9e227c1e14a9b97122a6c5678d1a972f1b0437a4b8b93da232c2e38b7c97132a6c1ee83cf1a052e0e678944485c30b845c94091831a02425bbcc5307ba2d420cec19d21aa066c83f4b7396fa2e220cec19d033245521bcc3211e220de25b5c1d92ca52d960878a9e96bb063428048418e3a210259aceb309a12c0602194629233556c59a8b0105e62c7a080c719153d03f607e810086df332c1b7938c922f26043544719922e1c642518918966b0c34a1b42e5a6b60b9459a84352171237646e88ed91da10fc22291508857177c2154b2d8bbe10c253ed68d09a1278e4f1853e8f8756fc5968a7c8bbf177c3e145e38bbe178c3754b4b89d2122a5a1c20328b9056e0ad81f92d912cd69ad90b6965f2f8417d8bc08cef19dc84d4b2dab7e381c2509334961f0e241be8b0e95af2b5cae04b21acae3832547d37f05ad2a065478a81061a561248fc91f13252c36276848e96130eec583ccd7065d2bbe34286fa95db13449c98f7319f52a665768adb15322fda576cddb165d2b9619c8982953f2a7c8c14add8306275a56cce0d2cae5602547ca8f170d2b5e17d8bbf06fe2b3256acad517aa0dfc5f64ac993f62fea55ccab517de565c5ff49fb85f62f3a4c6c98d13f633641c18b1a956b2f8c5f783d118092a9e5f78c0507ba2cea14dc219020a55f414d802e95372ddc5cb83d117050c3e1878ab895330e346094a91951e0f7466782f318292a3eac282f316c92a06ac282f716bd29f697e84a325e912c639b84b08bef144c2fb40c98936032205fc387017d1c9e021872689c31cdc2704a0182823e8a4ffc4a5179527f64fe8a008d971b2c4ff490985a22422485c2d11215139e16884e68c8b0114a9246038282180a1dfc645077d) (q (ReplayFast.packedGroup 6 0x2e7666d91ae954f4bd430f92f68c932a9c3244b2f965e2f9a5b9d49512652d5e5b98271153513ce279853893af1bdc2f286c713ad2c76389871b0de614fc5c48b1c96a3121c04f4991894a2a7a4c4cb9d0de519f65b987c31535040633e810092fb1294428467d83ba076c33e48f38b1630d44be8b82869712341a5413b8276070a298c51913110c6eb5d8b56827714c41d08289009202e40448087040e0a1c11a80071272058409f81d901c6132423084cd04a6053c06c88f306720d5c1e1809f0a720b840a08ba300da1d8c43789910b5a04ec8e68a0307ea0c6a09dc13b1c8a4b2a479c049017202241038235000e24e40ec846d02820d24246809f0a721be438c8c7318c231bc5a88c6b11e651ca298c5310385356610380e7019e03344b7812098e35acc6374531840e039c06780cd12de14c41d081208c9b1bbc376864c92fb25f4a50467d81fe19f2621d2b5259631c48d1428da0de471c986828d26650c5e942831722712d3e71c85950b3a4bf24c8c235000e570ca0a839484df09bc4c8493798a22d3c1e78c428cfb23e433e89369237246c8bc47158e2a12fa3b8d4130ee22a026a8c5810ab5351e71c8d3f9a7e4bf42ce92fa9a7f165469f4d359a6a4aba69fc59725fd34d6956903f23c2097c9064d2f84424eac0324d23842a2672480c901087e4b9a68dc01b133933f614182171339255e4ab94b88ea7168c3a94447888e435c87a844121e1111e22392fb08864cca223c447088a4bd2491c841124516962d28c1e939b33f44e64b8995021484a09408f811e2e2268cc71b0de525160eb80fd12892c761f88f2116e63ed2487d3df04ae4b322c4c589121d2a762c48b1d03ea2a7244fc3c303b607649bd8231113e1b2c02e4c038a02300c5ae4b1d8b12243c58e4d0b98ae317ca3a8b4c92e725cc86c41a1a90a068267bd22100e64362640cc81255933961fe890c998f3394b114cb5a05611048134c81a5fa493c90f885125f5161e82a858720992f5e220843722cd2cde82a904d087e3f724d1d3bf134505f60a0817c91bf02dc0da88de863731546188c5706363102487c1fd121d2bbe4cf85251905144e5778d430a2634f2575cb3715d5259e0a08966905f02dc023882e96ef294428d8a56939f05044e74ac387f60ff496b4a1f943e2b0a5b8c35504452d0e2a185470a9234d2584c2f5195d27364e6906c95131cac3724247848e1bea3afc5990ebd071e54481c6945b290c5258a51148e295c52a8bc50cf607fc73e49cf939e33da4f5ca2d2a0a27aa364c1df0b7e1b22508c11f041d16de7f5914904e643f2138cb71142109be137906d04e2400a24bc9ed0b6d10f6078849708792bbe283851f1a7d0d7e28c850d0a4a353a12fc25f06bd143e10d850e8ebf00e43af4a898a422a224ead37f17ad25160478b0892870e6c577485185722142498c0590491204e0568b428b07160c40944b7827212da1fcc38707f124ae00a89d491cf0394498469987e2239a2e2c1d90b890d7e30f835e8bff25144a1450f8d0a24aa202c4050d31007639f801c8827331ca4b41c78826071c28745fd8bfa17fc3c941d383a615dca0148f391e62dda638c28d208931b69a6928a987b050472c4bd197a2242261ac2eb170609cca504b3798da30d4b0d8c7095eb30f457a967519012b062bf86892b15083e11a8007041d0a0611a82808e2b1c3438a4a13942632ba549cacd179a0e345e14a35966e28d40318ac0950f07f4b404a05940a4f9a1c2c38b070a2a1a544c52b1a1528f665a8a8915260f3c51e4d1586224dd258cc31128351b2e365889f048e164214dc29b048a5a5a0e9ced7030a074a2b1c5630e91162e58c858b236a165c8d842ad831a0ab2032c03700c90c3e1878bcf182a0bf452b49df9922277a689c3f10b1a27b2685c5151a9d340e11c82b5050934060f9855c99fb09e4136900284ff07e413f4cf7a0a244dc8014cf18e6a1a82673c55f0e3108f62da823c99cb09e41368ffe8ebf1d7c450429387560a4a671c46b0195338601c80431fcd336e61c92f497a32f441368b70923b27b448e4b91814e02bc0174b63846a001c5b144ad85d652842568b8293632a7ca098a810a3250ea170cb9113620b8266bce611de5334e54083cf19a654641798c9c99a70c345974bf197a6218c5f84c47a21e45048a48feb2406442261cd2db1e6a414254bc6eb09a1249e61c8d54914b015449341d3a8063b5c2bf88a48373076c0e981b8873f0a0c1cf8394933b1ceca4140d59d6e1efc21840d381a603524c2c99d13091c7638e8a2e836714fc6fe816705e106b60d981ad03ad28e654b8aab07ba28e2604d2f325d6494c48a9222973b1b14a974b198b1616942cd92fc922f1c5c48b4909963224245ce4bd1a7ce2c641398a109797152ca014ba3a0ce409c8229019122a417a5b8d32f16e12d16293852516892e768d691b496e34bbc24a92fc963347248e091ae94234cd497a8499265116de2db92ce940b461c827849520ad0b865c882e08c873adc9b983c50786190caf149f59e8e451a4d8c50d0a4e2e62287cba30a1e2e624bcc9791a29265600a964a92f3339c6a04953866620ec38c4909893e124c8e1471d94ae0f5c52242658cfa099238ac7150e3a1c84272483b907655f2480c439088a4c8a478c235000e06d40d787d90c81233e5088d13071e) (ReplayFast.packedGroup 6 0x2382005c093035252544b7800b001b080c0de81230256033a005c093067a0a0c11a81a90282525416c8333072e0424129837b004a11ac2308b53132a2bac1dd852715ea095c37c94010a72162c0058e9d013d002e2368c2f004a1fec06c8def09d200c44ab813b211e1314080821f04be2de41b7800b001a0154028864f0f2e17f474f425784ae269a0d4c09301c603940f4833d0036011c012828307b206a43ec802f13862d4a1ecc0e301ca07a40238025015a04b21e6c01b0e8633121e4c14118b2579463f43bf8be247d416d922e877705040128b5916922afcb0d8b54827704049d6908e81270eec049813b050611ac07280e302760d3407e814107460e5c11a802501b22bac1df804f00b612b44a2883a877f085c12889c30afa15fc780832f1122254a1ddc39701260394071813b0506085c169834d01fa251402d86be812711ac049432b985a317c17d8c8684cb5ab462d4257936a26e412b961b1692583c618409382760e8c1cb8283267a094c0a0949512de0094230834d08da0cac0498d791d6e55f41dd874904ca0cbc0138021125e3d5c47043bb94fa198a195c0d90202131446e908f0b4a557c02a90cf25ae10fc96f425f926e097c5ba83cd1701097e1e983d919d904ee09d83310452012412f8087053e02e4193c18307d5097e1bd8215027601241d18229066209f412f832708d6081c23680cd01ca038c04a80250656028c26887f5028a309a195c14104ae0c6c57785810d4e043cb1243278df2505c2af8301125a04bc103846d019a0094193831b0d4e2de212fc0e501b20bc412f8087053e0cac0ec81831271097e6238d35094a479c96a904b242a097c969435d8c3e41b218dc14106362d321abc9271a510c9e051814509a10bc623680cc85c312ec47c428d9376317a103c141004a11b4b03418782820bec5a383cf183505ae1fe80550e9d015e16d80572b6d04f67eb87ad205504eea4a942306f60e8c1988229292a04ec235846d0ac6118402589eb027a059e9bf88a2827b11b4487802502820f0c4d18a9b11961f0c30f891a827725bca4a802508da1be4a00855f09a2012c29c870d097e13a44ab88dd02824e348e6811f8282268417d8ae1021e2d1a066c14118e1012e2af89e2804b012c0f18007046a009409d811f0036033461389c28277012c01281dd05e202b40e1804b03c60e84a184125a9f23132067c9f70359012e01281270095033601293b9292a033406786e6809704ec01280ad03860e840128eab05121e0c025811f024a05ac09e89c2824b009408f812502ce244c0b5cd2319f9059e01280ad1a3504ee1618024824302b416141078e861bca047caef138101be37c867c804b00940038235099e133409d82a908da0364037808f02d60a1c49a809513fa041c1a18b1c820f001cad682851a0622cc2988da2811f009426784cd08da059c5d18935012a020419f8b1c80df00940f18007046a309c09d806f011e029400d8120811f24d4012406f899a14fc29c80250e26059c331833f00dd009604780e3040e009409d80ab003602943e884cd0d2e075c23684cf174611840838269030e30bc6098739181d061e0b68109012a1dc2083c16d0212025400d82d106860cdc1188187020e1be414693c727a613dc9bd8b5717122832146c92314060f2444e84130a4e35420c3c16d012a041c37c8649168a061c5a293c727a613dc9bd8496830f006c49189e1140616042ad8326820f05b429c853f0cc61ca43b8410193b22cda047c02500363562012c4610276058c0b3837b1746132426784cd0552081c06c801b02020b6416980ab01c624b49bf8399011e0d5c083818706ba0b84621828d0776273c01243bb81b22e74236942d2b1209b430f8a9117ed0d7604784cf027604040b182d9125a038c264820706ae133400d80ab08c20b4c9bf8399020e061c3388ba3031a092c613418788c204ec169937f05b202545d184cd055211b406c8e1d05c22e741468e1d05c205b44eb8a9f0e521dc421b849b2629041e29c853f09e61bbc601815f0cce0894348864c811f0e640b1813b02020b64496816d08c20b4c9bf80e30156025400d816706f62e8c26484cf099a081c0a780d9069a0c5424680fd011e0eec1df86bf09f2300c02785030a7e08d447986630e52041c5ca85050aaa213c3e7835d16da33641e78cd4820f23a44ed8bfe82031184236813b02c6059c5d184c9099e081c19f8107030e025449684f112a20402278c13b045e133c19f846108da059c2648207020205b41cc801b02c6059c26685390a7e13cc2768c030cc6092c39485ad1c7213340a7846d01b22a7c3b882eb2942126c25282791296187c998418785ae4dfc4c841078276133c5d1833f066208bc230846d02c6059c26484cd040e041c04a892d05a2040429c84f1030d040637c85630201061e0b680d902ce04ec47a83990036058c26682a90a7214fc27984ed0cc6300c6048729049616b469f84cd029e11b406c8a9f0ee20baca50849d04f2252c30f92f0820f03640b3846d027623d42678ba300360cc4117839908c2058c26484cd040e525407382d716e62674066937f020e061c2398723054e15f42c285e50d22077c3948cd31502504c68088dd166e213c0cc93ef10622fc247ad2ad22824abc95288f5207d264623684c5132223725d1c7670275)))) (q (q (ReplayFast.packedGroup 6 0x2b0235fc6df0bb9022e38f808a8d4727cc13b8275208d03e611495d10d460d1c07c82d319162c1a34bc697069d1a8e00d82292ba2399c1a382d901f21afa34bc34705b203e4b5046838cd61cfc4f24165912e190405b4161804a05940b08bd48cfb12943b546638c5a37aa327c0d905521afc0278c1e8c0735946f08dc72aaa20ccab942558b6a180c3cc87510f2e4dbc2d38255028255c477a88b28c6f49c431b860d232249c4136859b0282494c28487990ea2378492c464d80aa57e21aac59b04e62f620e2c59b06aa0712324c39b1ac118de30f92728c1b49cc30687ad21651836939860d247218dc236864904521932324c63708da49cc30692390c9e1924938464f8c6e038c072860d004a3b94056866106911936922814107ea316c30f92708c6f183491c863704520b44900924507ea19348ea825d1ec5193631b92450c1a48e41a4822916c640b413a947f0f7e032c18289ec8c9309dc2fd46378c1a0d240249273016a2f1c044926d087649821c0c38102f9183630690b30f5a49ca307c4e91c191836938925324e6187c816827900920cf4922837b042a3b94220843724da4984a08808909de183411482d1078a183c05981af036a157c3758637060a25dc0eb808d09d244b455a4637811202cc5298471181a304c06f8457197e23f40a28c068c1f11b409080ad120a232a306c0b508da002c2fdc1411d9517d60e196468bcb1d0445745dd9e3a0eac3d887e907c916fe85889ff2111169659680270c6d162e3c484708a631eac3f2412b860e18f4095850509a24e4c44d853105ae2b649ab45318c7a02b4279c305019504ae31e84f30a6604ac18385050a6208741a786ef0dda2cd44d4858b156214c22c5c0ad0aab05c4065453189e614cc9b9812b032615542c583390cd243ec8c991970a62519a2c5c12b060e141422984d1037a156e00d831316d5155627985330c7a0c1c2828b35113514c687d91930936465a279c63d060a04aca1080ca8257141409581230aaa1be4aea8343067613cc0568b6302e214c423844f389e615561828541003604ac091850508e2034c0db82d905ae0d0cb0b88d68a83006c4f741ad8df206b49a88d188a6b1a8cadd45318036034c22d8ad905a5114e38684528a530fcc1a089a902e1096602982590775141623481ba895b16ec31142458b42253a0ddc46b00361d0c25685650a6a1be433781bf03761bdca6095d50d5216fc6718245030202bcae944ffabbe2f5c8aa843b22a113e68918437224113ae17081d6895b12b429a84eb09e71be41a182d889d712b429a801b0e862d8c75c86f90dee530433785bf0d5103d607a892c895b12b4275846b08d20a2445744f1803626f49ae44eb8a6a0d0437c44ad868614d437c44a98e261c6c37a4497801625dc4964433825601320bac17527e90cb627589d280c304dc24b872f03f2157442788312a7a224c2198679281a0cb43d285411cfa01842cb8de101e21e1a24bc063071e5992158c62d01de0ac2228ca3108da0c6a0acc1f928d6056220ccabd15a20f4c565441387e6226a201c5db05310f661ec82fb1b310c667ca83191bcd0f66012846d1db630ea162c0cd040e043c18d415b986652dc60c40578b72015a09cc5c10cb10076236801d07b2295200ec46d14961a4c236846914a254fc00e815b06f6291c5e2948106422914228813882b7007423684690d2654fc1828b77145a262c3d1401d88da2884349845f149207942368469003a29042368a510a321cd4adc884b1032213c4158a4d11865234a5b8f15058a105c20e8a4f19f611cc201815b2b3e12a4098803902d5100e236810f145e551c41b87a2858b1cd42aa884f1126290c4a3950308060b14b3a43d988da00742638a4c803b11a4236801d02730c1452b401d88da007452a8a510e6a19e42a3953f2b4a1b4c2098623148e0f64a538a21109e212c3e787db0a3e04e41bd8bc52902262c18a8a4518c659ccaa582df148104e646d81390f450076ad2846d0e8a160c311860f0c162904524801d14ae10642348a510e5e534c2aa884f109620c440c94b71e2a105c5278dd508e6218c2878a428833106400ec7450c46182c2c195a5003910662368a2f0e8a188c3078a491482569452b846914a23b54446884d082e4f2c29f8419149e13fca38816d0a521c7421f8f66882711b452083ef0bf6295cad284ad092e104c51744ad88da214c2348bb514a1125e52a86790e56151c3e9885f0d7a291409cc18314aa5b4c5218bc5078e04e4b0f441388da295433c8a470e6229041f7860d0bf6151ca9f8413092e217c1bd8bc50d7a590cac5441388da104a24bc46d2ac21fdc209c8531daa11a452843d988da291c0fb814f0c2e1ca43a3874514a229540f294a70f4a0cb465f8683109e00d42cb88312c0654f21ddc03714550d8e5cb834c84ff28e417c8cbd07ba2d8212fc73504fd07064b781c084af17d44c941bd897e1342090c06f0016070a037c121001611b45d5846100de002c16b937f004a11b4540891916ca237209dcd3f25fe4ba48ac925124420ffc2ee83ab0ce901be00d800b004a0e9c09d800b004a0e9c052801b015625dc496816d01ca038c04a846b08da0d3416881a9113e33ec07f88e709da01bc4d841a988d60094268413b86460d8c50540cf80d24fec6b2400b8746002a049c1df06d2) (ReplayFast.packedGroup 6 0x242c91392bd01c24a4c19f8331264a25f492e40e182aa09d41148abc817b4b9c220931d257a06d40c986f501ee45a4021859f0abe02f49929061020a126c38d93170c761d748de82cb19321e5c3cf874d0eea038426893ff0d5e03a494981550225038698e906103c212bc981805501c11d7695e863b036a3e3c024833f0d964a4c154872182aa09d40fac3f50b3504167c7931d20c2157c0c98721020a23f425d81f48e431344357929302aa22aa082c043020907d6a339316820b12bc0f0931d2606015420587fd0e9a038620793b3089e23c48f840bda5ce110498e855f257a064c37a80f722d2010c2cf80951f1e3e347c884a50dbe3f244ff931724ba0414323848f05c2551c05e8aab1652350c0fa855701c2212c0a88b0101da1d5a37ad2e708824c7407b916901ca038c37a871b9f1e129424d9325262e18ec1428b0c8deb4b9c220931d01ee1bd2000c0011a5d1bd60a090610dea22ec8de46f5a2d20364830859f0086102c40387630e364a4c40188790de91c6e0aa96208deb3e3c19f8121264a4af434986df0cb503de7c78047036e1bd409680f581ee03d47cd46f5836e011c7c7816085c306d417088fc8d9702d446f808305c1008e00f80228a2316646f041758a2205d2331c0f9105d162654e85530b11035e02c80d68ca70ffc56144d583fe154c3fd8025150d0e7e1cf8288896f12dca98426389aa098a31cc38b17bd183610187f48047008c49545c58982171206ad37b01a917465658025147d166e573822915a51636056800c8a5f3b543f1884d05164f2cb4782d48a530e8c2e844fd8292309a0f8c1ed03de07c451344cd87ba2a02261cbfb13f63052254ce8909d21614046848f1d1e03fa1aad15b230211048bd855f1fee45948bf918122b60d5423bc0390c3e563c3ae83ba88cb113c238445b889e103a1aacff723020d54845917f1ed245921aac35522da460421b915a86ab46041aa910708da242c88e85db042202248bf85951fee09e430b915b07f600e4220917b22ca37841dd85b310ca21b422787930e9a20142169555081613a423b917486ab45fc0a083551fed104e022859b028209b45b843bb8b3209e431c8dc686ab185c1aa916486e309cc02a80370776088c60f966d06aa07d43cb87332b3658321abc0551d0e55521a9c74729150d1e11a800716d2016402d88fc855b005c04482ac850b18ec1704281828a1c520d3c1a7016e011c14081a70169051e0a38370850303e40d38343067a06dc0d881270502574a116c573045a0932140c01f02e20a141ce846905010a163a2893c8503134425d8cfb0282259c72c828118da4a7a140c281252e12649424281a69a125494142558e3e02d20f1c1b70df1071e9bd86cb0b1d069e0f3833d034e03e40238171142205820d3c1a7067a2d8c0b841a7867a006c4b08229067a0cdc04a810928fe3e6c1b08b690f7e020c04281710492535c37393932b4a0c14311845b0e521d1c3fd81c712ca07944e5944b109a4f2c0f189ed1526069c51441e3919e030413a853c838f14fc17f891d038e27e20eec841290106ee5c38d15146d03e607c855f06ad03e60dd8255004a2d6c1ab871304aa119438d81dd008e06ec0128def09fa4f4c04a81e3050a0a0437a85290a5e0fc439089ed067a03e212ac09503c60a14177877283cf08a406541bb85de0d5c14081bb036e02540f18285111601e40f3834706a609543708d7d0ed635ea1a9c88b000e0fc43068ebb02820b6c1d58413015a306a1a3c09503c6194c142425583ce0bbc1ab81bb012a078c142888b00f2001c37082551d4205044ef82db015a30b212ac6e10472127c2d180390cc5079e04a81e3050a222c03c82ef000e0fcc7608ea502820b6c19e8ee706a623bc0568c1883c70d5c11c82ef0502001c11a81e307e2079c023821d003616341a384cd0746130c3c184a9036e06ec0918ab504aa074c044805d005d095611c8007140a095413844a9847208741a384cd0f060e8c1ab82811a26157c2544783800e361c12a8f26899b08741a384cd000e08d41f9863385060e9a1a3c21d012a01e41408346899b13341abc357036e0a0438989e288ff0094096435785de0a0438d87130dea0d5c7df8f2108fe1e0c648447f86ae11fc04a82850472169c31947838dbe3ee2319c007278a368a1abc71305021c6c37a82ef0f061e1c1e48357015a14ac319478785de1c4c140871b0dea147c28c93e28f072acc28f89de8ee7032c11495d28ed7001c1f8876a88ff194c445809500f20a04003871b07e21c4c19e86f508fe3c347738ea31d7a1b843b5c2db0756328223fc88b000e0fcc23f83530ed60b6c75d8ea50dc222d223fcec108fe3a823b5c3f3192a147c647465391163ac419e8efd08fe3c82294c58d067a27f2140c3430501104e1f88c9d268e325a035c86510da1eac3b08299000601aa140c2810826032c140871b0e2614a2209c2810bea0a04012876b08260d0439082c90ca6036400383f1015a27b472a8d872b5a4f123b5c281068203642fa82a90ed50a061a08281000d0b0eac882a6801b0b0ca4a896f00191dc697892ff093a45623b5c0071ca23604ad688b28e63070c391c00b05111c762d1865e8117006c4ae808b03161dcc68b470d80e600ec07781992cfa20d2379c6f307120e3c67a46f3962a0e2c58846e7864a)) (q (ReplayFast.packedGroup 6 0xa92096c3fb0b3a09e430f91430b6653842884117867a10dc8a0410b867a450419e844520f903d632f9457114103b61fd8f5d01d2123a075d03f0572405a04fcff5205641d4393905480db072442693cb189101969ab810102aa2372009c013086e10fc86b8019819208740098437047200040239157003205040328025015602a43918cc708a22b2c0878bb280cb000401880c90b42004c21b810b008e455c0a082270f3621d43ce88790f2e1f043a6801925fa414c00a85d9255a3de4af392ef0c2e157c238844f25ba0154a5a840f082247ac25785ad091a0944927835109b500660648013086e01940098437019208746638013086e006497780c902160004023915720a600c42d082270bb21e6c43a8797101201b400b855f01d614fc0ee85390da601fc04f86cd048a487c0ed89970c2e0b02075c55f0f3e1dd43cb820d032603d409684828033004c21b80c90002011c8ab9053003200c42d0822701d61e5c3a6820d07fe045c6d440eb801203bc9278335298e4a1a036c013086e0504064810b0002011c8ab821d198e0eb43cf8761015602a4228802501b2414c0368141198e414c0aa810f250e2ecc2af86af05060e5c11a8aea80cb0b2c95640018282000406485a1002610dc8298037044e1e6c43a879f0ec21e5c404810b0abe01948298037043a0364663806900aa4b72032c0b300e20772000c0c90b42004c21b9053006e089c000810b087606dc8ab92fd20a600dc3cf877501ea064c135879f0ec21e5c01b92fd1ea23d34106855f025a4e24241800901d603b425380651052037c06d8756825b1d341ff814f02aa043494386af09a2045e25792dd00aa1d2c20e840e81eb064c08d811701de05549278335250d000600984371ea23d3408580c90bb203d48ab9053025a00040c992ad05964ea436f879f0f3a1e6c3ba887910ea045c458865b2bce055431486270e66186c42d888f0d49000600984370192192c11c821d00021cc405b4001802610dc064810b01ea455c09690530c9608e42d0821d055221543cf877503ea0364663800102aa4a1c2af853f0a721b14483812083eb004c21b80f522ae0324154810b10aa1e5c05980710f3621d440485a10abe07762ec853f0a721b4c26985f9084a185c232412d8c96168410e85d9287a157c096853f0a721b4c26981dd055221543cb879b101221d42fc861703ea11c4059844f00e210920fad0530472087407280e3198e03fc00d864e83bb08e405b80d90e46331c0a085d1021e1142096d43d20a601043258239043a17640da92ad05964ea43cb879b0e9a21d4af38617025a1cc4a1e8239295a1b2c90f8647017a493a096c01b036a06bc2af8239015a029c238844f25ba0154a5a840f082247ac25785ad068e27142468395005e094c927835101d20f9a07ac013086e08e408581b701ea06dc11c81610259045607a96a08217004c21b843b25e9032600984370876032497a40e181de18b47d440c9802610fc21b91b121ae08e4024805722ae06dc0d380f508fd015e0098437087e435c956821500ae242c90f82b901924a1c07085a902161b4c2f88339249e24541d592ef0c86560c4b083f519e5042e943890b243e0fd408283ab0672493a082d3eb0a620f8a07bc53326e503860098437087e435c95692fd0dbe015c06492871216487c15c810907ea414c0aa82750abe166c43380e12c2e1adc16040e197f61d9c62f40c9867e4ab4485921f05724bf405e8331249d02f6077862d11ed015e21b843f21ae0ffc829805705a20294056921f00fe02f419f8141004a038495640bd8282414c01a80e301ca00949568049042a032405e80e18e424a1a05ec215009208e405e40c9a5fa487c1088109255a08e417592ef190203c47bc80fd1106045401740bd8abe012c29c86b109da125a02bd053006a038c0728025255a012410a8239060201f449680570326028c0a280bd25fa2d3c36f8fc925de03fc248820702aa4a1c2af8a96817b05045d38253067e4a1c0aa81f480af0504829804901721144043820702aa015c19f928680af414c087815519020cc494340138026240487240138026053c9738441263a03dc8b4804300ae064c95e80c9237a0b2c64c879f0eea58d408b8113264a126c07480bc8193064c0a792e701ee45a42cf80e1264a16a426484cf01924c5cad895472b0503860c980f722d2167c25288aa80af4b9c220931d0abe004c012801b01ee45a42cf8f8f016e3e6c5b482a901c246f4024890b0166489c03880850106176c2a884c925264184981853f0a7209d43628b5d00ae0bfc24691f10afe15dc0ee825081c30aa4082814f0a1602f698b863b08f1004e9738441263a03dc8b4859f1f1e1bd405e80b71f362da4154855f20c2038400993250a7e14e437786ed021646f464c879f0ec20aa40219137021e09648f882252606093412995728217006c02485a916ba18ec9ff84b91002162c0ef4013a5ce110498e86f5017a038483080b7055203dc8b480430b3e0fec25292bd2abe1b7c8de8049121602cc91380710422176c2058a0726061ff440380550f561d8c009829702160bf417b806c820b557c99240e181ee45a405b906101c246f42af82a919321e5c3cf874d100a557c992853f0dda082c483855f1f1e418426884af0b8a19149818bd50e36015422d823a81c3) (q (ReplayFast.packedGroup 6 0xcc419f80bb0012003c937902b24a218dc2cb84a511421ff441088070eee200c43c805724ca1d3401a855f08fe04f407493ff0c4a4e9c0fa86930da6134429f814f162d04f65808cdf0326053c4f186b109a1015e01a80f109024e44a2f84d303261b4c6e8400f86620cfc31b800f0dbe002405d833d027a40a476e924f006a0574349812100ae111485740579dba18dc36f859d0092015c04480b3032612a47e4926282bb33a4927413d86620cfc31b800f0dbe002405d833d02ba40846be813d02e604843498ce882e7012481080431afa18dc36f859d086e408c04480b3032612a47e4902482bb0cc419f8637001e1b7c2ce800901760cf40ae823902e61a4c09081cd0c3e095492584630c3e09e411c890b09524ddc2fc88730ea237849234255839a1b7c24e862b1b82077485585db121647f20e6c2b9059e47f448590aa82e70cc419f8637001e1b7c2ce814104f2187c2b3886b10d221e443a86590ade579a0aec0bb006a0cc419f8637001e1b7c0b9400f86620cfc31b80bb2482407c00785b32479003e91d84a5006a490c2ce938b081500261988009248648fc220923a80130cc419f863700121b8436f926a80130cc405d833f0c6e057419e8009196a4082004c597006a07343be926b24a2066c221843501aa102c2df925f0ade15b458087fd0ffe076c00780090f561d448ff814104f20a5c77a828e839b0734251843b0882118c92481db23fa050430f85db2bce0774439856d11910736926803502e7165c25280f5081615b49c5415da4d249bc220924e818b1294316871d0daa553c39587c109b619ec46081350e4e07b49ed817304aa0fec0289047018a05741dc8779075a1da2028c727118207b43e093db02e6136c31680ef0426129402183fb018a0ee42ed879300a20bac2d7857a80a3014403b874a818b19ec1f6813501de084c02183fb0fbe1f843ee87cf112607344308f172bf603142d786190bae0b9c304448382e61ba4a3e87ef114e59f402881cc88ff12bcaaa925688f3257c9ed44658f824f6a22dc2790bf5104615c83ab00fe100a12ac4a504a90f9e7b492a4875b16bcaa5431da5964cd436f933285ff21dc0878a9a85d73c9444c95fa858f16742d192ae858b4b7c90b86bf219d0ace1858b18854b32c45fd82f5154505fe0bf84f70d0e4d6212cc199007603bc31683ab1c9a046a12ac5a301de18b4424420b858e001a0fac753022103b623682c4819f015406740bb867e0cf41aa80ed066244ac31680bb07463fd48be8e3f22961a4c8ac80d5298a45e424c86ab0d6245cc0fa820b22d6178c744420ba2fa0d548a5912b0c5a03548bc8141229644ac2af820b00964f5c1688087024a514a0face3f211223b409cc4e91966169206ac597027102ee0fa833d01da3fd48be914b066244ac19f835522b202ec154822905a2446c13c83ab041645ac06a8be31c7e126424f9173095245e2105d11b07560d542cb862d05da16cc8b140bb867a03b47fa9159067e38fc09081f500920d548be956301760e5c1d0827d22161d7c24c9173041612ec12a40bb83ea0cfc19e80ed1c7e048402495631fea45f405d8573028209e45dd8259221656d4105425986aa09e40a091591c7e1d7c24c865522e62ef410584bb0bca2622105c8df09fd07d619f833d06aa03b48be85971fea38fc844803304f2037409081f50abe458c02a864d2c061d6430b874d2b3211c20fad08922960d548bc86f9037e1b8489741398dc2127c07a410b85a21e42076c20b088a0cf419880ed20f2082c09c833f06aa042c36f814103ea41dc2ed88510756045c22083db0fca42141f2823b8abe13a4aba420b84160cf4076907e84170cf48ab8fed1ed2453a0fac13906622b6209cc0ed067a2372076c0ed00920cfc19e835502161b7c0a0859d0662004c27c82130c5a04e41688087121655dc08180b908da002c2ba8193054a0ea4a7c83e5177a25fc64387e50bd6170a09cc62d0dbe16740fa915122224ddc1d5811705da21c444181392bcd07d621b91150bb6045c438812d8c3e579a08bc7ab0f8218b43c5410385a2242cabb800b27ad03b619f833d06aa045c31682130662076c20b810b0dbe05042ce837b025a140c07688510cbe4444707888307f61f0441084a9222e46dc18e82b32aa2134ca7d93c1107a17543e791130f2616e4a9840ed867a0cfc0a0810b0662076c08b812d06aa07d424c80ed1c1e12a488b40ed867e0cf41aa81f509320fec044814102160cc40ed8117025a18b410980490b3a08542ed83ab04163a242748585011a55ec24780ed028a3a3c08181d7000e16e4712420b867e0cf41aa810b0dbe05042ce915f05d616cc30f939a83eb0cf419f814102160cc40ed8117025a0d542ce82392222176c1d584a9229e454c37e85b305d504b61aa86df0df204b438c864303ea455488883ab0a32149c2868d0916fe59ac68341f5893e44641d58c4f04522fac8bb82791fe504b642891190882444208bc33d0662448408b8441224d045e19e833f0662448408b81db221a176c709812d09524492096c331067a0cfc1aa810b0dbe050431581dd0c3e44a208bce1306aa44b424f84a9224d042e19f833d06aa0cc40858117228a4524096914083bb167450c865e83b70b442f38b21054904b67f5911f0c5a084c09685d50bb64f04887965705a2) (ReplayFast.packedGroup 6 0x22146ee8dd90f8221d426d93db075e0f4c02590d30c1e43441ff85d92bce1e4c30e85fd0b6216d46e5404b904218b41098401090255442698e0d21a21764af387930c3a17f42da84668003014405d800901de0cfc000804b00d643e40cc92ff1a8e1314580844309364cdc99884e911ca14e2035c06b00020cfc025833d037e4bfc05d805121f2066400480ef0662351c580849b266201ec262860f02fe48d446a942307560adc52e407b867e000402b804b01ba43e2035c001067e012c19e81bf25fe02ec02890f90332015c00480ef0552351c580849b2662037497f83fb21f213143079313246a0154386404b8002014402b80bb001203bc1098331067e0dec025807b013e01ac485923511aa0eac06d822925fe0fec7e780352672351c13c8b0117d2291424d84a101be4cc44729337262612a45f29327197e01fc1ab40db867e000404f806b121648d403d804b009202ec02b8035001203bcab180b5264e020c06d825304fa47e499c80530479036e97f8fcf27aa351c2bb8b010936128499882e1266d027e03d804b00020cfc97f83fb00923f3c02880bb00ae00d400480ef04260cc41d183a52672351c580849b09424cc44729337095204940da9327001e48d41d5809f27aa15dc36580e305c1027e03f82a9015a4fac3d982790eaa2b4402f8a4480f7012c19f80011f9e01ec236800b150101ee0288009067e00040ae92350756012c0248fcf00ae0cc405980b7010a020c11485510f7e28d2035c33f00023f3c19e81208097000419f8051001202ec1988193033605744729337246a0eac035853f00961d0403d809f016e0dbc012811e813f000419f8fcf0176002402b92ff00a2066c47293370326057491a83ab066201ac29f868300961d0403d849b266212a499386d3067a0aa4114810505664ce40908279148901ee67f8cef02820c34622822917c501aeb2b94170a75000603d804900d602ec02b8035001203bc19f833d1a8e000406d80eb013e09e430f958f11c6040c13e91ee8207007452940eb867e015c035807b0002036c05d833d08da009400581c3015a029407592fd0026110499a84ef00de504437540eb84f2187c5a08adb021e300206dc00704723f2c9018eba8003012402b8331067e076c445890b05a20004005846d08b501ee035805701760cfc01a807b088a4bf47b492e080f743dcac790de80d7014402b800901760cfc06e807b21b6167c87b861f098a437c03583bb197242a203dc0d9009202ec00480ef067e0cf46a3807b1f96027e97e8437264a0224059819316021f0c2548d1c80f7187c02b8279067e351c06c890b0092014405d8035001203bc10a809f24463aec220843700f648c49158de10abe0224ab1941110da11dc05984ef04521bac3ba953f032612a44bb8113029e06f204fcd4701b20124077806b00f74b847bf8441086e4c3c98280890166064c2548b0109364c2a035c5db0756187c13c80db01be050401a83fd00aa3784432806b0f561d3403d815108220a546e383ef05be207a028c051067e4b54958859f1e6202ec00480ef067a11142208437219a4b3c96080490112504427786eb024202cc0c984a9229a2c02028c05700a2027c22283e72559031613385c880a3014404fcf291e5a002431680bb00ae00d407792af058e0fec25292d101ea228439388c1274e1cac3fe815302a21f049ed852b090501462ce80090c5a02ec02884a50206027a028c0c503261674004862d00ae02ec02880eb0207176c08140518c5a00d422081f500a21b4cab28f2281d743040ae920c80a31674316803503ea19f49d386d90daa1ff402887fe818b167406285db01d600243168103a55a015c004821304f2187c67292a481d7002439380ba818b002405d87270176015c01a800901de027c08d876f0f824f6c1d490c1001e483204fc0bb067e0cf4251849d13ea08e4860920d2552040c0ae82d10aea15dc04f4077a0ae11147f280772941027eb3f82e080af002405d833f00ae41d4824809f20360eac9ed87c9100a19f482a409f80ae412405d8331067e0cf404f8193033205747f14057867e015c825859d0012362405d837b207e19f43fe880710061ffc3bb88790189015e00480bb00ae042c316859d0dbe05cc0758fdd03320b3c01d85dd0946405c828860f020103ae05d810b001218b436f817300ae04f40c9819b01d641420b9c043094a07d2075c15d0472405c07580bd0952413209ec10b0dbe015c00480bb0e4e08e409e8173202e03ac0e6c3ab08f105ce0248331067e040c168800f02ba15d418083c7036a4d2cb3f8717065904f600480bb066241442518851202e076c2c3410b80ae02ec004833f0216012482b813d0326066c838843720ca0224274842d08c202ca0aec04905a2545a09ed0570b3e03bc58084a120e201de6da84370952419202bc331067e0cf411b94a100ae41ac03b810b9fca111482b4077867e36cc6db80bb001203bc198837b02160c7c3e588272aa201dc80e81db20ca10dc82b407781de0c7c3e287af0f921dd415c85db1c92100c08c811b032a01dc0f684d68217002419f83a90756003c80e4057867a0cfca5080090176167436f803b0dbe167419f8331046e002405d88510cbe220c44487c1100a4f6c33e83a91fba405c007c33f001d00ee01d81990561003e08581028013))))) (q (q (q (ReplayFast.packedGroup 6 0x51f43798b2e818b08bc052822905a208c4062815f00021b9c012821501aa114c3ea80bd0d520f342c88aed0bd1035601287bd1d05031611780010df2530457240bd8b7a091a05dc8b9159102e62368025123207b456795c115ae17c4396851717e502162368a81004a247c295891903da021456795c1155a2cba042c91f07ae0e0c4f64081800e045203dc1ed2c2901e63ad84e1062a192c01d406f8cce19bc2c8406b800e080446c405786b652fa029d18900ae09dc029405780ae4624808825d00a5015e8c4827500a70004ae540038756168437185db07ca1f943f487ab0f3a0a640018226807700ec1a64051a2823fac02990fd0002014402990fd2296111483e8441228e10dc8a280492ac6001c0248089016606bc0da82290aaa0d1c06589332a7e1bea029c141229208742db914b1de64d8c8a1405181b23fac8a091490072452cac79142809700648e5403b80020d22008c01325f5003e0f88c93143d001e025809501f202040008007046a0144007804b012a03e404087250e26188c0f3400f8096025407c808100f2004401d823901b211b402980ad0452003c1058d86801f001c13083f107e6334ca8c8bd30c3e003a029c007046a014614385f480970fc40259581063208e2025c04b05de0b5449a95d2809700040038235050e05c449a80ca807708e46fb8f270472001c1f8809501f2004403c80811d6a3b7416d83ab192e0fd40358f028023025407c881c801f001c1718ede80131bb4377822480030024000862d00a202ec02b80350076012c2ce86df00de014c0b98011001e0ac432f8193110605743e08821243a4f6c1e9861f03ba17549bb93c101123afc26992672435004636f859d0c5a0ae41d585db27b6045c3e2887111061ebc2fc8659080617040088674801f02ec03d810f0326015c00080090c5a014402586df00a605cc11c803b00920cfc00782290c3e09e404f80b3010a020c2a88adb0d6e2b7a04fc46d004a2b6a007c00f0176000424e8057001218b4028804b0dbe014c0b9921b0c8601ec0878193047200ec19f80b7004a002c13c841880f7003c05d800100ae0024316805100961b7c0b9803500de01ec90e800f0176000424e8057001218b4028804b0dbe014c0b9921b0472167401d82130c3e09e425492170ca64ddc486407b8dbe0ae40e6400f80760cc40ae800f05a20c9a029c06b00a501be36f859d0946066c158406b80a2000402586df001218b40b980ba80a70144000804b0076002405d805327b61f1443a87e70f5e1b7c2ce814108f2064c0ae83e3243e176c2fc82fb0529014e01d805100120ea41d5800f243d012e00080090176012c02993db0f92201433e4053801200043168051017605cc1eb872680970cfc6a3803b00120004316821301760cf497d805327b61f243e3804b0efa1dc4035806f01123afc96f85d50b660ff42b8406f8176015c01a800901de084c97483ff0eaa015496f406b867a0cfc3b8800101761df4004805327b61f24407805700224b7c2d98dc70cea17542118e8925d1012e05d8001001200ec02993db0f82220c3e4877525f608e419f8d470092014402b803501de0cf4025811b2a9e01c40c98693017201bc059405380a200241d483ab001e4882025cf591eaa18b401a80ef0ede220c08d8119032a197432f954f0326065c0a893db0dae1b6c1ef869502ba1f1491087af05260a643028fc280770024000862d00a202ec02b803501de084c19f8d470076012c0cc805325f601ac12c811b24421dbc3a692df07fa01542d98dc71b261e4c227842300eb4dfc974406b807602ec004805700a2000419f8d4700a60cc419e92df1a8e012c029877d0ee201d497d803501de084c1fe8357095e01aa03accf700ea183c974406b8ee21df42af92df25f608e40cc80350b9601ac09084d1029e06cc0898fb30ede11c43a68f4e80d74bec2af92df0b6601541fe82390d260e6c35886ab0dd6278c09c812525d204ec4ee807523da1d5443680c480a7012c0cc80ef094a2c02025c62d006a03bc87a90d9094a0354580840b02e6065c3fe86db28fa119201dc05100021b7c19f8d47001202ec19e804b00a60664167803b0bba10fc4ff943d0f86487c30792e680a71b7c316817321ad012e02880010dbe0cfc6a380090c5a015c05d833d0096014c0b990a312e601ac42883ab21a2128c1ed847904764352035d0a312e602f2029c6df006a03bc0cc82cf1b8200ec2ee89ff0946486c90e8053087e4862029c62d042613a41628053095e2d2c24480270b0a10c2029c5b307fa0d5caaa8071101622f4218404b80a2000436f8057001202ec0258199059e27fc23c82390752014c9fb822900d5014e025805100021b7c00480bb033227fc11c82cf00ae014c33b827d00d7187c06e8279003a040c5a0858d1771014e19f8d4700a2000436f804b059e02ec004819908f20ea43168057006a03bc109833d0b6a099c035895500f6014c03882a70baa187c3c988712bcd014e029893e80f725044818305037225d4065406b8012000431680bb00ae00d4077821304520a8414f85d500e2194c9d2404b80a2000419f8d47001218b405d805704260cf41bd804b094612941ed90d50c1e43441ff85d900d6216443a8141025901ae2d990ce80971b7c316803501de084c15880e10cbe03d40ce81511106) (ReplayFast.packedGroup 6 0x1241548028835b1d3414282551e6d04462208e40820738f40d38e7481ff007c0d6801f051e03fc01f8ddd0282388407180e502063d6411d8f490dba00942a3801b038e06ac4ba89c30df204b40118c7881ff009401f823b0a8e0a4c088849f093209646f98fa1008e0394071801b1bde03fc0d5897513861be40a08f23025a008c36f8c78822300e411d84411ee209549ce81108527390401f8dff028208ec7dd849f008e038c07280250a8a151c1498fab1bde06ac4ba80eb18d612146344293ac9e08ea147c01f04760a141468285051e055411d837b004a11b400f8f591e92128c0a08f510c3e0a4c31e8af2851f0a14236801f04760a3c7ac8f491dda128c0058f510527187c13c8c00851f08ec146c28d1ef611047b8428d84aa4e7433e4285803e06b60388d8e823300fc6ff84411be501c66d284411b5d007e11d81ad1eb2046400f8f130dbe006c1338e210abe15242a285470a86050403880ad014e02bc1428d391a9e352c0a28d430322127406984871e850a162a285430a662abc68f86b706223532038c5450a8631ec2998c82803f06b408c82671c42157c11d8f590b3a151400f80491b1e396c29f86d300e21e5c3cd882110ea499c7a180071e7a17640a085f90c3e3d42038c23b04d622fa014c8551cb5007e2af85390a7e1b1436981ad023208ec7ac859d0a9215141428f3d0bb20a34038801f0052020c2128b5d101221c414780b7055217e430b961705810a3e2a3854301ca042c05284bb028231d2146c55f0a7206b408c82671c4208ec2a180b301ca038c146849d1e8613b4075848508c22d0a146c46d12f10a160d6811904ce38842af823b0a92150c044800701663d0c230849d1a6106b608c81ad04cf011c0db816182c202020d6c119047609fc9f68285047609fc9f6855f04ce06b40038e32835b129433e81ad051e1ff2133c23b04fe0a342528266851f1d3412a8d9e851b390421b8e2c84cf08ec13380191f8d0a162af823b1c4e3dac7bd84a5035a10dc7b2427f8072010c6b74119807e377408c8dbd007e010c11d84a51bc6099c6fc41ad8a8a150c2748d3c823300fc08c8ded007e375c11d84992c562084441803f1bfe16747b74119807e04640d68de8823300fc6eb85450a8613a43078f7315f232cc6e486431b9a04641d585611a0906b601f84371bfd02362a48547082900fe01f8f591e6e3d447b48d8e807f0a1413f823b087200fc2228f971ef6099c252849f1c823eec07d84e90abe2d2c04685370a7212ec0d64285888a3f1a13fc23b007e4fb42228faa84cf0444130d39d283109763d0884684b3127c2528e36848f21745fa82f5195508ee7e882471cfe09647028f5f086e08ec7ce4259888a3d7a12ac5490a8e582a123cf5f1b6e16841238f80844705041358222848f050402285490a8e09ac02a82231c76103a11ec61f082508ee6db84411f8201242cf8089047602cc06c8f810072563c7e6423b807206dc1aa80071f62126cb0888251b3908e6440810104f6032211bc253042b15040e14213804a11b4384802508da0e241be8b0a81930324ae7420b8cd6507416441b380b609040d941fb8a32143463d41f5943607d41d181f5089207a44b08aa883eb32940fa81fb08d232da0fdccbb0e6e07a453c81fb03ea11241058afd04261db4b37896706b6213ca5f953f045209fc16c83f9191602bc34e8c8c842707a450d420b83d2286c0a08767184107d655481e983d211b454f41f186ba41ba0f6c203135e1c3c01d80fd005d07a623680cd2b8e07a42358cb683d3009457e8ca5197656ec427889303d2002c32584e1072e32320f4c46d0c7a03320f3c0f90d8a04f2003c0070951077e00382e08117001c04541dd800e0a120edc0071ba5075e0038722801b001c0064161800e05820b2c00702c9073600384f08017001c00541c7800e19820e0c0070381024e00380928243001c09041b9800e237a0d9c0071289067600386c88333001c5e54197800e0e7a0cac0070c81064600388fc82ff001c0c84173800e2cb207ec00701f9054e003860c82a3001c2ef413d800e10aa09dc00709c904e6003892c825b001c3ec403d800e00f2092c0070c7d047e003854c8237001c1ce4119800e152a08bc0070729045600393788227001c1c840ff800e03fa085c0071159041600386ac8207001c0f440f9800e077a07ac00703ad03ae00384ea81c3060cb3340db810e2f7415140d58c96042401d40d18a4607cc76a93cd1e7502e61ea80b8818b0c2c1868a6f08da321a05cc451136e0a32042c0ad018a021406a80de810b031411480ad014a0b4404a802508da08bcac980db123e021475b8a810a56034405c83f501c257041df8bc281c309d412e900e81a311b4540852b004a246475b85bb049615f49e080d101c20ecc1fa80eb04ea09dc83640eb97862b5440d8bf281c3000419b834311fe0f12042c095004a0384042899504910386012891f08da263429280e11231036e00082150d0a1a7c2f68983066e246454080e101b614ac2938d4481c30ecc4f688cb04ea02ec2f8906e81bf132c29f40d5818a000418340c58452009444d80c5045200942368a99015a035406dca810a5602ea06ac001045e08541148025113611b454c80ad05a2025411880db038e035206dca9911360c8406ac919150202ec0f685f10e5a)) (q (ReplayFast.packedGroup 6 0x31635b86f9018a00ec03483a101f600ac28280f709a2114c25f855b2ba503ee1d18068818b078c0348ead00e300ac35b95d280d300ac35b80ca80bb04fc035402b80ba01a40388f33030a003400d82032a9a270c02780ad004a0364282814105e207ec37c866b23660c5c11b89ab1cb200ac1208339028d017603480711e660614006801b040655344e1804f015a0364282800100ba094c00591b302820bc4015d42d005607ec062849b17364142062d2ed20ce101c60f402b973600aa02ec0690406553403880c51e6606140128505074e01748d9951c80bb0034071806900e2006c101954d1386009406280012a763fe402e40c580021cfc335839b06c501c600680ad00e20d0404ec00b038501c600681ab0272080c03480e3039a0094282820b09a101a600680a30152006c07181910a0a01a40a280251f0901a600681b7014602a400d80e303221a7c0a281af004a14140f6803b00421b0448384d0806b288c52f803514de01c453386c500d2140c4e395d280e3297c2838069870e04d4a178159109e04243e7889300f100d633d838703f239f4531402986f601f40a08029006a01a453486a7026e29943478a5f288e58bc52e8a6f06b20e5c457406988da00a41cb8baa806b00a40a082070732288a014c37b00fa0504014803500d201c404e88af14be58bca5f80c4813b050423680252b4e2bca034c14106f600a401a806914d211b4b5a8c7e80d30504353813514b611b461d830d186100a6034809d0a3a05041bd86a7026a296c2368c3b029e094c014409d8282025e534808d88da0f22038ca69004a2bc2034c3a1028200fe1038a22805300a410381410c2e0f24087837b0e721a9c01394c32cea04cc0988097013a25344a4874e806b17445db94eb175900a61bd814114d2288c51f86a7026a0e5c52d40278e7258943534005800a3cdc0028f77006a009c01f8f7104ce00a201fc00508823dea014ce2700523dac0038f65086e3dea01ac0051b2900a624d961d1141007e02380fb28fe083c05a4005800a007c7d58d9f04aa1d344328c251f4d007e07f8035003e01a40148dab10221d8c3d0803f12d23c1419f8e7480d300d400f8dab00d23c1419f826b1ce901a613a8daa807f015401c802700d2365c4b480d9020500d601a941910221e8400f8071007e35d41a08b131b0501c601a94190e9a1ff440887a1004e22847e980711c12128473780071cca10dc73c4071a83220443d08fd3006a009c13381ac806b50643a688650ffa20443f687630b3200d400f80270a8e0cfc1a1833904fe00fc205805500e238640288e15108609ec34980692ae61444ac180d906120e34369890b07c60eac7084071a83220443b180270f1e128477f80071dee10dc784403f804e35bc01f84a11b4a001c6cd84371b5d00d601a80271f8e006422080071f6d00d600f85a9283220443d080351cf23f4c6d74035a83220443d0801f0b5210dc22080351cca3c6c1658c98806b506440887a1003e16a401380071cde3f4c0384005800a007c0468e2101e2044476381731b1e204440680350f4220941f4856902320ce472d4119844e3c4c1658f58811b001408c808d1046202c0b9c2551b1d046600f833b1d8d0016002849309360464088c1110119046608c81bf02e609543a685b310ca3914720417382e6009a0dfc0271c7a05ce133801f06763b6208cc0271ade099c6d24005800a1ff43a68028800b15142a3811108fa11ec002856908150446411880b0051009e013855f02e5009e2a28543037e04445cc85491a6e009c23081188223009c088844502e6071c12e84e91c823decb2a803f1f8d096625c80f8837f071c0df8259038e0444013801f0a8a151c2a182611a92111412e8e4108aa14dc37686ef1a7a03e425c965484c30974299825908be140c013811109d211140e38111003e192c38387030dfe150c7208f7b2caa00fc6a08d430c4221f43724259838e044401385490a8a150c69b825d088a05cc2748d312caa39020e3c111004e071c12c425d8222009c12cc439088a3e5a11dcbdd085d071e0b9801f107e071c0888027088a3dec7d58ee1011a208c40582551b5d071e19d801e82e70444013844508863eea08cc099155d044679b80ff9ea250643a688650b66363c7228f588053506412a8daa804f377400f8dff088237cc6f18d6904aa203441280291b7a009c6f6833b1b9a023631a80f307d100a66fc80291be6378c6ee84a1007d00a66ee8029093637b4013c55f003e18ec6ff84371bd23d2c274957b004e14dc25c86ef02e500a60148d68807f098478f40299bc6377412a874d0ffa3c7c6fc401f807e08ec00f80ff050a00a40888ddd1eb23d2425184951c423d0c0d38e5b011a1e5cb24408d8e9a023421d8f3c811b03ec023956306c2083c79b808d1d190446014828501fe007c01f823b093e09647dd8df3034e39bc08887970e9a09547b84111a7523c8a014c0ff003e00a408c8111034e06b40e3844104ba10d47cb425d808e08ec2a285432ac60d8415481931e5a1b84296825d1931071e00f8029023203fc08881a7035a011c7dd84371f12558c15491368223007c014828504760a3408841ad9cde110473c4111822238da014c0ff003e00fc11d85450a8637747ac8f490dba10ec79e8089035a1e5c422852d03260d8405980b71c42) (q (ReplayFast.packedGroup 6 0x35b464340f3a9ca218c07984b681a750bc4278893018a1f3c2fa9499190a0a1c11a95f4818b17d41cb95d31876002c32584e127e102d61b78c4b00120f44643407b8aa61d2464284c915e650bc9df884f00121dec3e7889308a2332cb208c3b00f6042403c40a7814e002405a81b3018a1494234830e818b06cc2348a9e816b11b405a8525153d02d623684c2814f029c5a28b3b0a563012053c503130e029c4c28bf5015a294420f8311181902b62369412814f029c28a852702d22ff2053cb3b0a1a2cf44c38169167d02760ba87010299023e1bd87110055020e13c826d200d01ae236809f17ee2d043f88c14803f049c00f806b022205ca035c01f024e01ac04181a70362011c0478b630189023e05a811b0be9020e00d81ab0362028c1a089af04ba04b44ac406b8d5e01ac056809c80d7007c35784cb06f6049c0f1810914f62acc4ef8a25155214647a9401f803606dc0d5801f039a028c08989ae803f1304263801f06f6050400481270212198c097808f033209ac0ac817c803f02b40d881ab00360c4c07a80470982131c199801f00d6048ca9f80d308e1007e05681a7014e049c00f8f8b0c6501ae00d8313097d01a6a8594270ab10176234846d009202d4041801b175e225c0c0807d00120504ab1811102fa09ac3c0806900560804035811500ba04bc13888d105f21db462a884f109619e44188819096a11cc09495a51baa30da034cbaf000211b4024956308da52b400481412b4a2a2c50194fd0a0606e42f7812f04fe0b741428a5f188207f41d883ef289601a442b428582820be4a99427f983630b41e88c1c841f081c1074199840e06620e6c1d1039908b6367822c844700dc11140ff808a03fa13bc2530be907d60f481f484e305041c0418983122d420e6c1e1039909ae0a095f683bb07840ee426184c245dc8ab849322e10986ad984a12b110976012800b074d0936a95868d0d121012123c24d048d09563978cc0849b11b44f4406d8a3a1a9c0368556848f304c5fc82fb1799059e0b382d48483169c611423b82820caa116c29d078908966068bf72a324efa110c14129e9083e0a0959d15e5082e80382b520a904060808279019107ee5da85f114e107b611286908137026404d845083d7009461e41e581da00f20d2c4d5034a2e120eac5f12a3e1a6c27d4019803245f20e9c04519c1010602180412b5d071e59393d31405070e9b88c2a8237046c666871e8383004c99941bf869e00ec07e8365065d06cea698c110a4a2ffa0c2cbc5070a06120d6c00105b106660a084dc830b2954550837d151900f6898913d17263fa489d803d0ffe1d44612913282cb132447d403d8b3e102c0b283552262111421b844120f644d489c808909de504401e855f22663fa489d861f08ee0eeca5f844f0475059632591310bc221fc222843720f6001c89a414faab2070205ec14108da073c10182652c4e0dba013c10f0a3a009a03bcc6715d20e34628402b817a00ac1bd863c80570504004846d029e06640be8c9b19520e3462f8c410d7a1cac9b8807718aa00ac0d94077830a052c1bd939308da053c05e800902ca06640be8141193632a41a989c92b76213443d884f105654fc1c68c5f18821af462981bd0caa146c2398289151212ac19b815500ee17fa015c60707de19e40d6802a8367117c62841ad90a656ec23489c8833306140cbd5a52da506160a78c3c82cb053c61e816506f60cec0a7939302e5059605e837b051254fc00d837b017a00240a78339027608ac2d4816506ea0dcc4c1953b16d6090cac182ad0c461d1c29b4165817a0d6c0a7c01b06f6258205ec37b003625841bd817108da591c44d95a52da602f400482d9029e0b4c8028bdd2b4102f6a9f818506f611b40f2889b001202f40cb81a7009202244c186fb08d20ce41a3896500e2059428f831d04ee1a6c50e907102aa0d520cbc46d0d0102f60c2846d0d0256940c2837b11361b9c2368197009208c405380bd03a9065e9ea88970459061622f837b0036226c37395a52da6255411888010e8e1ca4ac0823509ce0a2c23689650b12157442587b712ae08e41fa8a930ba62fb20b9c46909a10596a718adf071a2fea0a7cb6305b1053609b9630828f1bb437780f8827709040a3413393325172098c247118a2942095c745140104460888119aa86006c2944111960a0e9408c811106820aa4000812b08da286a095c669010206dc3a286930036185c22f84c702562f44484827111d60882095c1b703321e340e94119822200043a2801b0c46182c35785ab10022aec194803a822311b421080b7112e0e941cd874508be11a435786ab098e053433185830c46569412581650f1a51dc245800116f61d1400d86f107460e6c38c81110eca188a088c37b02220ca40298ab88223006c35c81ea806b29b452d803514d1040e9bf82d32ac503fe01b936080b301640d940fb9a2a4eda038cb2306162c22002c0052a9501a6002877e8057001442f400980d252fc01580092ba501a603e8009801201c4144806880e300ac11484f2801300040048069805613ca004c28300e20b640da81af00d21bb4377802b00120d1c1268093032e0d6a062c7b9019501c603495d5297e00ac282807112da032a038c66b0002032c5598ab7144a0e5c12f88ee80d301c403480c5270204aa07bc13b09a1) (ReplayFast.packedGroup 6 0xe5ca4f8578811711ac23683b50099019e0a0846d0062118408d800d004a11ac08e808d08a2022c04a8ed51096206410780a900ce105ca7a94b7239e3072054c46b0a7e228a045c11d001a0504228846b011a034476a884d102a212c41c852308da00c4230811b0c6217c422596d7082e022c4908c4081170504228846d004a083c018811d05f6473c60d822101be51c2006c009011602a41cb83a3001a00042a0846b004a11b4069814127be17c407d40a9801a08dc2a08156801b0024054808b03061504006801f07d60cd406740d388da034a054c54108d60504046808b00020dec2a0846b004a11b42fa83a300160e5c32580fb13662ed428f81f9109e266c44982210e0233c2051c6551511022e0458141001a150411b80f30216028c05480e30a821a7c09c81810f4e17d2085c02500f63962079ceab1249022e0a0800d01461504004811d08da00c42f8846b011a147c94e8095004a083c0fc882d109a2054225808b2416084481d9289007206bc2fa823704060364230811b0c02547c90191df0512107409687cd251e03a40b5408b842a0a1c144822b043215041018025029e060c006812d01c60af40a9836b0115033e2a0806702410276117843280f70544235846d00ce1504ae38461098e14fc4f5807b0736027402681f1154e04ec54f840701e60214067896f0bda27b2079c39b043600940b380e301ca02042a780f30c9e4412067c085218d02761cd854104d227e4042896f0bda19242468339066e283438c8a9a80f7054423580670a8227ac29f84612b8e1a4c012807b013a05344fc8137123d027623589eb0a7e00943fd846d01b201344c781f1154e04ec01c891f15aa26342f889d1080e033c986407b82a211ac033854113d614fc26384612b8e009423680010d5e1ac435589cd009a2a7c0b38aa701ca020408584ff0f86187c4bd406782a211b40a0811d006217c40a8846d08d602342c08025041e07e42ae884d102a17d41d18253028200c408e869301b2019c18d852301be03340f8930d266605640a1406783260544236846b011a1604012820f03f21574426887b102a212c40c85f50746094c0a08031023a1a4c06c8461098e046c066899f0836056403d83fd0b66050c81d81f120aa14dc6fe85992aa621bc3a887ed02f60504131901b0422019c04e899b07ea0f8413f865105221e520a1c8a5028501ee0a0846d0062046c2fa83a3004a083c0fc928f057e4e8c1ec861300f6306a0a1d28925be0554067814322b105662049055006611320abc46d04ad0546004846b0d05053623580df13d64a74999827b20dd050e33483431a8d04f6a6e92a082774a6c30f929c8107020ca9341378be2084a085c025027a0544217871f021504d600995ce826716542b58244825f187c02641298ce20942091c0dd183d0476236823a80f307dc09a94c900f1046e0a08610822b11b40188025030e0bec1e481c3277d044e60e8c5718a211bc620410983e614ba07dcc8915ee097c61f4041808243fa04fc78111522fd204ec51b27b901ae19a826e809b032c5fb8c0100d62f6c04e8c0d0996091c0268505182a19540128a990412027c0fb801b01f62f9cb69818306421c2c38b86d10786302c2fb84b11772301c3f583c081f7027460684cb048e01342828c150caa027c0128a9903ee1af41e880a7141101ae04e8c0d0996091c0268505182a195404f8737004a2a640fb867b152a18bc08483d10bea204c5f3404d813e027460684cb048e1cdc0128a99168201ac0878743014e068c08e8bb917ce057c36380f9049a01345ed409d813e009439e80fb06f657040898b41288e50945f3884f109659044188839013a301a089c01b028227bc5dc40fb813e154c0fb801b0bea029c4f78b41044a043cb17806d2cea305404a8bdb292a589a04ec09f026e1cf40129447013a51b45f38c0b106e570207bc1bb01f628ea079cda90695039e30f80d3828200c2062c14118ba0bec0e140bd937e096205ac02502be03da03dc58f06425b4c121934b0d9e143a026d6691d2900c60188c7f08d6574a018c0bd099e316c05a83f50bea31bc28c80bd00f609dc00d897115e60dfc61d942f0d0a399c427884b109a1dec41887b70fb6206441c93cb1852574c17c8929190e0314328865701a6312ca238451040603cc18a8323076e270c0e4817902ee01340b6849d02ae25bc07381db0e763194018816b29190136b448c7d0bea1a1400d8e670646270c101896f0216250c4d787cd009903ce3428e6706ea07840a189c32771034e6148685075217b4b208321025e31dc1b9823501a603cc25a87050cfe044c63e86d112765b4c145845105d2072c259411389c6137c0e582ed05d103ce2398475171631f2069c7010d7612d463e84731715031605e8c5b016a0dfc61d8929190e31bc28c95d3285e213c41583f51e72031435a86bd08e6312c25596d301d90316a17884d10f63ce44d286bd18fa312c1908b8a80f70dec03d8c5a817b321462d80b52ba60e3410340b580f602d42908450816b002428f8c8680f7006ca1793bf0bea213c05a877b1126031403d8c3b2c820c8463b813b2ba6081c05e8dcf02120d14115818b2c4e04cc132407ba77e50bc4278893018a02d41d487cf106209dc0ff80d315e6081c53582f9099e3214270864b01e631dc03d8c6f2b8a)))) (q (q (ReplayFast.packedGroup 6 0x3ce0058ab281e3006c34e40ed80162ada072c00b2bb1038e0058f9a81bf006c08240b3801602ca05bc00b016d03660058a7281ab002c52640d380162902067c00b145d03360058a468193002c53740c58016297a05ac00b14d902c60058a5a815b002c52e40ab80162912054c00b146502960058a588147002c5424091801629d2046c00b14fd02160058a608103002c541407b8016295a037c00b144d01ae0058aa080cf002c238405180162a8a027c02904f20082021c35f0a2500a681f804300523f6a021c02100863ff4824903f047a4102021d0490086410c21b903e808700bc000902f00920084005801b2ac60224059861f0d46023c4ad804c805f002c4854029888a4122013c14703ce228a012c13f2741008e1cb85f480434b4495684452192002c96884412596004c0448ca700a2010c2cf8007258a03c424d840b100e1e8401080b3208e012411191a48043064c580400d8282221a005c00d004a11ac3fd802708da002c1bd800100ce0b6404a9413150224640368a9e8017009c2fa80290016008c333866b0cde057c006846b004a006c268846100420d14169937f005e1bb43778539016a03e40c4829d0d1e0cba017c0250016008c235846100420b4c9bf802708da19ac3348029068a006c50189651532226c50a83230a32228cabf806b0c9e07c2010c0250016008c335846b09a2009c3de802f049200bc0118025001619ac23584d10f7a009c01086ed0dde26a2010c0250016008c335846b09a2052401080271136530425f91b3140613dc027402f804a002c011866b08d6134427e800b0046006c012846b0cd61344013815f130201bc33789170f7a226c117833900520034017807b05ca4f5c2f4407b8016009401380230cd611ac26887bd113608bc230801b0122013c0e881dd2706071a027c0250016009c011866b113604e4593402f922e1bbc29c819d031a12f425c85012ce23342014c06700460034012834301020b62011c0270bea00a40d680228053002c0a8800b0df2099c090802380ce1184042956d0036002c229802900ce01ec37c822f001a11ac01280e301ca0294133803b01fa00bc2688023028a14e4027812c810b1184014806700f6009c042808b151e131411c869b048d022e547813480cf009c2fa4029804e00a42fa404f89da06f2014c00d004a1a5a013c027050e0004141402780160544014802704520874006802508c211b4027815d26fe019c06484c5028200c434d80c480cf00340008066809f002c0148ac5004e013c0458001272606a2045c00b2a56085c12186a9045608a4230815f001a11ac192836d0b221a7437c85e90a0610a40a08451022a044a033c46102ba55a2027c02704520034235802508da07ac0a08031041e0f2418d80ed019a1474b3a96d48053009c1148001004a11ac005866b06720d0c2689393001a07ac0f24027846a002c006846b004a03640eb82890cd60e5c013814112b611440148aea804f075c144839706f60d0400583350cce19ac3258669042e2b142308253001a11ac012937f09a2019c1548ead1916025407280ab028a04e404595a129620b0c027817f004e13b4abf84ff01fe087c9d787990b0e1d4415a84a103e207046f0905a804f15f411a8217001a0094235800b0ff611840af846d119a12fc2818673004e02340518d5305f6349a051cc2f0d42223c44c89e70ff2343c5c68e6319f1023657f8cc9191e32ac58780b0804f00942ab884f1096224c678802713ce32bc0f48b67193e511c5814027804a11b45c78d3b164a009c699408b9916285c15d828080cf3574a008ba9039e52542be86988017019c045822905b20294055800d059a006c00580ad08c2571c9bf80a90c79022e03d800d011602b4005808d048e2fec0128b39019e028c56995bb109620e4291846b0ff611845f686010c6207545f9883713d9028e123802515a656ec426887b1672148c069870117de17c405140d3804a11ac3fd8e7d17dd033e56995bb109e224c291889b17a653fc33d9675062a035467840bb847e174a046c00b0176003423684cd015a022c123802508da59bc48c400b80ce02b4236804d0c7a033c056846d009a022c006837b0746023400588cb277e59bc069400b815a11b4026800b066a0d04033822905a6022c154800d08d60364b2b8ad915c614ecabf84ff038230e40e280d1a61a10dc98040cf811611b403380ad009a1604006802508d61fec1148d2d163e2e1c76a884f019e0e8c1cb8d2b07f23372067c63d00cd02b604580ad00f6033c18680d081a711ac5d040d1916e0bdc65785c703f5033e01280ad00f60c34a1b838f05ee284a056c07b08c2022c2368253001a11ac01280ad1532033c0688cad170e3444446841701a614fc50140d3801a022c033802508da2a640688d11195a2e1c2918001021233cc41b881b1a410346b178a80819f34b41798cce815b022c0068253004a11b454c808d015a033cb178d5709b233aa067cba509b22dba056cd2b09b23372046c02508da2b1c598962f163d022e23580ad00ce08a4045808d0512019c1148253001a002c19a801b05b20b4c56c80a9815219a4235853f13d607c4327957e8153019c114800b05060e5c0108128811b571c033408b80ce11ac2368d55011608a4236800d08d62e7c69283dd004a2cacae38d530c7a) (q (ReplayFast.packedGroup 6 0x53ba018c63d007a00c440b803d00563aa201ec01d016e117c09a8141082e111c28184691d5200fc228801b007900fe034853e807b01dc4e485571096330c0e1403180ba0a22006c013262248cc991800d23ed008e818903b007e27c4011811b033d008e4f8803d086e110481990370046126c0039034804700c40118437206602240248441206e05ac4b580e90166064c5c9803d0b3e518a011c171004500c60a089f1206200f4018803f888240da018cffb206210dc8198007286640d2011d03900a60a1c097400f803a00c40c9803f001e0f741e780c9015a0c0c36380b50e6e008c05a803f0162002c74a864b020d00c61bd831105f200c4500874100c21f5c616400f81ca00c400787411401003e228810f0a4e003c1bd806b029e317c2c98a770f0a31643bd93b12c5101ae072803108a2149c007837b00d6164c9e587f307ee04ac4d6406b88a20dec04d87d7019101a6004866b0e7e132c4f24063815e0272030c01d0331016e1ad800480a307440df404f83e601b2012c19305fd000e15c8002803b17d41d085f5022a00740939409051201745b5401d8bea0a242fa8287022a0174a9f807d297e11a400e80b91316132422f853f02f635e4451401d822a017403e94bf08d214fc463401b83e607bc04b4005800a032ca9f95a50c2e0dec02d85f500020c14169828b003600941a88399009e007403d814905f201441bc80ab08d204c4add81a11096018422f87b710322fb405d946080a3016c065804f003a0be400283050bea006c00082d3051608d422f846917da027c3dd85d2809f001401285f501960004182805b05e6014c027808302da0d9c37180c0804b17d4002800105b20b4c07f83a700a215f4ad0802500a624c412481630b9e03f2012c005019611a4098801b060a0dec02d801d00f60be40fe802517a50146065805b0496014c00e82f917a60014065801b060a01ec00e837b08d204c40fe8025ab8a04e200dc05b01fe091c03882f300d5001602d802505ea0bf4026953f2b4a0be42fa80ff048e117c2348bed0262029c30381fd0e6a512c425881929e23c5420b8bf300a20c1403d8063176202ac002963f0cf2033c06a947702960ddc00d815326ad018e0fe944b10961edc169828b0ba608d40b8405180b6009417a82fd009a0c1407f805b004a0bd412382f90bea0bf40268bd30cf6117c5f680a708d204c40fe87352896212c40c8f1517e653c420b884f0f9e181cad2807b000a02acb2b818f062a1d6c5be8143290d009607f806300d6018c0668053046a0144395806300b603fc2fa8113009e00940a684ad027a1d1c36f86e3026204dc0a18177099201a4061402580a21b4c0898269009e17d4118953f2b4a1cac031805b0dce2ec4085813b0e8e006c012813102b204f403786df0dc614d4034827901861ef481e405180c60334089830500a1018e02d82f3003a032a02dc06301960c1405195a501fe020403c805b01220e2c134804f027a0f441ee86df01b202a407092a304f240f202dc063019601e42fa95a500a611a404680d3135209243a0805b0002028c28f80c081a701e4029836700c6032c03c85f5009e000404180c1060a1b8c05140c180a6117c16982d9139a035c18281910069018e06981fd00f20c2c07f80c104ea09e40318a0f09922bea060c0790616032c22f8ca30182034c07f80710e6a17d40b78b5f001205b428f853d012a0b6416b821d26fe0402069c0cb08d204c203cc17900f6032c5e180d302422f240fe80ff048e04cc59980a704aa213c3bd87cf1126051c5668a9300f219b45df81971781051e0bc807b178604845e480ff048e034c0fe813316660f2c5df86392b8a07d2099c17900f6032c5e181211792034c07f82472c7e58bc5e08a930c7254fc4c5412188d2032a067cb3316720be4067407b97f62f3c17c807a81572f845e082f9015503563d480d481ff032ca9f874501fe1acc2fa8111035903fe2c187450c46182c09040e384e63bcca59813281a303441828001068219ac33480ff09a20e84020800901fa038c05b8da905520594a6b824f028e019c2278a9f285a0984113826d0f2e0134053874d0c3e07c46e3930c82cb0004182817c81ff05e40008505016e03f43a1839712b6322c14182c304661b1c04940d180120342020c1d301fe0102068c001016e0344169415f9fe60dc48b040d1816e057c07e866b0cce0004043899702fe051c34780d10d161a3c0b283a682ff0c1419a834115b2132427f80f701f6043c082417d8506032a0afc3350cce19bca0082bb045a07640af4179860a032a068cc8b05a60b0c141408faafe13fc0e280d125b500d6234853e8017002c01a401b8036023a0bbc00b0349040e005810282eb006c5c84131801604c20b9c00b0555003e005800e82db002c152416b80160d1a07bc00b01ed05a600581a682cf006c140415f80361c520aec00b04d50566005858882af002c0be40d78016035a0aac00b13bd054e00588f082a3002c653414f8016305a0a6c00b030905260058a1c828b002c0ca414380361c4209fc00b112d04ee0058a3c8273002c50d413780162442096c00b2ac5030e00580c28243006c332411d80360c4a08dc00b0725045600595d28227002c44a410b80362002065c00b0195042600588ee820b002c55440fd80162da207dc00b1449) (ReplayFast.packedGroup 6 0x2a001c0031705003e001957e801b000c8cd4007a33a000e0028051009200340018ff5000e0e5c1d18253043a05040298283004206b4068820b094219c402f906e801b0124001814104a6001c4b487990ea21e5c3a6879f072e0e8c1bd821d00a6192c14180c700420b64068867100be00348be84a1266500363b080450b4e0fec017820d001a126c250930d24d6090402a8cd701de568c301400d86e2458a003c02f000e003c0019055006e094c0a0821f25f649448ac80ef0f3e0834010895b25be0ff402a8cd70eaa113c20e8074800f000c82a90d901ba050497d8f3525bd000e02483a10746094c00880130006014c0688441086e0034063849b17ba19c4003905f20ba00f42af95650c7613440ef80270179001e129821d008234343cb80110026000c02980d107460e8401484410c96031c5ee8437001a126c3cc87510e9a16841bd802f011210bc9e0844f2cae009400c800720d252a482c93890a223a6c2d9840d0abe18740ac8aa48033004c001844120da08f482d400d81a20e841d18ff31fde0224a0884ef007a157cab280f9003213446fe81b5097a0132001c0130022094c10e80411a1a1e643a885a1072e414c00190510506187c0b585cd0b5a0942001c253043a004400980531fda00a4068802f204216841d1843b0336413421e80032822413c80b863b1c1a13d401e80f9001a011a009c01104a608740208d0d0f2e1d341d083a30086014c02b80d10882004c044941100ba031c24d8bdd085e4f04227845d007a1344257800d2c164c2202ec0d1043a0a0c1cb83a322ee05ac0944057843a014c14180430022094c0208d0d072e0e841d187b526c610dc22080d117ba19c402b849b00ba017e0b5825080bb00f498093070112504421793c108ba003426840578086014c1d1801104a608740208d0d088210dc9b182830c9605042d083a106f6057c0b580d10abe55948ae8019004213440da80630112115c06f4053805e00ea021c011043a0e841d1802f00760a0c021802100a64bd42af84d106b603440b5805680a700844ad802f08762b64973404380860874141802f007600441cb83a10746014c2af84d101a205ac1198057807a559429b80bd02ea0474b38405384a608740208d0d0f321d440298141184a4b6c30f86e301c5014e61292a480230874008400b8c3e002a017c00500a60e8c1cb83a1043a0cd418a8015004200d4018803905b202fc019801d005e012a029c00500a30874144404d88ae03d2025c035007200c401f801b12c60052024c0210096001402482888097012400782d88093005c010402f8abe1594260802f02d2003c1448004805f096cb35811f19cd009e22c802e803b157c3a186f70d8652f4010801d298257543a186f908ba009a023c28905060da40f6400b80160132021c00b01cd00fe00580f6807b002c2b140398016042201ac00b01f500ce00580f28063002c076402f80161852015c00b0e9100860058114803f005c169401d802e2aea00dc00b02a900660058066802f08a4002401580160412008c00b05b20452006c48709720492005c005001600340088288801b002c006801184520172006c00b001e0c1400682530c2e117c234801113d602dc01a82a905a64dfc04740118016117c00882832b4a005ca3b93c7020615f400a95ee802f0504005845f27a60c142348043001e00341298617011d0046008816300160a0c0b5845f02890046005828302d6117c0a2800b08d2117c0078111060a56940f084d1097637c49e389d50b0a2f74028400f803e011c0b0400b82320044234800107420e5c141823505b205040ab815d00c2003c005401180224d5c008828904520074030822b028254fc72c802b01e22d4c032401188d20a24114801d02b20d6c311872902ba15744258839103201840ab822b297e0504a9f8417002239640e1802b071a03c4a5b8d0b084e01da008c41708d20a24114801d02b20d6c311872902ba1574425881902ae0184a4c814108be056c5768b26801f586c4698c30801b00c41d1800f00ae569423482a908be00c400b92fb003200449918435038200340178087239605448be955f0a7e37c46fe9339036a18ec07580d70505003612982d304fa003200cc00f08be022a00bc0130023117c9bf895b001f050400780b70062017400f830508be044400b937f0032012c00980112abe036c99c4017801e01740188283022211a4ad28141016e04fc00f830508be0dec12994fd07420e5c4d9800b0036005c74e80410ca6006402580130022083428482b520e64c8c919879f021a017c03f8754803700c400780b7060a0e5c02e82830222050409f801f025a006402580130022557c0949338801f0504018800f21ea111c00990d708d23f8401c801b0002424a00dc03121ea117c9bf90a50bb6094c30b82b5048a1b4c29b84e921da126424d90f70682421a007c45f001e4dfc09a400f801e111496e803104a6185c829921f00aa006c13e82af23d5006e1298669024646c2007d233001e01cc0c9825320e64c4406e803301423cac326400f826a117c9bf814108a2105c23480310c2e00f4007801b21ea3f8485290d70bb600e450383dd0041006e228801b013205cc05280850e7a14842f994b6807b117c9bf8141082e11a40a7814108be42945008729018a30746288c5905be))) (q (ReplayFast.packedGroup 2 0x2600e867117ba012c56e8205022d000e0058001007600141cb82d90006134458d82831916007c0088009015e00ac00681b5001e179c14d81668023000401d800b05b2000c04a8035002a00cc027803e8007130400a848d000500361cb805905860ef402d809280171d9c00240078046001c0068e570512) (q (ReplayFast.packedGroup 1 0x571c002400180020dec31e80048003000400b800680030124000800b0006007c0028397050600240d68005072e034401a80310036005401c802d0065) (ReplayFast.packedGroup 0 0x210002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36588 : (runProg 6 (evenMask 217) (s36588,get4 s36588 0) p36588).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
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
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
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
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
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
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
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
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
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
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 51] [30] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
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
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h87 h88 h90 h94 h96 h100 h102 h104 h106 h108 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36588 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3635,(R Z6756 u68 68),(R u1 Z3 1)⟩,⟨(R u79 Z785 79),Z4676,Z7422,(R u79 Z785 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5295 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2814 63),(R Z6096 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z218,Z3830,Z6893,Z218⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z4810 u87 87),(R Z7644 u98 98),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2108,Z5413,Z2108,Z2108⟩,⟨(R u63 Z3037 63),Z6232,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4120,Z7045,(R u65 Z449 65)⟩,⟨(R u24 Z1194 24),(R Z4963 u87 87),(R Z7772 u99 99),(R u24 Z1194 24)⟩,⟨Z2347,(R Z5691 u106 106),Z2347,Z2347⟩,⟨(R u63 Z3237 63),Z6480,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4312,(R Z7172 u118 118),(R u79 Z646 79)⟩,⟨Z1401,(R Z5140 u96 96),Z1401,Z1401⟩,⟨(R u113 Z2532 113),(R Z5982 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3451,(R Z6599 u99 99),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3697,(R (R Z6808 u68 68) u98 98),(R u65 Z25 65)⟩,⟨(R Z886 u26 26),Z4734,(R (R Z7451 u98 98) u118 118),(R Z886 u26 26)⟩,⟨(R u38 Z1881 38),(R (R Z5320 u87 87) u106 106),(R u38 Z1881 38),(R u38 Z1881 38)⟩,⟨(R Z2880 u40 40),(R Z6131 u98 98),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z268,Z3874,(R Z6935 u94 94),Z268⟩,⟨(R Z1071 u87 87),(R Z4857 u96 96),(R (R Z7685 u116 116) u118 118),(R Z1071 u87 87)⟩,⟨Z2154,(R Z5453 u87 87),Z2154,Z2154⟩,⟨(R Z3094 u44 44),Z6298,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u90 Z488 90),Z4184,(R Z7097 u98 98),(R u90 Z488 90)⟩,⟨(R u90 Z1262 90),(R Z5010 u96 96),Z7814,(R u90 Z1262 90)⟩,⟨(R u38 Z2363 38),(R Z5744 u96 96),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3259 127),(R Z6518 u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z693,(R Z4368 u87 87),(R Z7240 u94 94),Z693⟩,⟨(R u90 Z1434 90),Z5188,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u49 Z2548 49),(R Z6008 u68 68),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3496,Z6659,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3739,(R (R (R Z6830 u68 68) u94 94) u99 99),(R u1 Z43 1)⟩,⟨Z951,(R Z4769 u87 87),(R (R Z7585 u94 94) u116 116),Z951⟩,⟨(R u38 Z1941 38),(R Z5352 u96 96),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u113 Z2953 113),(R Z6163 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3980,(R (R Z6982 u94 94) u98 98),(R u15 Z309 15)⟩,⟨(R u24 Z1089 24),Z4909,(R Z7711 u94 94),(R u24 Z1089 24)⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z5496 u87 87),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u127 Z3151 127),(R Z6406 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4251,(R (R Z7118 u94 94) u98 98),(R u79 Z545 79)⟩,⟨(R u90 Z1330 90),Z5070,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2401,(R Z5847 u106 106),Z2401,Z2401⟩,⟨(R u127 Z3292 127),(R Z6546 u98 98),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z723 u94 94),Z4502,Z7279,(R Z723 u94 94)⟩,⟨Z1493,(R Z5210 u87 87),Z1493,Z1493⟩,⟨Z2652,Z6034,Z2652,Z2652⟩,⟨Z3553,Z6699,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z152,Z3773,(R (R Z6860 u68 68) u116 116),Z152⟩,⟨(R u24 Z977 24),Z4791,Z7611,(R u24 Z977 24)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z5390 u106 106),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R Z2991 u26 26),(R Z6200 u99 99),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R Z375 u40 40),Z4038,Z7010,(R Z375 u40 40)⟩,⟨(R u24 Z1135 24),(R Z4937 u87 87),(R (R Z7740 u98 98) u99 99),(R u24 Z1135 24)⟩,⟨Z2317,(R Z5607 u96 96),Z2317,Z2317⟩,⟨Z3196,(R Z6443 u118 118),Z3196,Z3196⟩⟩,⟨⟨(R u108 Z595 108),(R Z4288 u106 106),(R Z7141 u99 99),(R u108 Z595 108)⟩,⟨Z1366,(R (R Z5095 u87 87) u106 106),Z1366,Z1366⟩,⟨(R u104 Z2494 104),(R Z5915 u98 98),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3357,(R Z6568 u98 98),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z751 79),(R Z4548 u96 96),(R (R Z7343 u94 94) u98 98),(R u79 Z751 79)⟩,⟨(R Z1521 u26 26),(R Z5247 u96 96),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u113 Z2739 113),(R Z6066 u99 99),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3595,(R (R Z6728 u68 68) u116 116),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3642,(R Z6767 u68 68),(R u1 Z9 1)⟩,⟨(R u79 Z793 79),Z4692,Z7430,(R u79 Z793 79)⟩,⟨(R u38 Z1730 38),Z5303,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨Z2829,Z6103,Z2829,Z2829⟩⟩,⟨⟨(R u65 Z227 65),Z3848,(R Z6899 u118 118),(R u65 Z227 65)⟩,⟨(R (R (R Z1022 u68 68) u88 88) u116 116),Z4834,(R (R Z7650 u98 98) u118 118),(R (R (R Z1022 u68 68) u88 88) u116 116)⟩,⟨(R Z2130 u106 106),Z5417,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3057 127),(R Z6250 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z459,Z4128,(R Z7057 u94 94),Z459⟩,⟨(R u24 Z1198 24),(R Z4984 u106 106),(R (R Z7784 u99 99) u116 116),(R u24 Z1198 24)⟩,⟨Z2351,Z5704,Z2351,Z2351⟩,⟨(R u63 Z3247 63),(R Z6487 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4326 u87 87) u96 96),(R Z7185 u116 116),(R u79 Z657 79)⟩,⟨Z1411,(R Z5146 u96 96),Z1411,Z1411⟩,⟨(R u113 Z2536 113),(R (R Z5987 u68 68) u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3458,Z6615,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3707,(R (R Z6815 u68 68) u116 116),(R u65 Z29 65)⟩,⟨(R u90 Z901 90),Z4747,(R Z7466 u118 118),(R u90 Z901 90)⟩,⟨Z1917,(R Z5324 u87 87),Z1917,Z1917⟩,⟨(R u49 Z2917 49),(R Z6136 u99 99),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z284,Z3879,Z6945,Z284⟩,⟨Z1076,(R Z4886 u106 106),(R (R Z7691 u94 94) u98 98),Z1076⟩,⟨(R Z2158 u44 44),(R (R Z5459 u87 87) u96 96),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u108 Z3100 108),(R Z6312 u98 98),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4196 u87 87),(R Z7104 u116 116),(R u90 Z499 90)⟩,⟨(R u90 Z1268 90),(R Z5041 u106 106),(R Z7837 u116 116),(R u90 Z1268 90)⟩,⟨Z2367,(R Z5749 u96 96),Z2367,Z2367⟩,⟨Z3264,(R (R Z6525 u94 94) u118 118),Z3264,Z3264⟩⟩,⟨⟨Z697,(R Z4444 u106 106),(R (R Z7248 u98 98) u99 99),Z697⟩,⟨Z1447,Z5192,Z1447,Z1447⟩,⟨(R u113 Z2576 113),(R (R Z6018 u68 68) u116 116),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3505,(R Z6666 u118 118),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,(R (R (R Z6837 u68 68) u94 94) u118 118),(R u65 Z67 65)⟩,⟨(R Z964 u87 87),Z4776,(R Z7589 u98 98),(R Z964 u87 87)⟩,⟨(R (R u38 Z1946 38) u40 40),Z5359,(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨Z2961,Z6170,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z318 15),Z3988,(R (R Z6989 u94 94) u116 116),(R u15 Z318 15)⟩,⟨Z1093,Z4920,(R Z7722 u94 94),Z1093⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z5504 u87 87),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u127 Z3162 127),(R Z6412 u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4261,(R (R Z7125 u94 94) u116 116),(R u79 Z556 79)⟩,⟨(R (R u90 Z1337 90) u94 94),Z5075,(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5853,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3316 u96 96),(R Z6555 u98 98),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4522 u96 96),Z7289,(R u15 Z731 15)⟩,⟨(R Z1497 u94 94),(R Z5218 u87 87),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2668 u36 36),Z6043,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3560,(R (R Z6704 u116 116) u118 118),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3795,(R (R Z6871 u68 68) u116 116),(R Z164 u36 36)⟩,⟨(R u24 Z981 24),Z4795,(R Z7627 u116 116),(R u24 Z981 24)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z5397 u106 106),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨Z3002,Z6210,Z3002,Z3002⟩⟩,⟨⟨Z406,Z4052,Z7015,Z406⟩,⟨Z1155,Z4944,(R (R Z7746 u98 98) u118 118),Z1155⟩,⟨Z2326,Z5648,Z2326,Z2326⟩,⟨Z3201,(R Z6452 u94 94),Z3201,Z3201⟩⟩,⟨⟨(R u108 Z610 108),Z4297,(R Z7149 u116 116),(R u108 Z610 108)⟩,⟨Z1376,(R Z5101 u87 87),Z1376,Z1376⟩,⟨(R u49 Z2511 49),(R Z5955 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3375,(R Z6578 u99 99),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z755 79),Z4628,(R Z7354 u98 98),(R u79 Z755 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5256,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2750 u118 118),Z6071,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3602,(R Z6736 u68 68),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3651,(R (R Z6776 u68 68) u116 116),(R u1 Z14 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4708,(R (R Z7441 u94 94) u116 116),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1788 u36 36),Z5309,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2846 127),Z6111,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3859,Z6909,(R u65 Z238 65)⟩,⟨Z1038,Z4847,Z7663,Z1038⟩,⟨Z2135,(R Z5440 u87 87),Z2135,Z2135⟩,⟨Z3068,(R Z6258 u99 99),Z3068,Z3068⟩⟩,⟨⟨Z474,Z4144,(R Z7072 u98 98),Z474⟩,⟨(R u24 Z1202 24),(R Z4991 u96 96),(R (R (R Z7794 u99 99) u116 116) u118 118),(R u24 Z1202 24)⟩,⟨Z2355,(R Z5729 u96 96),Z2355,Z2355⟩,⟨(R u127 Z3251 127),(R (R Z6494 u94 94) u98 98),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z669,(R Z4348 u87 87),Z7226,Z669⟩,⟨(R Z1415 u26 26),(R Z5173 u106 106),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u113 Z2540 113),(R (R Z5992 u68 68) u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3464,(R Z6619 u116 116),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z35,Z3719,(R (R Z6819 u68 68) u98 98),Z35⟩,⟨(R u90 Z908 90),Z4752,Z7485,(R u90 Z908 90)⟩,⟨(R Z1922 u102 102),(R Z5341 u96 96),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2929 49),Z6146,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z294,Z3883,(R Z6969 u118 118),Z294⟩,⟨(R u24 Z1080 24),Z4896,(R (R Z7696 u94 94) u98 98),(R u24 Z1080 24)⟩,⟨Z2203,(R (R Z5463 u87 87) u96 96),Z2203,Z2203⟩,⟨(R u108 Z3116 108),Z6334,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4212 u96 96),(R Z7108 u98 98),(R u15 Z513 15)⟩,⟨(R u90 Z1316 90),Z5055,(R Z7842 u118 118),(R u90 Z1316 90)⟩,⟨Z2378,(R Z5819 u106 106),Z2378,Z2378⟩,⟨(R u63 Z3268 63),(R Z6530 u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z708,Z4460,(R (R Z7254 u98 98) u116 116),Z708⟩,⟨Z1455,Z5200,Z1455,Z1455⟩,⟨(R u49 Z2596 49),(R (R Z6024 u68 68) u118 118),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3522,Z6671,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3761,(R (R Z6844 u68 68) u98 98),(R u1 Z89 1)⟩,⟨(R Z969 u87 87),Z4780,(R (R Z7595 u98 98) u118 118),(R Z969 u87 87)⟩,⟨(R Z2001 u40 40),(R Z5365 u96 96),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2971,Z6186,Z2971,Z2971⟩⟩,⟨⟨(R u79 Z335 79),Z4002,(R Z6993 u98 98),(R u79 Z335 79)⟩,⟨Z1108,Z4925,(R (R (R Z7730 u94 94) u116 116) u118 118),Z1108⟩,⟨(R u108 (R Z2291 u106 106) 108),(R Z5508 u87 87),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R u127 Z3166 127),Z6420,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z567,Z4266,(R Z7129 u98 98),Z567⟩,⟨Z1341,(R Z5081 u106 106),Z1341,Z1341⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5867,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3320,(R (R Z6559 u98 98) u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z743 79),(R Z4532 u96 96),(R Z7296 u94 94),(R u79 Z743 79)⟩,⟨Z1504,Z5235,Z1504,Z1504⟩,⟨(R Z2672 u36 36),Z6054,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3577,(R Z6711 u118 118),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z194,Z3810,(R Z6880 u68 68),Z194⟩,⟨Z985,(R Z4800 u87 87),(R Z7631 u116 116),Z985⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5401 u106 106),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R Z3012 u106 106),Z6220,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4064 u87 87),(R Z7031 u116 116),(R u1 Z415 1)⟩,⟨(R u24 Z1186 24),Z4948,(R (R Z7757 u98 98) u118 118),(R u24 Z1186 24)⟩,⟨Z2330,(R Z5659 u96 96),Z2330,Z2330⟩,⟨(R Z3224 u118 118),(R Z6458 u99 99),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z620 15),Z4301,(R Z7160 u116 116),(R u15 Z620 15)⟩,⟨Z1388,Z5125,Z1388,Z1388⟩,⟨(R u49 Z2524 49),(R Z5960 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3415,(R Z6587 u99 99),Z3415,Z3415⟩⟩,⟨⟨(R u15 Z761 15),Z4644,(R Z7374 u116 116),(R u15 Z761 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5262 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u38 Z2767 38),Z6086,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3614,(R Z6742 u68 68),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3680,(R Z6789 u68 68),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4724,(R Z7445 u98 98),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1873 38),(R Z5314 u87 87),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2860,Z6123,Z2860,Z2860⟩⟩,⟨⟨(R u38 Z262 38),Z3864,(R Z6921 u94 94),(R u38 Z262 38)⟩,⟨Z1048,(R Z4853 u96 96),Z7677,Z1048⟩,⟨Z2144,(R (R Z5447 u87 87) u106 106),Z2144,Z2144⟩,⟨Z3082,(R Z6282 u116 116),Z3082,Z3082⟩⟩,⟨⟨(R Z483 u26 26),(R Z4164 u106 106),Z7078,(R Z483 u26 26)⟩,⟨Z1248,(R Z5004 u96 96),(R Z7806 u118 118),Z1248⟩,⟨(R u38 Z2359 38),(R (R Z5736 u96 96) u106 106),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3255 127),(R Z6502 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z688,(R Z4360 u87 87),Z7234,Z688⟩,⟨(R u90 Z1423 90),Z5183,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u49 Z2544 49),(R Z5998 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3489,(R Z6624 u118 118),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3733,(R (R Z6826 u68 68) u116 116),(R u1 Z39 1)⟩,⟨Z934,(R Z4761 u106 106),Z7577,Z934⟩,⟨(R u38 Z1931 38),Z5348,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2943 113),Z6156,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z298 u102 102),Z3922,Z6974,(R Z298 u102 102)⟩,⟨Z1085,Z4902,(R Z7706 u94 94),Z1085⟩,⟨(R u108 Z2218 108),(R (R Z5491 u87 87) u106 106),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3126 63),(R Z6344 u118 118),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4236,Z7114,(R u15 Z531 15)⟩,⟨(R u90 Z1323 90),(R Z5062 u96 96),(R (R Z7852 u116 116) u118 118),(R u90 Z1323 90)⟩,⟨(R (R Z2396 u102 102) u106 106),Z5834,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3272 63),(R (R Z6536 u98 98) u99 99),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z718 u94 94),Z4484,Z7266,(R Z718 u94 94)⟩,⟨Z1471,Z5205,Z1471,Z1471⟩,⟨(R u49 Z2610 49),(R Z6028 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3540,(R Z6694 u118 118),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3765,(R (R Z6850 u68 68) u99 99),(R u65 Z126 65)⟩,⟨Z973,(R Z4784 u87 87),(R Z7604 u99 99),Z973⟩,⟨(R u104 Z2013 104),(R Z5369 u96 96),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R Z2987 u26 26),(R Z6194 u98 98),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z353,(R Z4024 u106 106),(R (R Z6999 u98 98) u118 118),Z353⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),Z4933,(R (R Z7735 u98 98) u99 99),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨Z2313,(R (R Z5601 u96 96) u106 106),Z2313,Z2313⟩,⟨Z3188,Z6435,Z3188,Z3188⟩⟩,⟨⟨(R Z588 u44 44),(R Z4271 u96 96),(R (R Z7135 u98 98) u118 118),(R Z588 u44 44)⟩,⟨Z1356,Z5086,Z1356,Z1356⟩,⟨(R Z2477 u44 44),Z5879,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3351,(R (R Z6563 u98 98) u118 118),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z747 79),(R Z4540 u96 96),Z7335,(R u79 Z747 79)⟩,⟨Z1514,Z5243,Z1514,Z1514⟩,⟨(R u49 Z2706 49),(R Z6061 u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3585,(R Z6719 u68 68),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3820,Z6888,(R u1 Z207 1)⟩,⟨(R u24 Z989 24),(R (R Z4806 u87 87) u106 106),(R Z7639 u94 94),(R u24 Z989 24)⟩,⟨Z2099,Z5407,Z2099,Z2099⟩,⟨(R u63 Z3024 63),(R Z6227 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4092,(R Z7036 u118 118),(R u65 Z440 65)⟩,⟨(R u24 Z1190 24),(R Z4954 u87 87),(R Z7765 u98 98),(R u24 Z1190 24)⟩,⟨Z2342,Z5683,Z2342,Z2342⟩,⟨(R (R Z3228 u94 94) u118 118),Z6470,(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z632 15),Z4306,(R Z7168 u118 118),(R u15 Z632 15)⟩,⟨Z1393,Z5134,Z1393,Z1393⟩,⟨(R u113 Z2528 113),(R Z5966 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3432,(R (R Z6594 u99 99) u118 118),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z765 15),(R Z4660 u106 106),(R Z7397 u118 118),(R u15 Z765 15)⟩,⟨Z1659,(R Z5266 u96 96),Z1659,Z1659⟩,⟨Z2775,(R Z6091 u116 116),Z2775,Z2775⟩,⟨Z3619,(R Z6748 u68 68),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3637,(R Z6760 u68 68),(R u1 Z4 1)⟩,⟨(R u79 Z786 79),Z4680,(R Z7423 u94 94),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5296 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2815 63),Z6098,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3842,Z6895,(R u65 Z221 65)⟩,⟨(R (R (R Z1019 u68 68) u88 88) u116 116),(R Z4811 u87 87),(R Z7646 u98 98),(R (R (R Z1019 u68 68) u88 88) u116 116)⟩,⟨Z2109,Z5414,Z2109,Z2109⟩,⟨(R u127 Z3050 127),Z6234,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4123,Z7047,(R u65 Z450 65)⟩,⟨(R u24 Z1195 24),(R Z4964 u87 87),(R (R Z7773 u99 99) u116 116),(R u24 Z1195 24)⟩,⟨Z2348,(R Z5692 u106 106),Z2348,Z2348⟩,⟨(R u63 Z3239 63),(R Z6482 u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4320 u87 87),Z7176,(R u79 Z647 79)⟩,⟨Z1402,(R (R Z5141 u96 96) u106 106),Z1402,Z1402⟩,⟨(R u113 Z2533 113),(R Z5983 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3452,(R Z6600 u99 99),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3699,(R Z6810 u68 68),(R u65 Z26 65)⟩,⟨Z887,Z4735,(R Z7452 u98 98),Z887⟩,⟨Z1887,(R Z5321 u87 87),Z1887,Z1887⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R Z6132 u98 98),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩⟩,⟨⟨Z275,Z3875,(R Z6936 u98 98),Z275⟩,⟨(R Z1072 u87 87),(R Z4858 u96 96),(R Z7686 u116 116),(R Z1072 u87 87)⟩,⟨Z2155,(R (R Z5456 u87 87) u96 96),Z2155,Z2155⟩,⟨(R Z3095 u44 44),Z6302,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u90 Z491 90),Z4188,Z7099,(R u90 Z491 90)⟩,⟨(R u90 Z1264 90),(R Z5011 u96 96),(R (R Z7815 u116 116) u118 118),(R u90 Z1264 90)⟩,⟨Z2364,(R Z5746 u96 96),Z2364,Z2364⟩,⟨(R u127 Z3260 127),(R Z6519 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z694,Z4424,(R Z7244 u94 94),Z694⟩,⟨(R u90 Z1435 90),Z5189,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u49 Z2549 49),(R Z6014 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3498,Z6660,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3741,(R (R Z6831 u68 68) u94 94),(R u1 Z44 1)⟩,⟨Z952,Z4771,(R (R Z7586 u94 94) u118 118),Z952⟩,⟨(R u38 Z1942 38),Z5355,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2955 113),(R Z6164 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3981,(R Z6984 u94 94),(R u15 Z314 15)⟩,⟨(R u24 Z1090 24),(R Z4910 u96 96),(R Z7719 u94 94),(R u24 Z1090 24)⟩,⟨(R u108 Z2274 108),(R Z5499 u87 87),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3152 127),(R Z6408 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4252,(R (R Z7119 u94 94) u99 99),(R u79 Z550 79)⟩,⟨(R u90 Z1334 90),Z5071,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5849 u106 106),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3293 127),(R Z6547 u98 98),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4504,Z7282,(R u15 Z726 15)⟩,⟨(R Z1494 u94 94),(R (R Z5211 u87 87) u96 96),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2654,Z6036,Z2654,Z2654⟩,⟨Z3555,Z6700,Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z158,Z3774,(R (R Z6861 u68 68) u118 118),Z158⟩,⟨Z978,(R Z4792 u106 106),(R Z7620 u116 116),Z978⟩,⟨(R u104 Z2064 104),Z5393,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2992,Z6202,Z2992,Z2992⟩⟩,⟨⟨(R u104 Z383 104),Z4040,Z7012,(R u104 Z383 104)⟩,⟨Z1141,Z4939,(R Z7742 u98 98),Z1141⟩,⟨Z2318,(R Z5636 u106 106),Z2318,Z2318⟩,⟨Z3197,(R Z6444 u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u108 Z601 108),Z4292,(R (R Z7143 u99 99) u118 118),(R u108 Z601 108)⟩,⟨Z1369,(R Z5098 u87 87),Z1369,Z1369⟩,⟨(R u108 (R u104 Z2497 104) 108),(R Z5918 u99 99),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3359,(R Z6570 u99 99),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z752 79),(R Z4550 u96 96),(R Z7345 u94 94),(R u79 Z752 79)⟩,⟨(R Z1522 u26 26),(R Z5251 u106 106),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u113 Z2743 113),(R Z6067 u99 99),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3596,(R (R Z6729 u68 68) u118 118),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3644,(R (R Z6768 u68 68) u94 94),(R u1 Z10 1)⟩,⟨(R Z810 u96 96),Z4696,(R Z7432 u118 118),(R Z810 u96 96)⟩,⟨(R Z1736 u36 36),Z5304,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u127 Z2834 127),Z6104,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3849,Z6900,(R u65 Z232 65)⟩,⟨Z1023,Z4835,(R Z7651 u98 98),Z1023⟩,⟨(R Z2131 u106 106),(R (R Z5432 u87 87) u96 96),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3061 127),(R Z6254 u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z460,(R Z4132 u87 87),(R Z7066 u118 118),Z460⟩,⟨(R u24 Z1199 24),Z4988,(R Z7786 u99 99),(R u24 Z1199 24)⟩,⟨Z2352,Z5706,Z2352,Z2352⟩,⟨(R u127 Z3248 127),(R Z6488 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4328 u87 87) u96 96),(R Z7191 u94 94),(R u79 Z658 79)⟩,⟨Z1412,(R Z5147 u96 96),Z1412,Z1412⟩,⟨(R u113 Z2537 113),(R (R Z5988 u68 68) u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3460,Z6616,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3710,(R (R Z6816 u68 68) u118 118),(R u65 Z30 65)⟩,⟨(R u90 Z904 90),Z4748,Z7467,(R u90 Z904 90)⟩,⟨(R Z1918 u102 102),(R Z5325 u87 87),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2920 49),Z6138,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z285,Z3880,(R Z6961 u98 98),Z285⟩,⟨(R u24 Z1077 24),(R Z4888 u106 106),(R (R Z7693 u94 94) u98 98),(R u24 Z1077 24)⟩,⟨(R Z2159 u44 44),(R (R Z5460 u87 87) u96 96),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u108 Z3107 108),(R Z6314 u99 99),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u90 Z502 90),Z4204,(R Z7105 u118 118),(R u90 Z502 90)⟩,⟨Z1273,Z5051,(R Z7838 u118 118),Z1273⟩,⟨(R u38 Z2368 38),(R Z5750 u96 96),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3265 63),(R (R Z6526 u94 94) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z702,Z4448,(R Z7249 u98 98),Z702⟩,⟨Z1452,(R Z5193 u87 87),Z1452,Z1452⟩,⟨(R (R (R Z2593 u98 98) u116 116) u118 118),(R (R Z6019 u68 68) u116 116),(R (R (R Z2593 u98 98) u116 116) u118 118),(R (R (R Z2593 u98 98) u116 116) u118 118)⟩,⟨Z3517,(R Z6667 u118 118),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3758,(R (R Z6838 u68 68) u94 94),(R u65 Z69 65)⟩,⟨(R Z965 u87 87),(R Z4777 u106 106),(R Z7591 u98 98),(R Z965 u87 87)⟩,⟨(R (R u38 Z1948 38) u40 40),Z5360,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨Z2965,Z6174,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z320 15),(R Z3990 u87 87),(R (R Z6990 u94 94) u118 118),(R u15 Z320 15)⟩,⟨Z1094,Z4921,(R (R Z7727 u94 94) u116 116),Z1094⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z5505 u87 87),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u127 Z3163 127),(R Z6414 u99 99),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4262,(R (R Z7126 u94 94) u118 118),(R u79 Z557 79)⟩,⟨(R u90 Z1338 90),Z5076,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5859,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3317,(R Z6556 u98 98),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z732 15),(R Z4524 u96 96),(R (R Z7290 u116 116) u118 118),(R u15 Z732 15)⟩,⟨Z1499,(R Z5219 u87 87),Z1499,Z1499⟩,⟨Z2669,Z6050,Z2669,Z2669⟩,⟨Z3561,(R Z6706 u116 116),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3797,(R Z6873 u68 68),(R Z165 u36 36)⟩,⟨(R u24 Z982 24),Z4796,(R Z7628 u118 118),(R u24 Z982 24)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z5398 u106 106),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u90 Z3004 90),Z6212,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u1 Z408 1),Z4056,Z7023,(R u1 Z408 1)⟩,⟨(R u24 Z1183 24),(R Z4945 u106 106),(R Z7747 u98 98),(R u24 Z1183 24)⟩,⟨Z2327,Z5651,Z2327,Z2327⟩,⟨Z3203,(R Z6454 u98 98),Z3203,Z3203⟩⟩,⟨⟨(R Z612 u68 68),Z4298,(R Z7150 u118 118),(R Z612 u68 68)⟩,⟨Z1381,(R Z5116 u96 96),Z1381,Z1381⟩,⟨(R u49 Z2514 49),(R Z5956 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3378,(R Z6579 u99 99),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z757 79),Z4632,(R (R Z7359 u98 98) u116 116),(R u79 Z757 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5257,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u38 Z2756 38),Z6078,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3603,(R (R Z6737 u68 68) u94 94),Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3661,(R (R Z6777 u68 68) u118 118),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4712,(R (R Z7442 u94 94) u118 118),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1789 u36 36),Z5310,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2849 127),Z6118,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3860,(R Z6914 u116 116),(R u65 Z239 65)⟩,⟨Z1044,Z4848,(R Z7664 u116 116),Z1044⟩,⟨Z2141,(R Z5441 u87 87),Z2141,Z2141⟩,⟨Z3071,Z6262,Z3071,Z3071⟩⟩,⟨⟨(R Z480 u26 26),(R Z4146 u96 96),(R Z7073 u99 99),(R Z480 u26 26)⟩,⟨(R u24 Z1205 24),(R Z4995 u106 106),(R (R Z7796 u99 99) u118 118),(R u24 Z1205 24)⟩,⟨(R u38 Z2356 38),(R Z5730 u96 96),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3252 127),(R (R Z6495 u94 94) u98 98),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z671,(R Z4352 u87 87),(R Z7228 u98 98),Z671⟩,⟨(R Z1416 u26 26),(R Z5174 u106 106),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2541,(R (R Z5994 u68 68) u99 99),Z2541,Z2541⟩,⟨Z3465,(R Z6620 u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3721,(R Z6821 u68 68),(R u1 Z36 1)⟩,⟨Z913,(R Z4753 u87 87),(R (R Z7486 u116 116) u118 118),Z913⟩,⟨Z1923,Z5344,Z1923,Z1923⟩,⟨(R u49 Z2930 49),Z6147,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3884,Z6970,(R Z295 u102 102)⟩,⟨Z1081,Z4898,(R (R Z7697 u94 94) u99 99),Z1081⟩,⟨Z2204,(R Z5484 u87 87),Z2204,Z2204⟩,⟨(R Z3119 u116 116),Z6336,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u15 Z517 15),Z4224,(R Z7109 u99 99),(R u15 Z517 15)⟩,⟨(R u90 Z1317 90),(R Z5058 u87 87),(R (R Z7849 u116 116) u118 118),(R u90 Z1317 90)⟩,⟨Z2384,(R Z5821 u106 106),Z2384,Z2384⟩,⟨(R u63 Z3269 63),(R Z6532 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z710,Z4468,(R (R Z7255 u98 98) u118 118),Z710⟩,⟨Z1466,(R Z5201 u106 106),Z1466,Z1466⟩,⟨(R u49 Z2597 49),(R Z6025 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3524,Z6672,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3762,(R (R (R Z6845 u68 68) u98 98) u116 116),(R u1 Z91 1)⟩,⟨Z970,Z4781,(R Z7596 u98 98),Z970⟩,⟨(R Z2002 u40 40),(R (R Z5366 u96 96) u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2976,Z6188,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z341 79),(R Z4006 u96 96),(R Z6995 u98 98),(R u79 Z341 79)⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),(R Z4926 u96 96),(R (R Z7731 u94 94) u116 116),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨Z2295,(R Z5587 u96 96),Z2295,Z2295⟩,⟨Z3177,Z6426,Z3177,Z3177⟩⟩,⟨⟨Z576,Z4268,(R Z7131 u98 98),Z576⟩,⟨Z1343,Z5082,Z1343,Z1343⟩,⟨Z2454,Z5869,Z2454,Z2454⟩,⟨Z3324,(R (R Z6560 u98 98) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z744 79),(R Z4534 u96 96),(R Z7305 u118 118),(R u79 Z744 79)⟩,⟨Z1508,(R Z5236 u96 96),Z1508,Z1508⟩,⟨(R Z2673 u36 36),Z6056,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3578,(R Z6712 u118 118),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3811,(R (R (R Z6881 u68 68) u116 116) u118 118),(R u1 Z200 1)⟩,⟨Z986,(R Z4801 u87 87),(R Z7632 u118 118),Z986⟩,⟨Z2083,(R Z5402 u106 106),Z2083,Z2083⟩,⟨Z3018,(R Z6222 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z426 1),Z4072,(R Z7032 u118 118),(R u1 Z426 1)⟩,⟨(R u24 Z1187 24),Z4949,(R Z7758 u98 98),(R u24 Z1187 24)⟩,⟨Z2331,(R Z5660 u96 96),Z2331,Z2331⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z6460 u99 99),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z621 15),Z4302,(R Z7161 u118 118),(R u15 Z621 15)⟩,⟨Z1389,(R Z5127 u96 96),Z1389,Z1389⟩,⟨(R u113 Z2525 113),(R Z5962 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3417,(R Z6588 u99 99),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z762 15),Z4648,(R Z7392 u116 116),(R u15 Z762 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5263 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2768,Z6087,Z2768,Z2768⟩,⟨Z3615,(R Z6744 u68 68),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3682,(R (R Z6791 u68 68) u118 118),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4728,(R Z7447 u98 98),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1874 38),(R Z5315 u87 87),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u24 Z2863 24),Z6124,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u38 Z263 38),Z3866,(R Z6922 u98 98),(R u38 Z263 38)⟩,⟨Z1057,(R Z4854 u96 96),(R Z7682 u116 116),Z1057⟩,⟨Z2145,(R Z5450 u87 87),Z2145,Z2145⟩,⟨Z3086,(R Z6286 u118 118),Z3086,Z3086⟩⟩,⟨⟨(R Z484 u26 26),Z4168,(R Z7080 u118 118),(R Z484 u26 26)⟩,⟨(R Z1256 u26 26),(R (R Z5005 u96 96) u106 106),Z7807,(R Z1256 u26 26)⟩,⟨Z2360,(R (R Z5737 u96 96) u106 106),Z2360,Z2360⟩,⟨(R u127 Z3256 127),(R Z6503 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z690,(R Z4362 u87 87),(R Z7235 u116 116),Z690⟩,⟨(R u90 Z1424 90),Z5184,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u49 Z2545 49),(R Z5999 u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3491,Z6626,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,(R (R Z6827 u68 68) u118 118),(R u1 Z40 1)⟩,⟨Z935,Z4765,(R (R Z7578 u94 94) u98 98),Z935⟩,⟨(R u38 Z1932 38),Z5349,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2946 113),(R Z6158 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z299 u102 102),(R Z3946 u106 106),Z6978,(R Z299 u102 102)⟩,⟨Z1086,Z4903,(R Z7708 u94 94),Z1086⟩,⟨(R u108 Z2219 108),(R (R Z5492 u87 87) u106 106),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3127 63),Z6346,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4240,(R Z7115 u116 116),(R u79 Z539 79)⟩,⟨(R u90 Z1324 90),(R Z5066 u106 106),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2398 u102 102),Z5835,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3273 63),(R Z6538 u98 98),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4488 u106 106),Z7268,(R Z720 u94 94)⟩,⟨Z1490,Z5206,Z1490,Z1490⟩,⟨(R u113 Z2633 113),Z6030,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3542,(R Z6695 u118 118),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3767,(R (R Z6852 u68 68) u99 99),(R u65 Z128 65)⟩,⟨Z974,Z4786,Z7608,Z974⟩,⟨(R Z2029 u99 99),(R Z5370 u96 96),(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R Z2988 u26 26),(R Z6195 u98 98),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u24 Z359 24),Z4028,(R Z7000 u98 98),(R u24 Z359 24)⟩,⟨(R u24 Z1130 24),Z4934,(R (R Z7737 u98 98) u99 99),(R u24 Z1130 24)⟩,⟨Z2314,(R Z5604 u96 96),Z2314,Z2314⟩,⟨Z3190,Z6436,Z3190,Z3190⟩⟩,⟨⟨(R Z589 u44 44),(R Z4272 u96 96),(R Z7136 u98 98),(R Z589 u44 44)⟩,⟨Z1362,Z5087,Z1362,Z1362⟩,⟨(R Z2478 u40 40),Z5886,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3352,(R (R Z6564 u98 98) u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z748 79),(R Z4542 u96 96),Z7339,(R u79 Z748 79)⟩,⟨Z1515,Z5244,Z1515,Z1515⟩,⟨(R u49 Z2707 49),(R Z6062 u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3589,(R (R Z6720 u68 68) u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3823,Z6889,(R u1 Z211 1)⟩,⟨Z990,(R Z4807 u87 87),(R (R Z7640 u94 94) u116 116),Z990⟩,⟨Z2104,Z5408,Z2104,Z2104⟩,⟨(R u63 Z3025 63),(R Z6228 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4096 u106 106),Z7041,(R u65 Z441 65)⟩,⟨(R u24 Z1191 24),(R (R Z4955 u87 87) u96 96),(R (R (R Z7766 u98 98) u116 116) u118 118),(R u24 Z1191 24)⟩,⟨Z2343,(R Z5688 u106 106),Z2343,Z2343⟩,⟨(R (R Z3229 u94 94) u118 118),Z6472,(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z634 15),Z4308,Z7169,(R u15 Z634 15)⟩,⟨Z1394,Z5135,Z1394,Z1394⟩,⟨(R u113 Z2529 113),(R Z5970 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3434,(R (R Z6595 u99 99) u118 118),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z766 15),(R Z4664 u106 106),(R Z7412 u94 94),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5267 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2806,(R Z6092 u116 116),Z2806,Z2806⟩,⟨Z3620,(R Z6752 u68 68),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3639,(R (R Z6761 u68 68) u116 116),(R u1 Z5 1)⟩,⟨(R u79 Z788 79),Z4684,(R Z7424 u98 98),(R u79 Z788 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5297 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2821 63),Z6099,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3845,Z6897,(R u65 Z225 65)⟩,⟨(R (R Z1020 u68 68) u116 116),(R Z4812 u87 87),(R Z7648 u98 98),(R (R Z1020 u68 68) u116 116)⟩,⟨Z2121,Z5415,Z2121,Z2121⟩,⟨(R u127 Z3051 127),Z6242,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4124,Z7049,(R u65 Z452 65)⟩,⟨(R u24 Z1196 24),Z4979,(R Z7775 u99 99),(R u24 Z1196 24)⟩,⟨Z2349,Z5698,Z2349,Z2349⟩,⟨(R u63 Z3241 63),(R Z6483 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4322 u87 87),(R Z7177 u94 94),(R u79 Z648 79)⟩,⟨Z1403,(R Z5144 u96 96),Z1403,Z1403⟩,⟨(R u113 Z2534 113),(R Z5984 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3454,Z6606,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3703,(R Z6812 u68 68),(R u65 Z27 65)⟩,⟨(R Z888 u26 26),(R Z4736 u87 87),Z7462,(R Z888 u26 26)⟩,⟨Z1897,(R Z5322 u87 87),Z1897,Z1897⟩,⟨Z2912,(R Z6134 u99 99),Z2912,Z2912⟩⟩,⟨⟨Z276,Z3876,(R Z6943 u116 116),Z276⟩,⟨Z1074,Z4879,(R (R (R Z7688 u94 94) u98 98) u99 99),Z1074⟩,⟨Z2156,(R (R (R Z5457 u87 87) u96 96) u106 106),Z2156,Z2156⟩,⟨(R Z3096 u44 44),(R Z6306 u94 94),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z496,Z4190,Z7101,Z496⟩,⟨(R u90 Z1265 90),Z5034,(R Z7816 u116 116),(R u90 Z1265 90)⟩,⟨(R u38 Z2365 38),(R Z5747 u96 96),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3261 127),(R Z6520 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z695,(R Z4428 u96 96),(R (R Z7245 u94 94) u116 116),Z695⟩,⟨(R u90 Z1436 90),Z5190,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u49 Z2550 49),(R Z6015 u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3500,(R Z6662 u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3742,(R (R Z6835 u68 68) u94 94),(R u1 Z45 1)⟩,⟨Z953,Z4772,(R Z7587 u94 94),Z953⟩,⟨(R u38 Z1943 38),(R Z5356 u106 106),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2956 113),Z6166,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3984,(R Z6986 u94 94),(R u15 Z315 15)⟩,⟨(R u24 Z1091 24),Z4917,(R (R Z7720 u94 94) u116 116),(R u24 Z1091 24)⟩,⟨(R u108 Z2275 108),(R Z5502 u87 87),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3153 127),(R Z6410 u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4254 u87 87),(R Z7120 u94 94),(R u79 Z551 79)⟩,⟨(R (R u90 Z1335 90) u94 94),Z5072,(R (R u90 Z1335 90) u94 94),(R (R u90 Z1335 90) u94 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5851 u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3295 127),(R Z6548 u98 98),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4508,(R Z7287 u116 116),(R u15 Z727 15)⟩,⟨(R Z1495 u94 94),(R (R Z5215 u87 87) u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2656,Z6038,Z2656,Z2656⟩,⟨Z3557,(R (R Z6702 u116 116) u118 118),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z162,Z3793,(R Z6862 u68 68),Z162⟩,⟨Z979,Z4793,(R Z7621 u118 118),Z979⟩,⟨(R u104 Z2065 104),Z5394,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u90 Z2995 90),Z6203,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u104 Z394 104),Z4042,(R Z7013 u116 116),(R u104 Z394 104)⟩,⟨Z1142,Z4940,(R Z7744 u98 98),Z1142⟩,⟨Z2319,Z5640,Z2319,Z2319⟩,⟨Z3198,Z6446,Z3198,Z3198⟩⟩,⟨⟨(R u108 Z604 108),Z4294,(R Z7144 u99 99),(R u108 Z604 108)⟩,⟨Z1370,(R Z5099 u87 87),Z1370,Z1370⟩,⟨(R u108 (R u104 Z2498 104) 108),Z5939,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3366,(R Z6571 u99 99),Z3366,Z3366⟩⟩,⟨⟨(R u79 Z753 79),(R Z4552 u96 96),(R (R Z7351 u94 94) u118 118),(R u79 Z753 79)⟩,⟨(R Z1525 u26 26),Z5254,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2744 113),(R Z6068 u99 99),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3598,(R Z6730 u68 68),Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3647,(R (R Z6769 u68 68) u98 98),(R u1 Z11 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4700,(R (R Z7434 u94 94) u98 98),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1786 u36 36),Z5307,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z2837 127),Z6106,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3854,(R Z6906 u94 94),(R u65 Z233 65)⟩,⟨Z1025,Z4836,(R Z7652 u99 99),Z1025⟩,⟨(R Z2133 u106 106),(R (R Z5436 u87 87) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3062 127),(R Z6255 u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z463,Z4140,Z7069,Z463⟩,⟨(R u24 Z1200 24),Z4989,(R (R Z7792 u99 99) u118 118),(R u24 Z1200 24)⟩,⟨(R u38 Z2353 38),Z5707,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3249 127),Z6490,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4340 u87 87),(R Z7200 u118 118),(R u79 Z659 79)⟩,⟨Z1413,Z5168,Z1413,Z1413⟩,⟨(R u113 Z2538 113),(R (R Z5990 u68 68) u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3462,(R Z6617 u116 116),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3716,(R Z6817 u68 68),(R u65 Z32 65)⟩,⟨(R u90 Z905 90),Z4749,(R Z7477 u118 118),(R u90 Z905 90)⟩,⟨(R Z1919 u102 102),(R Z5326 u87 87),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2921 49),Z6139,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z287,Z3881,Z6963,Z287⟩,⟨(R u24 Z1078 24),Z4891,(R (R (R Z7694 u94 94) u98 98) u116 116),(R u24 Z1078 24)⟩,⟨(R Z2162 u44 44),(R (R Z5461 u87 87) u96 96),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u108 Z3109 108),Z6318,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z507 u106 106),Z4208,Z7106,(R Z507 u106 106)⟩,⟨Z1274,Z5052,Z7839,Z1274⟩,⟨Z2371,(R Z5751 u96 96),Z2371,Z2371⟩,⟨(R u63 Z3266 63),(R (R Z6527 u94 94) u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z704,Z4452,(R Z7251 u98 98),Z704⟩,⟨Z1453,Z5195,Z1453,Z1453⟩,⟨Z2594,(R (R Z6022 u68 68) u118 118),Z2594,Z2594⟩,⟨Z3519,(R Z6668 u118 118),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3759,(R (R Z6840 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨(R Z966 u87 87),Z4778,(R Z7593 u98 98),(R Z966 u87 87)⟩,⟨(R (R u38 Z1950 38) u40 40),Z5361,(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨Z2966,Z6182,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z328 79),(R Z3992 u87 87),(R Z6991 u94 94),(R u79 Z328 79)⟩,⟨Z1095,(R Z4922 u87 87),(R (R Z7728 u94 94) u118 118),Z1095⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z5506 u87 87),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u127 Z3164 127),(R Z6416 u99 99),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z562,Z4263,(R Z7127 u94 94),Z562⟩,⟨(R (R u90 Z1339 90) u94 94),(R Z5077 u96 96),(R (R u90 Z1339 90) u94 94),(R (R u90 Z1339 90) u94 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5863,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3318,(R (R Z6557 u98 98) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4527 u96 96) u106 106),(R Z7291 u116 116),(R u15 Z741 15)⟩,⟨Z1502,(R Z5220 u87 87),Z1502,Z1502⟩,⟨(R Z2670 u36 36),Z6051,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3572,(R Z6707 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3799,(R (R Z6878 u68 68) u116 116),(R Z166 u36 36)⟩,⟨(R u24 Z983 24),Z4797,Z7629,(R u24 Z983 24)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z5399 u106 106),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u90 Z3006 90),Z6218,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u1 Z411 1),Z4058,(R Z7024 u116 116),(R u1 Z411 1)⟩,⟨(R u24 Z1184 24),Z4946,(R Z7755 u98 98),(R u24 Z1184 24)⟩,⟨Z2328,(R Z5655 u96 96),Z2328,Z2328⟩,⟨Z3209,(R Z6455 u98 98),Z3209,Z3209⟩⟩,⟨⟨Z618,Z4299,Z7151,Z618⟩,⟨Z1382,(R Z5120 u106 106),Z1382,Z1382⟩,⟨(R u49 Z2515 49),(R Z5958 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3395,(R Z6580 u99 99),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z759 15),Z4636,(R (R Z7360 u98 98) u118 118),(R u15 Z759 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5260 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u38 Z2761 38),Z6079,(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3604,(R (R Z6738 u68 68) u98 98),Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3672,(R (R Z6782 u68 68) u94 94),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4716,(R Z7443 u94 94),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1791,Z5311,Z1791,Z1791⟩,⟨(R Z2855 u87 87),Z6119,(R Z2855 u87 87),(R Z2855 u87 87)⟩⟩,⟨⟨Z247,Z3861,(R Z6915 u118 118),Z247⟩,⟨Z1045,(R Z4851 u96 96),(R Z7665 u118 118),Z1045⟩,⟨Z2142,(R Z5442 u87 87),Z2142,Z2142⟩,⟨Z3073,Z6270,Z3073,Z3073⟩⟩,⟨⟨Z481,(R Z4148 u96 96),Z7074,Z481⟩,⟨Z1235,Z5000,Z7804,Z1235⟩,⟨(R u38 Z2357 38),(R (R Z5734 u96 96) u106 106),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3253 127),(R (R Z6498 u94 94) u99 99),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z677,(R Z4356 u87 87),Z7230,Z677⟩,⟨(R Z1420 u26 26),(R Z5176 u106 106),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u49 Z2542 49),(R (R Z5995 u68 68) u99 99),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3467,(R Z6622 u118 118),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3722,(R Z6823 u68 68),(R u1 Z37 1)⟩,⟨Z917,Z4756,(R Z7488 u118 118),Z917⟩,⟨(R u38 Z1929 38),(R Z5345 u106 106),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u49 Z2932 49),Z6154,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z296 u102 102),Z3885,(R Z6971 u94 94),(R Z296 u102 102)⟩,⟨Z1083,Z4899,(R (R Z7701 u94 94) u99 99),Z1083⟩,⟨(R Z2212 u44 44),(R Z5486 u87 87),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3124,(R Z6338 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z518 15),(R Z4228 u106 106),Z7110,(R u15 Z518 15)⟩,⟨(R u90 Z1318 90),Z5060,(R Z7850 u116 116),(R u90 Z1318 90)⟩,⟨Z2390,Z5824,Z2390,Z2390⟩,⟨(R u63 Z3270 63),(R (R Z6534 u98 98) u99 99),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z712,(R Z4470 u96 96),(R Z7256 u98 98),Z712⟩,⟨Z1469,Z5203,Z1469,Z1469⟩,⟨(R u49 Z2598 49),(R Z6026 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3525,(R Z6690 u116 116),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3763,(R (R (R Z6846 u68 68) u98 98) u118 118),(R u1 Z92 1)⟩,⟨(R u24 Z971 24),Z4782,(R Z7597 u99 99),(R u24 Z971 24)⟩,⟨(R u104 Z2006 104),(R Z5367 u96 96),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2977,(R Z6190 u94 94),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z344 79),(R Z4008 u96 96),(R Z6997 u98 98),(R u79 Z344 79)⟩,⟨(R (R Z1125 u88 88) u118 118),Z4929,(R (R Z7732 u94 94) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2300,(R Z5591 u106 106),Z2300,Z2300⟩,⟨Z3182,Z6428,Z3182,Z3182⟩⟩,⟨⟨Z579,(R Z4269 u96 96),(R Z7133 u98 98),Z579⟩,⟨Z1349,Z5084,Z1349,Z1349⟩,⟨(R (R Z2475 u40 40) u44 44),Z5870,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3325,(R (R Z6561 u98 98) u118 118),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z745 79),(R Z4536 u96 96),Z7331,(R u79 Z745 79)⟩,⟨Z1509,Z5239,Z1509,Z1509⟩,⟨Z2700,(R Z6058 u94 94),Z2700,Z2700⟩,⟨Z3579,(R Z6715 u68 68),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3813,(R (R Z6883 u68 68) u118 118),(R u1 Z201 1)⟩,⟨(R u24 Z987 24),(R (R Z4802 u87 87) u96 96),(R (R Z7633 u94 94) u98 98),(R u24 Z987 24)⟩,⟨Z2084,Z5404,Z2084,Z2084⟩,⟨(R u63 Z3019 63),(R Z6223 u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4076,(R (R Z7034 u116 116) u118 118),(R u65 Z434 65)⟩,⟨(R u24 Z1188 24),Z4950,(R (R Z7763 u98 98) u116 116),(R u24 Z1188 24)⟩,⟨Z2338,(R Z5661 u96 96),Z2338,Z2338⟩,⟨(R Z3226 u94 94),Z6462,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z622 15),Z4303,Z7162,(R u15 Z622 15)⟩,⟨Z1390,Z5130,Z1390,Z1390⟩,⟨(R u113 Z2526 113),(R Z5963 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3418,(R (R Z6590 u99 99) u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z763 15),(R Z4652 u106 106),(R Z7393 u118 118),(R u15 Z763 15)⟩,⟨(R u24 Z1617 24),(R Z5264 u96 96),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u38 Z2769 38),Z6088,(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3616,(R (R Z6746 u68 68) u118 118),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3684,(R Z6792 u68 68),(R u65 Z23 65)⟩,⟨Z864,Z4732,(R Z7449 u98 98),Z864⟩,⟨(R u38 Z1875 38),(R (R Z5316 u87 87) u96 96),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨Z2870,(R Z6126 u94 94),Z2870,Z2870⟩⟩,⟨⟨(R u38 Z265 38),Z3868,(R Z6929 u116 116),(R u38 Z265 38)⟩,⟨Z1058,(R Z4855 u96 96),(R Z7683 u118 118),Z1058⟩,⟨Z2146,(R Z5451 u87 87),Z2146,Z2146⟩,⟨Z3089,Z6290,Z3089,Z3089⟩⟩,⟨⟨(R Z485 u26 26),Z4176,Z7081,(R Z485 u26 26)⟩,⟨(R Z1259 u26 26),(R Z5008 u96 96),(R Z7812 u116 116),(R Z1259 u26 26)⟩,⟨Z2361,(R Z5740 u96 96),Z2361,Z2361⟩,⟨(R u127 Z3257 127),(R Z6510 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z691,(R Z4364 u87 87),(R Z7236 u118 118),Z691⟩,⟨Z1428,Z5186,Z1428,Z1428⟩,⟨(R u49 Z2546 49),(R Z6006 u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3493,Z6627,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3737,(R Z6828 u68 68),(R u1 Z41 1)⟩,⟨Z940,Z4767,(R (R Z7579 u94 94) u99 99),Z940⟩,⟨(R u38 Z1933 38),Z5350,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2947 113),(R Z6159 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z300,Z3976,(R Z6979 u116 116),Z300⟩,⟨(R u24 Z1087 24),Z4904,(R (R Z7709 u94 94) u116 116),(R u24 Z1087 24)⟩,⟨(R u108 Z2225 108),(R (R Z5493 u87 87) u106 106),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3128 63),Z6402,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4244,(R Z7116 u118 118),(R u79 Z543 79)⟩,⟨(R u90 Z1328 90),Z5068,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z5843 u106 106),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3274 63),(R Z6539 u98 98),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z721 u94 94),Z4492,(R Z7269 u116 116),(R Z721 u94 94)⟩,⟨Z1491,Z5207,Z1491,Z1491⟩,⟨(R u113 Z2635 113),Z6031,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3546,(R Z6696 u118 118),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),Z3769,(R Z6857 u68 68),(R (R Z139 u68 68) u99 99)⟩,⟨(R u24 Z975 24),Z4787,(R Z7609 u116 116),(R u24 Z975 24)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z5371 u96 96),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R Z2989 u26 26),(R Z6196 u98 98),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u24 Z365 24),Z4032,(R (R Z7007 u99 99) u118 118),(R u24 Z365 24)⟩,⟨(R u24 Z1132 24),Z4935,(R (R (R Z7738 u98 98) u99 99) u116 116),(R u24 Z1132 24)⟩,⟨Z2315,(R Z5605 u96 96),Z2315,Z2315⟩,⟨Z3194,(R Z6438 u116 116),Z3194,Z3194⟩⟩,⟨⟨(R Z590 u44 44),Z4282,(R Z7137 u99 99),(R Z590 u44 44)⟩,⟨Z1363,(R Z5090 u87 87),Z1363,Z1363⟩,⟨(R (R Z2479 u40 40) u44 44),Z5891,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3353,(R Z6566 u98 98),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z749 79),(R Z4544 u96 96),(R Z7340 u116 116),(R u79 Z749 79)⟩,⟨Z1516,Z5245,Z1516,Z1516⟩,⟨(R u49 Z2719 49),(R Z6063 u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3591,(R (R Z6721 u68 68) u98 98),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3827,(R Z6890 u94 94),(R u1 Z212 1)⟩,⟨Z998,(R Z4808 u87 87),(R (R Z7641 u94 94) u118 118),Z998⟩,⟨Z2105,Z5409,Z2105,Z2105⟩,⟨(R u63 Z3030 63),Z6230,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4112,(R Z7042 u94 94),(R u65 Z446 65)⟩,⟨(R u24 Z1192 24),(R (R Z4959 u87 87) u106 106),(R (R Z7767 u98 98) u116 116),(R u24 Z1192 24)⟩,⟨Z2344,(R Z5689 u106 106),Z2344,Z2344⟩,⟨(R u63 Z3233 63),Z6478,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z643,Z4310,(R (R Z7170 u116 116) u118 118),Z643⟩,⟨Z1399,Z5136,Z1399,Z1399⟩,⟨(R u113 Z2530 113),(R Z5978 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3437,(R (R Z6596 u99 99) u118 118),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z767 15),(R Z4668 u106 106),(R Z7413 u98 98),(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5293 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2808 63),(R Z6094 u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3632,(R (R Z6753 u68 68) u94 94),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3641,(R (R Z6762 u68 68) u118 118),(R u1 Z6 1)⟩,⟨(R u79 Z789 79),Z4688,Z7426,(R u79 Z789 79)⟩,⟨(R u38 Z1729 38),Z5300,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u63 Z2826 63),Z6102,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3847,(R Z6898 u116 116),(R u65 Z226 65)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),(R Z4827 u96 96),(R (R Z7649 u98 98) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨Z2122,Z5416,Z2122,Z2122⟩,⟨(R u127 Z3056 127),Z6246,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z455,Z4126,Z7052,Z455⟩,⟨(R u24 Z1197 24),(R Z4980 u96 96),(R Z7783 u99 99),(R u24 Z1197 24)⟩,⟨(R u38 Z2350 38),Z5701,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3244 63),(R Z6486 u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4324 u87 87),Z7184,(R u79 Z656 79)⟩,⟨Z1404,(R Z5145 u96 96),Z1404,Z1404⟩,⟨(R u113 Z2535 113),(R (R Z5986 u68 68) u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3456,Z6608,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3706,(R Z6814 u68 68),(R u65 Z28 65)⟩,⟨(R Z889 u26 26),(R Z4740 u96 96),(R Z7465 u116 116),(R Z889 u26 26)⟩,⟨Z1912,(R Z5323 u87 87),Z1912,Z1912⟩,⟨(R u49 Z2914 49),(R Z6135 u99 99),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z281,Z3878,(R Z6944 u118 118),Z281⟩,⟨(R Z1075 u87 87),Z4881,(R (R Z7689 u94 94) u98 98),(R Z1075 u87 87)⟩,⟨(R Z2157 u44 44),(R (R Z5458 u87 87) u96 96),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z3097 u44 44),(R Z6310 u98 98),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u90 Z497 90),Z4192,Z7103,(R u90 Z497 90)⟩,⟨(R u90 Z1267 90),(R Z5040 u106 106),(R Z7817 u118 118),(R u90 Z1267 90)⟩,⟨(R u38 Z2366 38),(R Z5748 u96 96),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3263 127),(R (R Z6522 u94 94) u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z696,Z4440,(R (R Z7246 u94 94) u118 118),Z696⟩,⟨(R Z1445 u96 96),Z5191,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u49 Z2551 49),(R Z6016 u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3501,(R Z6663 u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3749,(R (R (R Z6836 u68 68) u94 94) u116 116),(R u65 Z66 65)⟩,⟨Z963,(R Z4773 u96 96),(R (R Z7588 u98 98) u99 99),Z963⟩,⟨(R u38 Z1944 38),Z5357,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u113 Z2958 113),Z6168,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3986,(R Z6988 u94 94),(R u15 Z317 15)⟩,⟨(R u24 Z1092 24),Z4918,(R (R Z7721 u94 94) u118 118),(R u24 Z1092 24)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z5503 u87 87),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u127 Z3154 127),(R Z6411 u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4256 u87 87),(R Z7124 u94 94),(R u79 Z555 79)⟩,⟨(R (R u90 Z1336 90) u94 94),(R Z5073 u87 87),(R (R u90 Z1336 90) u94 94),(R (R u90 Z1336 90) u94 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5852 u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3298 127),(R Z6554 u98 98),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4512,(R Z7288 u118 118),(R u15 Z728 15)⟩,⟨(R Z1496 u94 94),(R Z5216 u87 87),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2665,Z6042,Z2665,Z2665⟩,⟨Z3559,(R (R Z6703 u116 116) u118 118),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3794,(R Z6870 u68 68),(R Z163 u36 36)⟩,⟨Z980,Z4794,Z7622,Z980⟩,⟨(R u104 Z2066 104),Z5395,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u90 Z2998 90),Z6204,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z4044,(R Z7014 u118 118),(R (R Z400 u68 68) u88 88)⟩,⟨Z1148,(R Z4941 u96 96),(R (R Z7745 u98 98) u116 116),Z1148⟩,⟨Z2321,Z5647,Z2321,Z2321⟩,⟨Z3200,(R Z6450 u94 94),Z3200,Z3200⟩⟩,⟨⟨(R u108 Z607 108),Z4296,Z7148,(R u108 Z607 108)⟩,⟨Z1375,(R Z5100 u87 87),Z1375,Z1375⟩,⟨(R u49 Z2509 49),Z5951,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3372,(R Z6572 u99 99),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z754 79),(R Z4624 u106 106),(R Z7352 u94 94),(R u79 Z754 79)⟩,⟨Z1553,Z5255,Z1553,Z1553⟩,⟨(R u113 Z2745 113),Z6070,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3601,(R Z6731 u68 68),Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3649,(R Z6775 u68 68),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4704,(R Z7436 u94 94),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1787 u36 36),Z5308,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2840 127),Z6110,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3858,(R Z6907 u98 98),(R u65 Z237 65)⟩,⟨Z1037,(R Z4838 u96 96),(R (R Z7658 u99 99) u118 118),Z1037⟩,⟨(R Z2134 u106 106),(R Z5439 u87 87),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3063 127),(R Z6256 u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z472,Z4142,(R Z7071 u94 94),Z472⟩,⟨(R u24 Z1201 24),Z4990,(R Z7793 u99 99),(R u24 Z1201 24)⟩,⟨Z2354,(R Z5728 u96 96),Z2354,Z2354⟩,⟨(R u127 Z3250 127),Z6492,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4344 u87 87) u106 106),Z7219,(R u79 Z660 79)⟩,⟨Z1414,Z5170,Z1414,Z1414⟩,⟨(R u113 Z2539 113),(R (R Z5991 u68 68) u98 98),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3463,(R Z6618 u116 116),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3718,(R (R Z6818 u68 68) u94 94),(R u65 Z34 65)⟩,⟨(R u90 Z907 90),Z4751,(R Z7484 u118 118),(R u90 Z907 90)⟩,⟨(R Z1920 u102 102),Z5340,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2927 49),Z6140,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z290,Z3882,(R Z6968 u116 116),Z290⟩,⟨(R u24 Z1079 24),Z4894,(R (R (R Z7695 u94 94) u98 98) u118 118),(R u24 Z1079 24)⟩,⟨Z2189,(R (R Z5462 u87 87) u96 96),Z2189,Z2189⟩,⟨(R u108 Z3113 108),Z6326,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z512,(R Z4210 u96 96),(R Z7107 u94 94),Z512⟩,⟨Z1287,Z5054,(R Z7841 u116 116),Z1287⟩,⟨Z2377,(R Z5752 u96 96),Z2377,Z2377⟩,⟨(R u63 Z3267 63),(R (R Z6528 u94 94) u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z706,Z4456,(R Z7253 u98 98),Z706⟩,⟨Z1454,(R Z5197 u96 96),Z1454,Z1454⟩,⟨(R u49 Z2595 49),(R (R Z6023 u68 68) u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3521,Z6670,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z88,Z3760,(R (R Z6842 u68 68) u98 98),Z88⟩,⟨Z967,Z4779,(R (R Z7594 u98 98) u116 116),Z967⟩,⟨Z1977,Z5362,Z1977,Z1977⟩,⟨Z2968,Z6184,Z2968,Z2968⟩⟩,⟨⟨(R u79 Z331 79),Z4000,(R (R Z6992 u98 98) u99 99),(R u79 Z331 79)⟩,⟨Z1096,Z4924,(R Z7729 u94 94),Z1096⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z5507 u87 87),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u127 Z3165 127),Z6418,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z565,Z4264,(R (R Z7128 u98 98) u99 99),Z565⟩,⟨(R (R u90 Z1340 90) u94 94),Z5080,(R (R u90 Z1340 90) u94 94),(R (R u90 Z1340 90) u94 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5865,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3319,(R (R Z6558 u98 98) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4528 u96 96) u106 106),(R Z7292 u118 118),(R u79 Z742 79)⟩,⟨Z1503,(R Z5221 u87 87),Z1503,Z1503⟩,⟨(R Z2671 u36 36),Z6052,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3575,(R Z6710 u118 118),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3800,(R (R Z6879 u68 68) u118 118),(R Z167 u36 36)⟩,⟨Z984,Z4798,(R (R Z7630 u116 116) u118 118),Z984⟩,⟨(R u104 Z2076 104),(R Z5400 u106 106),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u90 Z3009 90),Z6219,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u1 Z414 1),Z4060,Z7026,(R u1 Z414 1)⟩,⟨(R u24 Z1185 24),Z4947,(R (R Z7756 u98 98) u116 116),(R u24 Z1185 24)⟩,⟨Z2329,(R (R Z5656 u96 96) u106 106),Z2329,Z2329⟩,⟨Z3215,(R Z6456 u98 98),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z619 15),Z4300,Z7159,(R u15 Z619 15)⟩,⟨Z1387,Z5124,Z1387,Z1387⟩,⟨(R u49 Z2518 49),(R Z5959 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3412,(R Z6586 u99 99),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z760 15),Z4640,(R Z7369 u99 99),(R u15 Z760 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5261 u96 96) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2764,Z6080,Z2764,Z2764⟩,⟨Z3613,(R Z6740 u68 68),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3675,(R (R Z6783 u68 68) u98 98),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4720,(R (R Z7444 u98 98) u99 99),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1871,Z5312,Z1871,Z1871⟩,⟨Z2859,Z6122,Z2859,Z2859⟩⟩,⟨⟨(R u38 Z256 38),Z3863,Z6920,(R u38 Z256 38)⟩,⟨Z1046,(R (R Z4852 u96 96) u106 106),Z7674,Z1046⟩,⟨Z2143,(R (R Z5443 u87 87) u96 96),Z2143,Z2143⟩,⟨Z3080,Z6278,Z3080,Z3080⟩⟩,⟨⟨(R Z482 u26 26),Z4160,Z7076,(R Z482 u26 26)⟩,⟨Z1247,Z5001,(R Z7805 u116 116),Z1247⟩,⟨Z2358,(R (R Z5735 u96 96) u106 106),Z2358,Z2358⟩,⟨(R u127 Z3254 127),(R (R Z6500 u94 94) u99 99),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z683,(R Z4358 u87 87),Z7232,Z683⟩,⟨(R u90 Z1422 90),(R Z5177 u106 106),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u49 Z2543 49),(R (R Z5996 u68 68) u99 99),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3488,(R Z6623 u118 118),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3724,(R Z6825 u68 68),(R u1 Z38 1)⟩,⟨Z922,(R Z4757 u96 96),(R Z7576 u118 118),Z922⟩,⟨(R u38 Z1930 38),Z5347,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2940 113),Z6155,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z297 u102 102),Z3886,(R Z6972 u98 98),(R Z297 u102 102)⟩,⟨Z1084,Z4901,(R (R (R Z7703 u94 94) u99 99) u118 118),Z1084⟩,⟨(R Z2214 u44 44),(R (R Z5490 u87 87) u106 106),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3125 63),(R Z6342 u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4232,Z7112,(R u15 Z519 15)⟩,⟨(R u90 Z1322 90),Z5061,(R Z7851 u118 118),(R u90 Z1322 90)⟩,⟨(R (R Z2395 u102 102) u106 106),Z5828,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3271 63),(R (R Z6535 u98 98) u99 99),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z715,(R Z4472 u96 96),(R Z7257 u99 99),Z715⟩,⟨Z1470,Z5204,Z1470,Z1470⟩,⟨(R u49 Z2606 49),(R Z6027 u68 68),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3536,(R Z6691 u116 116),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3764,(R (R Z6847 u68 68) u98 98),(R u1 Z104 1)⟩,⟨Z972,Z4783,(R (R Z7603 u99 99) u118 118),Z972⟩,⟨(R u104 Z2007 104),(R Z5368 u96 96),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2982,(R Z6192 u94 94),Z2982,Z2982⟩⟩,⟨⟨(R Z349 u87 87),Z4020,(R (R Z6998 u98 98) u116 116),(R Z349 u87 87)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),(R Z4930 u106 106),(R (R Z7733 u98 98) u99 99),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨Z2312,Z5596,Z2312,Z2312⟩,⟨Z3184,Z6434,Z3184,Z3184⟩⟩,⟨⟨(R Z587 u44 44),(R Z4270 u96 96),(R (R Z7134 u98 98) u116 116),(R Z587 u44 44)⟩,⟨Z1355,Z5085,Z1355,Z1355⟩,⟨(R (R Z2476 u40 40) u44 44),Z5872,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3327,(R (R Z6562 u98 98) u118 118),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z746 79),(R Z4538 u96 96),(R Z7333 u98 98),(R u79 Z746 79)⟩,⟨Z1510,(R Z5240 u106 106),Z1510,Z1510⟩,⟨(R u49 Z2701 49),(R Z6059 u94 94),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3582,(R Z6718 u68 68),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3814,Z6886,(R u1 Z206 1)⟩,⟨(R u24 Z988 24),(R Z4805 u87 87),(R Z7635 u94 94),(R u24 Z988 24)⟩,⟨Z2086,Z5405,Z2086,Z2086⟩,⟨(R u63 Z3023 63),(R Z6226 u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4080 u96 96),(R Z7035 u116 116),(R u65 Z437 65)⟩,⟨(R u24 Z1189 24),Z4951,(R (R Z7764 u98 98) u118 118),(R u24 Z1189 24)⟩,⟨Z2339,(R Z5662 u96 96),Z2339,Z2339⟩,⟨(R (R Z3227 u94 94) u118 118),Z6463,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z630 15),Z4304,(R Z7167 u116 116),(R u15 Z630 15)⟩,⟨Z1392,(R Z5131 u106 106),Z1392,Z1392⟩,⟨(R u113 Z2527 113),(R Z5964 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3420,(R (R Z6591 u99 99) u116 116),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z764 15),(R Z4656 u106 106),(R (R Z7395 u116 116) u118 118),(R u15 Z764 15)⟩,⟨Z1629,(R Z5265 u96 96),Z1629,Z1629⟩,⟨(R u38 Z2773 38),(R Z6090 u116 116),(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3618,(R Z6747 u68 68),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3688,(R (R Z6807 u68 68) u94 94),(R u65 Z24 65)⟩,⟨(R Z885 u26 26),Z4733,(R (R Z7450 u98 98) u116 116),(R Z885 u26 26)⟩,⟨(R u38 Z1879 38),(R Z5319 u87 87),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u24 Z2872 24),(R Z6130 u98 98),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u38 Z267 38),Z3873,(R Z6930 u118 118),(R u38 Z267 38)⟩,⟨(R Z1070 u87 87),(R Z4856 u96 96),Z7684,(R Z1070 u87 87)⟩,⟨Z2153,(R Z5452 u87 87),Z2153,Z2153⟩,⟨(R Z3092 u44 44),Z6292,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z486,Z4180,(R Z7096 u94 94),Z486⟩,⟨(R Z1260 u26 26),(R Z5009 u96 96),(R Z7813 u118 118),(R Z1260 u26 26)⟩,⟨(R u38 Z2362 38),(R Z5743 u96 96),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3258 127),(R Z6512 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z692,(R Z4366 u87 87),(R (R Z7238 u94 94) u98 98),Z692⟩,⟨Z1429,Z5187,Z1429,Z1429⟩,⟨(R u49 Z2547 49),(R Z6007 u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3495,Z6658,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3738,(R (R (R Z6829 u68 68) u94 94) u98 98),(R u1 Z42 1)⟩,⟨Z941,Z4768,(R Z7584 u94 94),Z941⟩,⟨(R u38 Z1934 38),Z5351,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2952 113),(R Z6162 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3978,(R Z6980 u118 118),(R u15 Z308 15)⟩,⟨(R u24 Z1088 24),Z4905,(R (R Z7710 u94 94) u118 118),(R u24 Z1088 24)⟩,⟨(R Z2241 u99 99),(R Z5495 u87 87),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u63 Z3140 63),Z6404,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4248,Z7117,(R u79 Z544 79)⟩,⟨(R u90 Z1329 90),Z5069,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z5846 u106 106),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3291 127),(R Z6540 u98 98),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z722 u94 94),Z4500,(R Z7270 u118 118),(R Z722 u94 94)⟩,⟨Z1492,(R Z5209 u87 87),Z1492,Z1492⟩,⟨(R (R Z2645 u99 99) u116 116),Z6032,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3547,Z6698,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z146,Z3771,(R Z6859 u68 68),Z146⟩,⟨(R u24 Z976 24),(R Z4788 u96 96),(R Z7610 u118 118),(R u24 Z976 24)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z5372 u96 96),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R Z2990 u26 26),(R Z6198 u99 99),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u24 Z370 24),Z4036,(R Z7008 u99 99),(R u24 Z370 24)⟩,⟨(R u24 Z1133 24),Z4936,(R (R (R Z7739 u98 98) u99 99) u118 118),(R u24 Z1133 24)⟩,⟨Z2316,(R Z5606 u96 96),Z2316,Z2316⟩,⟨Z3195,(R Z6442 u118 118),Z3195,Z3195⟩⟩,⟨⟨(R Z591 u44 44),(R Z4286 u106 106),(R Z7139 u99 99),(R Z591 u44 44)⟩,⟨Z1364,(R (R Z5091 u87 87) u96 96),Z1364,Z1364⟩,⟨(R u108 (R u104 Z2491 104) 108),Z5895,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3355,(R Z6567 u98 98),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z750 79),(R Z4546 u96 96),(R Z7341 u118 118),(R u79 Z750 79)⟩,⟨Z1520,Z5246,Z1520,Z1520⟩,⟨(R u113 Z2738 113),(R Z6064 u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3593,(R Z6723 u68 68),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3829,(R Z6891 u98 98),(R u1 Z213 1)⟩,⟨(R (R Z1017 u68 68) u88 88),(R Z4809 u87 87),(R (R Z7643 u98 98) u99 99),(R (R Z1017 u68 68) u88 88)⟩,⟨Z2107,Z5412,Z2107,Z2107⟩,⟨(R u63 Z3035 63),Z6231,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4116,(R Z7043 u98 98),(R u65 Z447 65)⟩,⟨(R u24 Z1193 24),(R Z4962 u87 87),(R (R Z7768 u98 98) u118 118),(R u24 Z1193 24)⟩,⟨Z2345,(R Z5690 u106 106),Z2345,Z2345⟩,⟨(R u63 Z3235 63),Z6479,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4311,(R Z7171 u116 116),(R u79 Z645 79)⟩,⟨Z1400,Z5137,Z1400,Z1400⟩,⟨(R u113 Z2531 113),(R Z5980 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3443,(R Z6598 u99 99),Z3443,Z3443⟩⟩,⟨⟨(R u15 Z768 15),(R Z4672 u106 106),(R Z7421 u118 118),(R u15 Z768 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5294 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2811 63),(R Z6095 u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3633,(R (R Z6754 u68 68) u98 98),Z3633,Z3633⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36588 ok36588)
