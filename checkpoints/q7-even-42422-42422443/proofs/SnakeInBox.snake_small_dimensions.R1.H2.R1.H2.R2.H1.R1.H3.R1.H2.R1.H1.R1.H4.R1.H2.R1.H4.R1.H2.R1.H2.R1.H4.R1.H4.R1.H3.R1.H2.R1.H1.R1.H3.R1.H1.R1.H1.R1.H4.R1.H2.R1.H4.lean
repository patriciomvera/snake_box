import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s20857 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9297978747454954586128) (lf 90117) (lf 90117)) (node (lf 32439284441139) (lf 1135039055815114824) (lf 32439284441139) (lf 32439284441139)) (node (lf 7315726437) (lf 1062963868517138480) (lf 7315726437) (lf 7315726437)) (lf 3293461)) (node (node (lf 11745222795) (lf 1080977167783411736) (lf 11745222795) (lf 11745222795)) (node (lf 12685107357) (lf 1044940126843371540) (lf 12685107357) (lf 12685107357)) (lf 1639371844329750628) (lf 3227987)) (node (node (lf 14698127515) (lf 1008898681950601256) (lf 14698127515) (lf 14698127515)) (node (lf 1712209) (lf 105015978426428) (lf 1712209) (lf 1712209)) (lf 16980549875) (lf 107212852920344)) (node (node (lf 352291) (lf 1135009369000722484) (lf 352291) (lf 352291)) (node (lf 67626206978123) (lf 1099005867393450088) (lf 67626206978123) (lf 67626206978123)) (lf 139104664527069) (lf 138551552344136))) (node (node (node (lf 4764917767) (lf 8043744265628499492880) (lf 4764917767) (lf 4764917767)) (node (lf 1387172460931489842) (lf 138553095848026) (lf 1387172460931489842) (lf 1387172460931489842)) (node (lf 1892455) (lf 1062952878501363772) (lf 1892455) (lf 1892455)) (lf 3211559)) (node (node (lf 1204243) (lf 7600842270470639566876) (lf 1204243) (lf 1204243)) (node (lf 1614019) (lf 1062972118746890278) (lf 1614019) (lf 1614019)) (lf 16040943823) (lf 3490145)) (node (node (lf 85837127663781805736280076) (lf 95662343880750) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 123159329751184) (lf 882810542942093372) (lf 123159329751184) (lf 123159329751184)) (lf 16577880247) (lf 878297595318222876)) (node (node (lf 1035927981531652230) (lf 1080977167783411764) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 68725987057693) (lf 990873288056373268) (lf 68725987057693) (lf 68725987057693)) (lf 974959) (lf 1117012567442522202))) (node (node (node (lf 5033271307) (lf 837765192095219736) (lf 5033271307) (lf 5033271307)) (node (lf 12416630952) (lf 9298276037806919712880) (lf 12416630952) (lf 12416630952)) (node (lf 1908841) (lf 1062977067757174888) (lf 1908841) (lf 1908841)) (lf 3424567)) (node (node (lf 29139004497941) (lf 8043618171436002656284) (lf 29139004497941) (lf 29139004497941)) (node (lf 1035945575865442498) (lf 1062972119015325738) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 132507192107217) (lf 3506545)) (node (node (lf 221199) (lf 9297996778346138517550) (lf 221199) (lf 221199)) (node (lf 1810643) (lf 1004423676336767044) (lf 1810643) (lf 1810643)) (lf 17249018041) (lf 1080971124630487086)) (node (node (lf 11745452171) (lf 138550679928886) (lf 11745452171) (lf 11745452171)) (node (lf 778327) (lf 846777896155971622) (lf 778327) (lf 778327)) (lf 9445859000902036996286) (lf 1080943082922508304))) (node (node (node (lf 1206980094371930116) (lf 12482723864) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 7010609527555859234970) (lf 1099000914021089292) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1117024664621449384) (lf 3227973)) (node (node (lf 12282159239) (lf 136349911810076) (lf 12282159239) (lf 12282159239)) (node (lf 1053955576127045770) (lf 127556167467056) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16846332147) (lf 3539325)) (node (node (lf 1826959) (lf 8265123225404600696878) (lf 1826959) (lf 1826959)) (node (lf 12618104422856248672326) (lf 1044946177043005514) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 9298289549712696230074) (lf 13087719478)) (node (node (lf 61026184060967) (lf 9298239979323086733370) (lf 61026184060967) (lf 61026184060967)) (node (lf 9445746397716005126304) (lf 127555697705008) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 17248952545) (lf 783705504831881232)))) (node (node (node (node (lf 1138823) (lf 1080943082922901520) (lf 1138823) (lf 1138823)) (node (lf 133602945163411) (lf 123159127523406) (lf 133602945163411) (lf 133602945163411)) (node (lf 7315693637) (lf 1062970465587003440) (lf 7315693637) (lf 7315693637)) (lf 3424537)) (node (node (lf 26939175854093) (lf 1117015860944044056) (lf 26939175854093) (lf 26939175854093)) (node (lf 138551150198940) (lf 1004396186532397094) (lf 138551150198940) (lf 138551150198940)) (lf 16175177957) (lf 3424599)) (node (node (lf 14698111115) (lf 11274879016) (lf 14698111115) (lf 14698111115)) (node (lf 62128917192783) (lf 122608701341764) (lf 62128917192783) (lf 62128917192783)) (lf 16980549861) (lf 107214866432024)) (node (node (lf 1368103) (lf 123151745351732) (lf 1368103) (lf 1368103)) (node (lf 138003542139083) (lf 101164465389580) (lf 138003542139083) (lf 138003542139083)) (lf 9445872513900345131228) (lf 16107724912))) (node (node (node (lf 1368199) (lf 9150593946049359642640) (lf 1368199) (lf 1368199)) (node (lf 1396146124410372118) (lf 136355548954736) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 7047274535) (lf 990899682509815876) (lf 7047274535) (lf 7047274535)) (lf 3162411)) (node (node (lf 5570256915) (lf 9297942725255005323292) (lf 5570256915) (lf 5570256915)) (node (lf 1613893) (lf 105015709876266) (lf 1613893) (lf 1613893)) (lf 16040714415) (lf 3228003)) (node (node (lf 121506840682637) (lf 1008901980485484590) (lf 121506840682637) (lf 121506840682637)) (node (lf 131956429430928) (lf 1004417078730031164) (lf 131956429430928) (lf 131956429430928)) (lf 2039929) (lf 927848736091652124)) (node (node (lf 12416524455) (lf 1135039055815114804) (lf 12416524455) (lf 12416524455)) (node (lf 139103322218715) (lf 882806691967041556) (lf 139103322218715) (lf 139103322218715)) (lf 2105583) (lf 1117024662070427760))) (node (node (node (lf 13624254603) (lf 1008901980485435416) (lf 13624254603) (lf 13624254603)) (node (lf 136351858475176) (lf 1004396184787566604) (lf 136351858475176) (lf 136351858475176)) (node (lf 62129453998121) (lf 9002947964452679057476) (lf 62129453998121) (lf 62129453998121)) (lf 3440955)) (node (node (lf 10182836931262867980292) (lf 10469572636) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8486466157489704943750) (lf 122607492284464) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 9445818464107210014928) (lf 3277173)) (node (node (lf 1319063) (lf 1080959575597318190) (lf 1319063) (lf 1319063)) (node (lf 14832787605) (lf 1098986074036666436) (lf 14832787605) (lf 14832787605)) (lf 8389615707) (lf 107214866432052)) (node (node (lf 1053944579064422538) (lf 8855446061760190873654) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1827031) (lf 936842186350526506) (lf 1827031) (lf 1827031)) (lf 8658067553) (lf 702640710196887568))) (node (node (node (lf 10537279629) (lf 113254932742168) (lf 10537279629) (lf 10537279629)) (node (lf 9224227823600260169882) (lf 105013292957716) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 7449960523) (lf 3162439)) (node (node (lf 1261025489527685140) (lf 8855364982673246896156) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 44535523139655) (lf 105015709941810) (lf 44535523139655) (lf 44535523139655)) (lf 16577880243) (lf 3441023)) (node (node (lf 270365) (lf 9150593962542034059310) (lf 270365) (lf 270365)) (node (lf 14430134423) (lf 1004418179583852624) (lf 14430134423) (lf 14430134423)) (lf 70926889558109) (lf 1116999922186387510)) (node (node (lf 1071961176664260750) (lf 15033172040) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1892581) (lf 990895278289027120) (lf 1892581) (lf 1892581)) (lf 3219847) (lf 9150368766067990708240)))) (node (node (node (node (lf 1597579) (lf 117657408552976) (lf 1597579) (lf 1597579)) (node (lf 133053122240658) (lf 119861129461846) (lf 133053122240658) (lf 133053122240658)) (node (lf 15638241477) (lf 846777896961278002) (lf 15638241477) (lf 15638241477)) (lf 3440925)) (node (node (lf 10035389090458612408334) (lf 6420223628153316507676) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 175925887369248) (lf 1004406082137194534) (lf 175925887369248) (lf 175925887369248)) (lf 1957999) (lf 3440987)) (node (node (lf 51129237069845) (lf 131952670539816) (lf 51129237069845) (lf 51129237069845)) (node (lf 62127843385361) (lf 122609640865874) (lf 62127843385361) (lf 62127843385361)) (lf 8121147495) (lf 117660831105048)) (node (node (lf 100617059377319) (lf 14362001460) (lf 100617059377319) (lf 100617059377319)) (node (lf 8191345281055680184474) (lf 990868890009862156) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 9335178535360133824700) (lf 1008919579315667022))) (node (node (node (lf 13356032135) (lf 9298275985030361579536) (lf 13356032135) (lf 13356032135)) (node (lf 101717107957927) (lf 8265123242996786741326) (lf 101717107957927) (lf 101717107957927)) (node (lf 15638257863) (lf 1044946176573243466) (lf 15638257863) (lf 15638257863)) (lf 3211569)) (node (node (lf 12013707411) (lf 927827290380206108) (lf 12013707411) (lf 12013707411)) (node (lf 15302435010) (lf 1004410480452206634) (lf 15302435010) (lf 15302435010)) (lf 62129722695761) (lf 3211625)) (node (node (lf 8117288054694580748428) (lf 100067235512366) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12470512453668770955282) (lf 1044940129527726140) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 1693423836756623476) (lf 1135014318951071772)) (node (node (lf 1515689) (lf 1008906378532159542) (lf 1515689) (lf 1515689)) (node (lf 16980386013) (lf 1062950677062189076) (lf 16980386013) (lf 16980386013)) (lf 2056431) (lf 783705503086870544))) (node (node (node (lf 13624500363) (lf 4832264216) (lf 13624500363) (lf 13624500363)) (node (lf 11584825526706189451290) (lf 1004406080392364044) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 108807751456828358694338600) (lf 8560226109981379395658) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3408193)) (node (node (lf 1677910035) (lf 1080949679992668188) (lf 1677910035) (lf 1677910035)) (node (lf 57729796874309) (lf 105015977410608) (lf 57729796874309) (lf 57729796874309)) (lf 1153054011731804368) (lf 3424633)) (node (node (lf 1269911) (lf 119858445107246) (lf 1269911) (lf 1269911)) (node (lf 2007261) (lf 1004418178912763974) (lf 2007261) (lf 2007261)) (lf 16980599019) (lf 113262784528436)) (node (node (lf 15906349227) (lf 117660227125306) (lf 15906349227) (lf 15906349227)) (node (lf 12987084341976450695248) (lf 101167015542832) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 1056889) (lf 85771570872336))) (node (node (node (lf 5301739535) (lf 13825064984) (lf 5301739535) (lf 5301739535)) (node (lf 8389107771) (lf 860290892853379092) (lf 8389107771) (lf 8389107771)) (lf 16846266603) (lf 3260747)) (node (node (lf 153933775577108) (lf 9150548916650155622428) (lf 153933775577108) (lf 153933775577108)) (node (lf 100949364644899552838074382) (lf 882810542271004722) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 9224480056519836713138) (lf 878287698908119056)) (node (node (lf 6509830169) (lf 9298276001523035996206) (lf 6509830169) (lf 6509830169)) (node (lf 118211661586583) (lf 1044957723190165586) (lf 118211661586583) (lf 118211661586583)) (lf 68726792364093) (lf 1135014320964337722)) (node (node (lf 3288719377) (lf 1117005965339246664) (lf 3288719377) (lf 3288719377)) (node (lf 1925351) (lf 1062957271447273520) (lf 1925351) (lf 1925351)) (lf 3326211) (lf 79169669464080)))) (node (node (node (node (lf 4630618117) (lf 136349106503696) (lf 4630618117) (lf 4630618117)) (node (lf 64325524299827) (lf 138552827412566) (lf 64325524299827) (lf 64325524299827)) (node (lf 1941733) (lf 882808893406216252) (lf 1941733) (lf 1941733)) (lf 3440927)) (node (node (lf 14026940557) (lf 6715398554930970476572) (lf 14026940557) (lf 14026940557)) (node (lf 565315) (lf 1004417077253636134) (lf 565315) (lf 565315)) (lf 16175194347) (lf 3375457)) (node (node (lf 51131384569877) (lf 9150593959243499175976) (lf 51131384569877) (lf 51131384569877)) (node (lf 123709085573265) (lf 129755191378028) (lf 123709085573265) (lf 123709085573265)) (lf 16712130803) (lf 136352529055768)) (node (node (lf 127005875314855) (lf 16643981364) (lf 127005875314855) (lf 127005875314855)) (node (lf 1810525) (lf 1044936278015803404) (lf 1810525) (lf 1810525)) (lf 1056879) (lf 1080981571400237142))) (node (node (node (lf 1376390) (lf 1080949679992307736) (lf 1376390) (lf 1376390)) (node (lf 9076653869361651925142) (lf 8855446079352376918102) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16577781959) (lf 1062963873617641552) (lf 16577781959) (lf 16577781959)) (lf 3391797)) (node (node (lf 12013756563) (lf 1080949679992504348) (lf 12013756563) (lf 12013756563)) (node (lf 47834057990151) (lf 1004418177033715754) (lf 47834057990151) (lf 47834057990151)) (lf 62129454063665) (lf 3285391)) (node (node (lf 8117414157133615890572) (lf 8043618181331607306286) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14698569875) (lf 1004411581708681284) (lf 14698569875) (lf 14698569875)) (lf 16712130805) (lf 878304193596047406)) (node (node (lf 10994520702000933650442) (lf 119858981978166) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1135030266232520860) (lf 7674737328758622568468) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 2023647) (lf 927820693310210064))) (node (node (node (lf 9887580933094851559428) (lf 100060390408216) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 103916399648939) (lf 1044940126306500620) (lf 103916399648939) (lf 103916399648939)) (lf 136905372803241) (lf 3522881)) (node (node (lf 5838659603) (lf 117658213859356) (lf 5838659603) (lf 5838659603)) (node (lf 12175328513094792527882) (lf 122609103093808) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 7852679219) (lf 3187075)) (node (node (lf 1237135) (lf 138550143057966) (lf 1237135) (lf 1237135)) (node (lf 2007189) (lf 1099000917913403462) (lf 2007189) (lf 2007189)) (lf 16846315707) (lf 131954482479156)) (node (node (lf 1941645) (lf 138550948364346) (lf 1941645) (lf 1941645)) (node (lf 12987084341976450596896) (lf 111063023042608) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 17249050873) (lf 9150287701274697891856))) (node (node (node (lf 9731956875) (lf 16107044888) (lf 9731956875) (lf 9731956875)) (node (lf 4094074909) (lf 1004413777510744084) (lf 4094074909) (lf 4094074909)) (lf 16846250187) (lf 3490127)) (node (node (lf 6107389979) (lf 9298239962830412316700) (lf 6107389979) (lf 6107389979)) (node (lf 8191291231262545068174) (lf 1044940128856637490) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 13724918087124272316468) (lf 1008913528579162128)) (node (node (lf 10805813393) (lf 102259413696564) (lf 10805813393) (lf 10805813393)) (node (lf 16711950551) (lf 1062972122370768988) (lf 16711950551) (lf 16711950551)) (lf 139105067180253) (lf 117660831105096)) (node (node (lf 7583703081) (lf 1135026961187029064) (lf 7583703081) (lf 7583703081)) (node (lf 1925315) (lf 1044943972181000240) (lf 1925315) (lf 1925315)) (lf 3326221) (lf 1008885487811067920))))) (node (node (node (node (node (lf 155659) (lf 102264245534736) (lf 155659) (lf 155659)) (node (lf 92487031301390908245950482) (lf 1135043453861691464) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7852597349) (lf 1098992666072973360) (lf 7852597349) (lf 7852597349)) (lf 3326229)) (node (node (lf 11745222791) (lf 1080981565829988376) (lf 11745222791) (lf 11745222791)) (node (lf 16980091067) (lf 1044957719029415956) (lf 16980091067) (lf 16980091067)) (lf 1639378441399517284) (lf 3277139)) (node (node (lf 12550627475) (lf 100066832859176) (lf 12550627475) (lf 12550627475)) (node (lf 53331750412361) (lf 103366441820220) (lf 53331750412361) (lf 53331750412361)) (lf 139104933028069) (lf 107214061027352)) (node (node (lf 417827) (lf 589876) (lf 417827) (lf 417827)) (node (lf 67626072694859) (lf 1099008064269221996) (lf 67626072694859) (lf 67626072694859)) (lf 139104664527037) (lf 13826023502))) (node (node (node (lf 4765048839) (lf 9150548910053085855760) (lf 4765048839) (lf 4765048839)) (node (lf 11363716799950764785684) (lf 131956428636256) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 7449944167) (lf 1098981675520393276) (lf 7449944167) (lf 7449944167)) (lf 3227943)) (node (node (lf 3422724115) (lf 8264925057125391384604) (lf 3422724115) (lf 3422724115)) (node (lf 1630403) (lf 1099000915765919782) (lf 1630403) (lf 1630403)) (lf 16040943791) (lf 3514795)) (node (node (lf 85837127663781805736230924) (lf 11677368366) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 131955422773392) (lf 1004410481660166204) (lf 131955422773392) (lf 131955422773392)) (lf 16577781975) (lf 107212853116956)) (node (node (lf 1384489) (lf 1135020364117164084) (lf 1384489) (lf 1384489)) (node (lf 1567305453124927516) (lf 1044916484390125588) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 14093889000144529899614) (lf 1080987068958376032))) (node (node (node (lf 2885804043) (lf 95662343831576) (lf 2885804043) (lf 2885804043)) (node (lf 136351858475176) (lf 860268902083624972) (lf 136351858475176) (lf 136351858475176)) (node (lf 66527500738633) (lf 1099005864776204392) (lf 66527500738633) (lf 66527500738633)) (lf 3522871)) (node (node (lf 29138736029701) (lf 8264979100320919928860) (lf 29138736029701) (lf 29138736029701)) (node (lf 963883583311200390) (lf 1098983323848310826) (lf 963883583311200390) (lf 963883583311200390)) (lf 132507192074449) (lf 3539313)) (node (node (lf 188431) (lf 11677532206) (lf 188431) (lf 188431)) (node (lf 1728709) (lf 1044957722250641476) (lf 1728709) (lf 1728709)) (lf 16712016057) (lf 1116999921649516590)) (node (node (lf 15772016811) (lf 8855364996966898057270) (lf 15772016811) (lf 15772016811)) (node (lf 778319) (lf 891813892429758502) (lf 778319) (lf 778319)) (lf 2105473) (lf 1116971880478343184))) (node (node (node (lf 86321394720907) (lf 1008908577555300376) (lf 86321394720907) (lf 86321394720907)) (node (lf 9224227824150620029098) (lf 1004393986301149204) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1925227) (lf 3260741)) (node (node (lf 14429642887) (lf 138548935098396) (lf 14429642887) (lf 14429642887)) (node (lf 1053962173196812426) (lf 129757338239024) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 16443662547) (lf 3359103)) (node (node (lf 8191210140627507527822) (lf 8855419035764380090414) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12618104422856248672278) (lf 1044957722653294666) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2072701) (lf 963877534855512118)) (node (node (lf 131403384971431) (lf 13825065032) (lf 131403384971431) (lf 131403384971431)) (node (lf 942187) (lf 129754720993328) (lf 942187) (lf 942187)) (lf 3162371) (lf 95667175669776)))) (node (node (node (node (lf 1204359) (lf 1116971880478736400) (lf 1204359) (lf 1204359)) (node (lf 133603213598867) (lf 131955220676686) (lf 133603213598867) (lf 133603213598867)) (node (lf 7852564549) (lf 1098999263142838320) (lf 7852564549) (lf 7852564549)) (lf 3490073)) (node (node (lf 44531361898509) (lf 1135030259721961496) (lf 44531361898509) (lf 44531361898509)) (node (lf 1564859) (lf 1004400584578973734) (lf 1564859) (lf 1564859)) (lf 16980517101) (lf 3473751)) (node (node (lf 14698373275) (lf 1080956277062434856) (lf 14698373275) (lf 14698373275)) (node (lf 53331750412305) (lf 108864470450246) (lf 53331750412305) (lf 53331750412305)) (lf 1135043461982863588) (lf 13086818328)) (node (node (lf 30239724216359) (lf 131948912115764) (lf 30239724216359) (lf 30239724216359)) (node (lf 121510733373595) (lf 846753699786522636) (lf 121510733373595) (lf 121510733373595)) (lf 9445872513900345131196) (lf 16644595832))) (node (node (node (lf 1630343) (lf 9298167898639304491024) (lf 1630343) (lf 1630343)) (node (lf 1396180759362289702) (lf 138554572243056) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 6912794663) (lf 1044942878038360132) (lf 6912794663) (lf 6912794663)) (lf 3195179)) (node (node (lf 5570453523) (lf 819740897712701468) (lf 5570453523) (lf 5570453523)) (node (lf 1459221259681833026) (lf 122607895920682) (lf 1459221259681833026) (lf 1459221259681833026)) (lf 8855513644349823500462) (lf 3260771)) (node (node (lf 103914386137229) (lf 1080959575597154350) (lf 103914386137229) (lf 103914386137229)) (node (lf 1728595) (lf 945860937725395004) (lf 1728595) (lf 1728595)) (lf 66528440393833) (lf 963877533110681628)) (node (node (lf 1384615) (lf 102266795671606) (lf 1384615) (lf 1384615)) (node (lf 16980353243) (lf 891813891221798932) (lf 16980353243) (lf 16980353243)) (lf 2105567) (lf 1135039060579942512))) (node (node (node (lf 11476787339) (lf 1080959575597105176) (lf 11476787339) (lf 11476787339)) (node (lf 16644513960) (lf 122604942131212) (lf 16644513960) (lf 16644513960)) (node (lf 66527500509225) (lf 9003056050843736145988) (lf 66527500509225) (lf 66527500509225)) (lf 3522875)) (node (node (lf 10537312403) (lf 927827290380369948) (lf 10537312403) (lf 10537312403)) (node (lf 44535120453701) (lf 12819300400) (lf 44535120453701) (lf 44535120453701)) (lf 1153054011731837160) (lf 3309941)) (node (node (lf 1319055) (lf 1116988373153153070) (lf 1319055) (lf 1319055)) (node (lf 16443400389) (lf 1099000917779185732) (lf 16443400389) (lf 16443400389)) (lf 8389615675) (lf 13086818356)) (node (node (lf 1548459) (lf 9150666024534118629430) (lf 1548459) (lf 1548459)) (node (lf 1827023) (lf 846777896424407082) (lf 1827023) (lf 1827023)) (lf 1056893) (lf 6715317483540607893520))) (node (node (node (lf 85771571798154) (lf 117653516124184) (lf 85771571798154) (lf 85771571798154)) (node (lf 1548349) (lf 122605479002132) (lf 1548349) (lf 1548349)) (lf 8255266891) (lf 3227975)) (node (node (lf 1261025489527685140) (lf 9150512887853136592924) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 43435743043599) (lf 122607895986226) (lf 43435743043599) (lf 43435743043599)) (lf 16846315731) (lf 3506559)) (node (node (lf 6509830173) (lf 9298167915131978907694) (lf 6509830173) (lf 6509830173)) (node (lf 16577650887) (lf 1004423677142073424) (lf 16577650887) (lf 16577650887)) (lf 68727329366109) (lf 1135014320695902262)) (node (node (lf 1071961176664227982) (lf 16107044936) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1925349) (lf 891820483057057840) (lf 1925349) (lf 1925349)) (lf 3285391) (lf 9297942718657935556624)))) (node (node (node (node (lf 1597587) (lf 119856431841296) (lf 1597587) (lf 1597587)) (node (lf 133053390676114) (lf 123159664394326) (lf 133053390676114) (lf 133053390676114)) (node (lf 1908965) (lf 936849889508851762) (lf 1908965) (lf 1908965)) (lf 3490077)) (node (node (lf 9731956877) (lf 92369446043676) (lf 9731956877) (lf 9731956877)) (node (lf 175930450870304) (lf 1004410480183771174) (lf 175930450870304) (lf 175930450870304)) (lf 7584211023) (lf 3539291)) (node (node (lf 51129505521677) (lf 136350717116456) (lf 51129505521677) (lf 51129505521677)) (node (lf 62128917192721) (lf 120959098355804) (lf 62128917192721) (lf 62128917192721)) (lf 8121147479) (lf 119859854393368)) (node (node (lf 96218610196615) (lf 14630469684) (lf 96218610196615) (lf 96218610196615)) (node (lf 9224371956933029675162) (lf 1044912086343614476) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9445872510601273245884) (lf 1080977173353726030))) (node (node (node (lf 11342585991) (lf 783712100156669976) (lf 11342585991) (lf 11342585991)) (node (lf 101717107957911) (lf 9150666037728258162766) (lf 101717107957911) (lf 101717107957911)) (node (lf 15638257831) (lf 945870283305795664) (lf 15638257831) (lf 15638257831)) (lf 3244337)) (node (node (lf 14161191059) (lf 963856087936040988) (lf 14161191059) (lf 14161191059)) (node (lf 1630279) (lf 1004411579963850794) (lf 1630279) (lf 1630279)) (lf 62129722695729) (lf 3178861)) (node (node (lf 8117414157133615939732) (lf 8264961095818015064110) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14698602707) (lf 1044957721713770556) (lf 14698602707) (lf 14698602707)) (lf 1693419988264583272) (lf 1135014319756378152)) (node (node (lf 15637881001) (lf 1080963973643829302) (lf 15637881001) (lf 15637881001)) (node (lf 15101304989) (lf 1098979474081218580) (lf 15101304989) (lf 15101304989)) (lf 2056415) (lf 79168327057424))) (node (node (node (lf 7453250302387237781643) (lf 426008) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11585104750433446281258) (lf 882810539720867852) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 136905372803303) (lf 8560235120479169036368) (lf 136905372803303) (lf 136905372803303)) (lf 3440961)) (node (node (lf 1677910023) (lf 1116978477548503068) (lf 1677910023) (lf 1677910023)) (node (lf 1663051) (lf 122608163455024) (lf 1663051) (lf 1663051)) (lf 1153054011597586640) (lf 3449251)) (node (node (lf 1269903) (lf 123156980039726) (lf 1269903) (lf 1269903)) (node (lf 1810581) (lf 1004423676470984774) (lf 1810581) (lf 1810581)) (lf 16980599003) (lf 117660831105076)) (node (node (lf 15906201741) (lf 123157785346106) (lf 15906201741) (lf 15906201741)) (node (lf 12986944728738600452128) (lf 103366441533488) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 8657969249) (lf 7600761199080276983824))) (node (node (node (lf 5301723147) (lf 14362001432) (lf 5301723147) (lf 5301723147)) (node (lf 33539064504349) (lf 1004406080929234964) (lf 33539064504349) (lf 33539064504349)) (lf 15906726091) (lf 3293515)) (node (node (lf 1269787) (lf 9298122869240100470812) (lf 1269787) (lf 1269787)) (node (lf 131405666967755) (lf 1004410480989077554) (lf 131405666967755) (lf 131405666967755)) (lf 2007157) (lf 878297594512916496)) (node (node (lf 270353) (lf 12214255668) (lf 270353) (lf 270353)) (node (lf 9076798001593970114710) (lf 1062972121699680338) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 114852675792889672658419772) (lf 589859)) (node (node (lf 7583703087) (lf 981902372551442504) (lf 7583703087) (lf 7583703087)) (node (lf 1990887) (lf 936857579513495600) (lf 1990887) (lf 1990887)) (lf 3350935) (lf 9664102416)))) (node (node (node (node (lf 4630683653) (lf 138548129792016) (lf 4630683653) (lf 4630683653)) (node (lf 64324987412501) (lf 123159932829786) (lf 64324987412501) (lf 64324987412501)) (node (lf 16443547845) (lf 891816092660973628) (lf 16443547845) (lf 16443547845)) (lf 3490079)) (node (node (lf 114909770817677) (lf 6862972507520915324956) (lf 114909770817677) (lf 114909770817677)) (node (lf 581699) (lf 1004418176765280294) (lf 581699) (lf 581699)) (lf 16175194343) (lf 3408225)) (node (node (lf 51131384569869) (lf 9298167911833444024360) (lf 51131384569869) (lf 51131384569869)) (node (lf 132505178595473) (lf 129757338861676) (lf 132505178595473) (lf 132505178595473)) (lf 16712130791) (lf 138551552344088)) (node (node (lf 819750800968704134) (lf 16912449588) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 68725987057755) (lf 101165002260500) (lf 68725987057755) (lf 68725987057755)) (lf 1056863) (lf 1117010368419266646))) (node (node (node (lf 1376400) (lf 11274616856) (lf 1376400) (lf 1376400)) (node (lf 9076653869361651826838) (lf 9298239996915272777818) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16577781927) (lf 1098992670636671056) (lf 16577781927) (lf 16577781927)) (lf 3424565)) (node (node (lf 14161240211) (lf 100066027552796) (lf 14161240211) (lf 14161240211)) (node (lf 98531217785703672605851654) (lf 1004423674591936554) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 111225898279995991999184976) (lf 3441009)) (node (node (lf 270359) (lf 8264979110216524578862) (lf 270359) (lf 270359)) (node (lf 16309182611) (lf 1004413780731969604) (lf 16309182611) (lf 16309182611)) (lf 16712130745) (lf 13087653934)) (node (node (lf 10994736874783047434250) (lf 123157516910646) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1826911) (lf 8560226080294565445652) (lf 1826911) (lf 1826911)) (lf 2023615) (lf 963849490866044944))) (node (node (node (lf 1206973497100812292) (lf 12214255640) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 103916399648923) (lf 1044957718492545036) (lf 103916399648923) (lf 103916399648923)) (lf 1117024664621465828) (lf 3547567)) (node (node (lf 5838921751) (lf 119857237147676) (lf 5838921751) (lf 5838921751)) (node (lf 12175328519691862294538) (lf 115461539381296) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 8255332403) (lf 3219847)) (node (node (lf 1564823) (lf 8265069182209072152622) (lf 1564823) (lf 1564823)) (node (lf 1098999269451923604) (lf 1004417079669555274) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 16846250203) (lf 138551552344116)) (node (node (lf 129754989936780) (lf 8855446063959214129210) (lf 129754989936780) (lf 129754989936780)) (node (lf 15101305041) (lf 114361557975088) (lf 15101305041) (lf 15101305041)) (lf 17249050865) (lf 9297861653864642740240))) (node (node (node (lf 9731956871) (lf 16643981336) (lf 9731956871) (lf 9731956871)) (node (lf 8389107765) (lf 1004417076045676564) (lf 8389107765) (lf 8389107765)) (lf 16846250155) (lf 3211601)) (node (node (lf 10537361555) (lf 783718698971414568) (lf 10537361555) (lf 10537361555)) (node (lf 8781650092566125297806) (lf 1044957721042681906) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 13724936101522781798452) (lf 1080971122617221136)) (node (node (lf 15100813469) (lf 12482723892) (lf 15100813469) (lf 15100813469)) (node (lf 2040033) (lf 1099000919389798492) (lf 2040033) (lf 2040033)) (lf 139105067049149) (lf 123158389325896)) (node (node (lf 7583703057) (lf 1080987063388209224) (lf 7583703057) (lf 7583703057)) (node (lf 1990851) (lf 990902974870536240) (lf 1990851) (lf 1990851)) (lf 3375377) (lf 1080943082922737680))))) (node (node (node (node (node (lf 286739) (lf 9297996761853464100880) (lf 286739) (lf 286739)) (node (lf 92487031319405306755432466) (lf 117661569302606) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 7047258181) (lf 990907372917112880) (lf 7047258181) (lf 7047258181)) (lf 3375385)) (node (node (lf 13892968591) (lf 1080983764853276696) (lf 13892968591) (lf 13892968591)) (node (lf 139100906021021) (lf 1062972117538930708) (lf 139100906021021) (lf 139100906021021)) (lf 16175177963) (lf 3293523)) (node (node (lf 14698111123) (lf 8264961092519480180776) (lf 14698111123) (lf 14698111123)) (node (lf 62127843434569) (lf 122608164470844) (lf 62127843434569) (lf 62127843434569)) (lf 16980582645) (lf 13086654488)) (node (node (lf 1876137) (lf 113254932742196) (lf 1876137) (lf 1876137)) (node (lf 104576584825608357357961242) (lf 1099008066416705644) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 139104664395965) (lf 14362894422))) (node (node (node (lf 1171591) (lf 9298122862643030704144) (lf 1171591) (lf 1171591)) (node (lf 1387172460931489812) (lf 136354475212896) (lf 1387172460931489812) (lf 1387172460931489812)) (node (lf 7986815079) (lf 891820490707484740) (lf 7986815079) (lf 7986815079)) (lf 3326247)) (node (node (lf 5570207763) (lf 8855220867485170778140) (lf 5570207763) (lf 5570207763)) (node (lf 1663171) (lf 105014769352746) (lf 1663171) (lf 1663171)) (lf 16040911055) (lf 3539297)) (node (node (lf 103914386186389) (lf 927837185984856110) (lf 103914386186389) (lf 103914386186389)) (node (lf 1080987069898670224) (lf 1004411581171810364) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 16577781943) (lf 878301993364799516)) (node (node (lf 57727649128487) (lf 1135024762163740724) (lf 57727649128487) (lf 57727649128487)) (node (lf 1567320846287716380) (lf 828760197903564820) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 2105595) (lf 1117015865977405536))) (node (node (node (lf 5033517067) (lf 11677319192) (lf 5033517067) (lf 5033517067)) (node (lf 16644513974) (lf 1004384090159480844) (lf 16644513974) (lf 16644513974)) (node (lf 66528037642313) (lf 8117504244514963456060) (lf 66528037642313) (lf 66528037642313)) (lf 3359035)) (node (node (lf 10182728842672787832836) (lf 8855274910680699322396) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1035941177349128326) (lf 1099000916034355242) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 132507057856721) (lf 3178869)) (node (node (lf 10551960966120767406094) (lf 927837185985019950) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 2007251) (lf 1062957277017636932) (lf 2007251) (lf 2007251)) (lf 9445854497302812360888) (lf 1135014320159031342)) (node (node (lf 12550758539) (lf 8265105215404137693238) (lf 12550758539) (lf 12550758539)) (node (lf 1843423) (lf 1044936279760633894) (lf 1843423) (lf 1843423)) (lf 8658067577) (lf 1134986279256260624))) (node (node (node (lf 9731940491) (lf 1080966172666970136) (lf 9731940491) (lf 9731940491)) (node (lf 9224227824150620029082) (lf 860280997248581652) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 7315742795) (lf 3293509)) (node (node (lf 14429905047) (lf 7896134290838605381660) (lf 14429905047) (lf 14429905047)) (node (lf 8634058124478159274122) (lf 134153237332016) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16443662515) (lf 3383707)) (node (node (lf 2214830105) (lf 9298140893534214635566) (lf 2214830105) (lf 2214830105)) (node (lf 12618104422856248573974) (lf 1062972121162809418) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 68727732084829) (lf 1008913531129298998)) (node (node (lf 855780147877691534) (lf 14362001480) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 876579) (lf 134152767569968) (lf 876579) (lf 876579)) (lf 3187075) (lf 8264925050528321617936)))) (node (node (node (node (lf 1597575) (lf 1134986279256653840) (lf 1597575) (lf 1597575)) (node (lf 102266796662930) (lf 136353267253326) (lf 102266796662930) (lf 102266796662930)) (node (lf 15906709733) (lf 1062977062656868400) (lf 15906709733) (lf 15906709733)) (lf 3522841)) (node (node (lf 44533509398541) (lf 1117024657037197336) (lf 44533509398541) (lf 44533509398541)) (node (lf 1564855) (lf 105015709843494) (lf 1564855) (lf 1564855)) (lf 16980484325) (lf 3490135)) (node (node (lf 8043618171440365453450) (lf 113260972589096) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 62128917192777) (lf 122608835559494) (lf 62128917192777) (lf 62128917192777)) (lf 2023543) (lf 1597464)) (node (node (lf 88859811084653856798556166) (lf 138546787188788) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 138003407790235) (lf 882782497342357516) (lf 138003407790235) (lf 138003407790235)) (lf 9445872513900345000124) (lf 16912449571))) (node (node (node (lf 13355835527) (lf 9150666003643397701648) (lf 13355835527) (lf 13355835527)) (node (lf 1396180759362289686) (lf 138555109113976) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 16040927463) (lf 936857586492899398) (lf 16040927463) (lf 16040927463)) (lf 3309867)) (node (node (lf 10134659219) (lf 85766739230748) (lf 10134659219) (lf 10134659219)) (node (lf 11953940559313576148996) (lf 1004406082405629994) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1974385) (lf 3309923)) (node (node (lf 121508719730829) (lf 1135002771930906670) (lf 121508719730829) (lf 121508719730829)) (node (lf 12470512453668972421186) (lf 1004418178241675324) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 70926621122665) (lf 1008913529384468508)) (node (node (lf 12416524455) (lf 12214403126) (lf 12416524455) (lf 12416524455)) (node (lf 14832853149) (lf 936849887495585812) (lf 14832853149) (lf 14832853149)) (lf 2105535) (lf 1135043458626453624))) (node (node (node (lf 11476885643) (lf 1116988373152940056) (lf 11476885643) (lf 11476885643)) (node (lf 1531963) (lf 105015709630476) (lf 1531963) (lf 1531963)) (node (lf 108807751488355205487820872) (lf 9002947965552190685254) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3350935)) (node (node (lf 10470203538) (lf 981870486714122268) (lf 10470203538) (lf 10470203538)) (node (lf 57729259987013) (lf 12348809264) (lf 57729259987013) (lf 57729259987013)) (lf 1085498367919587536) (lf 3252619)) (node (node (lf 1564833) (lf 113261375242286) (lf 1564833) (lf 1564833)) (node (lf 14161584277) (lf 1004413780866187334) (lf 14161584277) (lf 14161584277)) (lf 8255135803) (lf 1597492)) (node (node (lf 1400973) (lf 9298239977124063477814) (lf 1400973) (lf 1400973)) (node (lf 1843297) (lf 936849888971980842) (lf 1843297) (lf 1843297)) (lf 8658034801) (lf 6862891436130552741904))) (node (node (node (lf 1171471) (lf 123151745351704) (lf 1171471) (lf 1171471)) (node (lf 4094124085) (lf 1004400583371014164) (lf 4094124085) (lf 4094124085)) (lf 7181262891) (lf 3162443)) (node (node (lf 153933305790484) (lf 9298086840443081441308) (lf 153933305790484) (lf 153933305790484)) (node (lf 100949364644900102929465358) (lf 846774592856358962) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16846315699) (lf 3539327)) (node (node (lf 2214797329) (lf 9150666020136072118318) (lf 2214797329) (lf 2214797329)) (node (lf 14430036119) (lf 1044957723055947856) (lf 14430036119) (lf 14430036119)) (lf 68727329366077) (lf 1008913531397734458)) (node (node (lf 8781505959233624260750) (lf 16643981384) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1990885) (lf 936856480001851440) (lf 1990885) (lf 1990885)) (lf 3293443) (lf 819734300642934800)))) (node (node (node (node (lf 106662426919046) (lf 123154966773776) (lf 106662426919046) (lf 106662426919046)) (node (lf 1089973376620322962) (lf 131955757547606) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 16443613413) (lf 1044936280565940274) (lf 16443613413) (lf 16443613413)) (lf 3522845)) (node (node (lf 14026940559) (lf 8855193845887406506012) (lf 14026940559) (lf 14026940559)) (node (lf 1441222253529661472) (lf 1004411579695415334) (lf 1441222253529661472) (lf 1441222253529661472)) (lf 7584210991) (lf 3277149)) (node (node (lf 33537050976269) (lf 138549740404776) (lf 33537050976269) (lf 33537050976269)) (node (lf 12396716465226540187664) (lf 127556168122472) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 8121147447) (lf 123158389325848)) (node (node (lf 127005338443943) (lf 15033172020) (lf 127005338443943) (lf 127005338443943)) (node (lf 9224371956933029609626) (lf 882806691430170636) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1056891) (lf 1135020368882270286))) (node (node (node (lf 11275468934) (lf 10469212184) (lf 11275468934) (lf 11275468934)) (node (lf 7010591510958326464662) (lf 9298239990318203011150) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16040911047) (lf 990906279579582544) (lf 16040911047) (lf 16040911047)) (lf 3162419)) (node (node (lf 12013723795) (lf 981870486713958428) (lf 12013723795) (lf 12013723795)) (node (lf 47834058006599) (lf 1004413778987139114) (lf 47834058006599) (lf 47834058006599)) (lf 62129722499121) (lf 3244397)) (node (node (lf 8117414157133615939724) (lf 9297978763947629002798) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16309215443) (lf 1062972120223285308) (lf 16309215443) (lf 16309215443)) (lf 1693423836756623464) (lf 107214061076526)) (node (node (lf 1908905) (lf 1116992771199664182) (lf 1908905) (lf 1908905)) (node (lf 139103322218653) (lf 9002857866071852417044) (lf 139103322218653) (lf 139103322218653)) (lf 2056383) (lf 79169669234704))) (node (node (node (lf 1155085) (lf 123151745187864) (lf 1155085) (lf 1155085)) (node (lf 11585104750433446281242) (lf 1004410478438940684) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 132506789404841) (lf 9003056057440805912656) (lf 132506789404841) (lf 132506789404841)) (lf 3473729)) (node (node (lf 3691192343) (lf 1134992876326420508) (lf 3691192343) (lf 3691192343)) (node (lf 58829979639883) (lf 107764957872176) (lf 58829979639883) (lf 58829979639883)) (lf 1990771) (lf 3506553)) (node (node (lf 1564827) (lf 131953073193006) (lf 1564827) (lf 1564827)) (node (lf 2007237) (lf 1044957722384859206) (lf 2007237) (lf 2007237)) (lf 16980598971) (lf 119859854393396)) (node (node (lf 1548429) (lf 131953878499386) (lf 1548429) (lf 1548429)) (node (lf 12987084341976450695200) (lf 107764488110128) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 1056881) (lf 8264843985735028801552))) (node (node (node (lf 5301723143) (lf 14630469656) (lf 5301723143) (lf 5301723143)) (node (lf 68723570860085) (lf 1004410478975811604) (lf 68723570860085) (lf 68723570860085)) (lf 16040943819) (lf 3359055)) (node (node (lf 3959660571) (lf 8855446047466539712540) (lf 3959660571) (lf 3959660571)) (node (lf 131405666967751) (lf 1004411580500721714) (lf 131405666967751) (lf 131405666967751)) (lf 68727597867061) (lf 107212047810576)) (node (node (lf 6509830161) (lf 1080963973643681844) (lf 6509830161) (lf 6509830161)) (node (lf 1843415) (lf 1099000918718709842) (lf 1843415) (lf 1843415)) (lf 114852675792889672658288700) (lf 1597512)) (node (node (lf 62125695688721) (lf 1117010363385823304) (lf 62125695688721) (lf 62125695688721)) (node (lf 1892547) (lf 945864778902454320) (lf 1892547) (lf 1892547)) (lf 3178765) (lf 927820693310439440)))) (node (node (node (node (lf 1105927) (lf 7896134284241535614992) (lf 1105927) (lf 1105927)) (node (lf 64325524299797) (lf 131956025983066) (lf 64325524299797) (lf 64325524299797)) (node (lf 2007269) (lf 936852088934760508) (lf 2007269) (lf 2007269)) (lf 3522847)) (node (node (lf 14027071633) (lf 783712101901647900) (lf 14027071633) (lf 14027071633)) (node (lf 614467) (lf 1004423674323501094) (lf 614467) (lf 614467)) (lf 16175194319) (lf 3440993)) (node (node (lf 85835946946058649289785356) (lf 819750793317351470) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 132506252353681) (lf 134153237889140) (lf 132506252353681) (lf 132506252353681)) (lf 16712130743) (lf 783712100156727324)) (node (node (lf 1035923583082487942) (lf 963883575726948404) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 53332555816989) (lf 846758097833033748) (lf 53332555816989) (lf 53332555816989)) (lf 1007735) (lf 1135024766928781398))) (node (node (node (lf 1138699) (lf 95661001654296) (lf 1138699) (lf 1138699)) (node (lf 9076653868811560468630) (lf 9150666047623862812768) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15503777959) (lf 1044950574619754578) (lf 15503777959) (lf 15503777959)) (lf 3359031)) (node (node (lf 14161436819) (lf 8855256896282189807644) (lf 14161436819) (lf 14161436819)) (node (lf 127008023109831) (lf 1044940128319766570) (lf 127008023109831) (lf 127008023109831)) (lf 111225898279995991998988336) (lf 3457393)) (node (node (lf 270351) (lf 8855274920576303972398) (lf 270351) (lf 270351)) (node (lf 133605092909203) (lf 1004417079266902084) (lf 133605092909203) (lf 133605092909203)) (lf 17249018101) (lf 963877534318641198)) (node (node (lf 10994736881380117200906) (lf 131953610063926) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 794719) (lf 101166210220070) (lf 794719) (lf 794719)) (lf 1958111) (lf 981863889643962384))) (node (node (node (lf 1206980094371930122) (lf 1008906378532012056) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 138001394393259) (lf 1062972117002059788) (lf 138001394393259) (lf 138001394393259)) (lf 1117020816129425576) (lf 3178821)) (node (node (lf 12282159251) (lf 123155772080156) (lf 12282159251) (lf 12282159251)) (node (lf 1053962173398212802) (lf 122609640030256) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 7718199347) (lf 3391869)) (node (node (lf 1826967) (lf 9150512897748741242926) (lf 1826967) (lf 1826967)) (node (lf 1761367) (lf 1004418179181199434) (lf 1761367) (lf 1761367)) (lf 16846250171) (lf 878304194132918326)) (node (node (lf 1433647) (lf 9298167921729048674362) (lf 1433647) (lf 1433647)) (node (lf 17248821457) (lf 115461069619248) (lf 17248821457) (lf 17248821457)) (lf 17249050849) (lf 92368640737296))) (node (node (node (lf 11745239183) (lf 16912449560) (lf 11745239183) (lf 11745239183)) (node (lf 8389107741) (lf 1004418175557320724) (lf 8389107741) (lf 8389107741)) (lf 15772246187) (lf 3244369)) (node (node (lf 10537361547) (lf 95668786282536) (lf 10537361547) (lf 10537361547)) (node (lf 8781650092566125265038) (lf 1062972119552196658) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 139104933028083) (lf 1116999919636250640)) (node (node (lf 15100813457) (lf 1008908577555300404) (lf 15100813457) (lf 15100813457)) (node (lf 16644833494) (lf 1062977068226936936) (lf 16644833494) (lf 16644833494)) (lf 141304224653533) (lf 131954482479176)) (node (node (lf 11216124826914795094032) (lf 1117015860944044104) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1089999768121016514) (lf 1044946171204288560) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3457297) (lf 1134986279256490000))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9664266256) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 133603213631667) (lf 119860592590926) (lf 133603213631667) (lf 133603213631667)) (node (lf 7852630117) (lf 1044956066809086000) (lf 7852630117) (lf 7852630117)) (lf 3408153)) (node (node (lf 1187857) (lf 1080987063388209176) (lf 1187857) (lf 1187857)) (node (lf 16980091037) (lf 1099000914557960212) (lf 16980091037) (lf 16980091037)) (lf 16980484331) (lf 3359063)) (node (node (lf 12550627467) (lf 8264979106917989695528) (lf 12550627467) (lf 12550627467)) (node (lf 44535523123217) (lf 107764958822468) (lf 44535523123217) (lf 44535523123217)) (lf 16712114405) (lf 107214597963800)) (node (node (lf 1867944) (lf 117653516124212) (lf 1867944) (lf 1867944)) (node (lf 104576584825608357357895706) (lf 666609713886167052) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 139104127525053) (lf 15033983072))) (node (node (node (lf 1237127) (lf 8855446040869469945872) (lf 1237127) (lf 1237127)) (node (lf 1499191) (lf 138553498501216) (lf 1499191) (lf 1499191)) (node (lf 7047274567) (lf 936856486981271620) (lf 7047274567) (lf 7047274567)) (lf 3424553)) (node (node (lf 3422773267) (lf 9150368772665060474908) (lf 3422773267) (lf 3422773267)) (node (lf 1728707) (lf 122606955397162) (lf 1728707) (lf 1728707)) (lf 16040911023) (lf 3162467)) (node (node (lf 103914654638229) (lf 963865983540690990) (lf 103914654638229) (lf 103914654638229)) (node (lf 1080987069898670224) (lf 1004413780195098684) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 16577650871) (lf 107212853280796)) (node (node (lf 1333122667527872550) (lf 1080987063388209204) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 15101305051) (lf 846777894948012052) (lf 15101305051) (lf 15101305051)) (lf 2105591) (lf 1135030264486920288))) (node (node (node (lf 10403029131) (lf 927837185984806936) (lf 10403029131) (lf 10403029131)) (node (lf 136351858475176) (lf 1004393985764278284) (lf 136351858475176) (lf 136351858475176)) (node (lf 66528037642281) (lf 9002902928456405270596) (lf 66528037642281) (lf 66528037642281)) (lf 3391803)) (node (node (lf 10182836929063844724740) (lf 9297996768450533867548) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1035945575395639430) (lf 105015306240048) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 141303419347153) (lf 3228021)) (node (node (lf 1319067) (lf 1008901980485648430) (lf 1319067) (lf 1319067)) (node (lf 1728661) (lf 1062972120760156228) (lf 1728661) (lf 1728661)) (lf 2056315) (lf 107214597963828)) (node (node (lf 102816082649227) (lf 8855401025763917086774) (lf 102816082649227) (lf 102816082649227)) (node (lf 1827035) (lf 101166478655530) (lf 1827035) (lf 1827035)) (lf 8658067569) (lf 6420169578360718196752))) (node (node (node (lf 10537246859) (lf 589848) (lf 10537246859) (lf 10537246859)) (node (lf 9224227824150619963546) (lf 1004396185324437524) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 7315742763) (lf 3342661)) (node (node (lf 963870385950048390) (lf 8043708243428550230044) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1695823) (lf 134155384815664) (lf 1695823) (lf 1695823)) (lf 16577880275) (lf 3408255)) (node (node (lf 2214830097) (lf 8855446057362144362542) (lf 2214830097) (lf 2214830097)) (node (lf 14430134471) (lf 1099000918181838922) (lf 14430134471) (lf 14430134471)) (lf 68727732084797) (lf 1080971125167358006)) (node (node (lf 1071961176664260774) (lf 14630469704) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 106994141370981130044981282) (lf 936852081955274800) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3195139) (lf 8855220860888101011472)))) (node (node (node (node (lf 1204363) (lf 113259361976336) (lf 1204363) (lf 1204363)) (node (lf 133053390700723) (lf 138552290541646) (lf 133053390700723) (lf 133053390700723)) (node (lf 16443580645) (lf 1099005860212703280) (lf 16443580645) (lf 16443580645)) (lf 3391773)) (node (node (lf 10035389081661512728588) (lf 1135039055815114776) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1564847) (lf 122607895887910) (lf 1564847) (lf 1564847)) (lf 1135039063399416036) (lf 3539287)) (node (node (lf 1286173) (lf 123156577386536) (lf 1286173) (lf 1286173)) (node (lf 53331750363153) (lf 114362028589136) (lf 53331750363153) (lf 53331750363153)) (lf 8121147507) (lf 113262784528408)) (node (node (lf 88859811120682653817520134) (lf 13825065012) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 9224371956933029675210) (lf 936825693676109836) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 9445872513899808129212) (lf 963883583041880142))) (node (node (node (lf 13355901063) (lf 9298239956233342550032) (lf 13355901063) (lf 13355901063)) (node (lf 1396180759362191382) (lf 8265105228598277226574) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 16577798375) (lf 1044943977549987910) (lf 16577798375) (lf 16577798375)) (lf 3326251)) (node (node (lf 10403094675) (lf 10469408796) (lf 10403094675) (lf 10403094675)) (node (lf 1459221259480481796) (lf 882810541734133802) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 62129856913457) (lf 3342691)) (node (node (lf 6936696433977169445004) (lf 819750794525327406) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12470512451469747699730) (lf 1004423675799896124) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 13872528070710259515496) (lf 1116999920441557020)) (node (node (lf 15637749927) (lf 963870381587365942) (lf 15637749927) (lf 15637749927)) (node (lf 139103053766813) (lf 1044936278552674324) (lf 139103053766813) (lf 139103053766813)) (lf 2056439) (lf 702640708586242064))) (node (node (node (lf 13624369291) (lf 1135002771930857496) (lf 13624369291) (lf 13624369291)) (node (lf 33539064487979) (lf 122607895674892) (lf 33539064487979) (lf 33539064487979)) (node (lf 108807456308923179341512744) (lf 9003056051943247773766) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3375425)) (node (node (lf 1237015) (lf 1008892084880998428) (lf 1237015) (lf 1237015)) (node (lf 57729796874311) (lf 14966784048) (lf 57729796874311) (lf 57729796874311)) (lf 1153054011731837136) (lf 3375481)) (node (node (lf 1826977) (lf 117659421818926) (lf 1826977) (lf 1826977)) (node (lf 1810629) (lf 1004417079401119814) (lf 1810629) (lf 1810629)) (lf 16980599027) (lf 113254932578339)) (node (node (lf 1941675) (lf 12482838586) (lf 1941675) (lf 1941675)) (node (lf 70925010313249) (lf 1044936280029069354) (lf 70925010313249) (lf 70925010313249)) (lf 8658034785) (lf 702640711539064848))) (node (node (node (lf 3154255887) (lf 131948912115736) (lf 3154255887) (lf 3154255887)) (node (lf 4094124061) (lf 105015709696020) (lf 4094124061) (lf 4094124061)) (lf 16040960235) (lf 3244363)) (node (node (lf 153933775577110) (lf 8043744272225569259548) (lf 153933775577110) (lf 153933775577110)) (node (lf 100949364644900102929432590) (lf 1004406082942500914) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16309182643) (lf 107212047581200)) (node (node (lf 270361) (lf 9298239972726016966702) (lf 270361) (lf 270361)) (node (lf 16577650839) (lf 1004423677276291154) (lf 16577650839) (lf 16577650839)) (lf 68727329235005) (lf 1080971125435793466)) (node (node (lf 3288719401) (lf 16912449608) (lf 3288719401) (lf 3288719401)) (node (lf 1876163) (lf 1044942872669356080) (lf 1876163) (lf 1876163)) (lf 3318163) (lf 837748699420852240)))) (node (node (node (node (lf 1409392645) (lf 131951059927056) (lf 1409392645) (lf 1409392645)) (node (lf 33538661834773) (lf 136353804124246) (lf 33538661834773) (lf 33538661834773)) (node (lf 15906676933) (lf 1098979476094484530) (lf 15906676933) (lf 15906676933)) (lf 3359007)) (node (node (lf 10805715085) (lf 783712100559470620) (lf 10805715085) (lf 10805715085)) (node (lf 175930450772000) (lf 1004413778718703654) (lf 175930450772000) (lf 175930450772000)) (lf 7449731119) (lf 3318163)) (node (node (lf 51129237020685) (lf 8855446054063609479208) (lf 51129237020685) (lf 51129237020685)) (node (lf 132506252353743) (lf 127558315606120) (lf 132506252353743) (lf 132506252353743)) (lf 7986667575) (lf 131954482479128)) (node (node (lf 100616656707719) (lf 16107044916) (lf 100616656707719) (lf 100616656707719)) (node (lf 9224371956382669815962) (lf 891813890684928012) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1056887) (lf 1008923977362178134))) (node (node (node (lf 1179782) (lf 1008892084880637976) (lf 1179782) (lf 1179782)) (node (lf 9076653869361651925158) (lf 8265123247394833252438) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16040911015) (lf 1044949475108126800) (lf 16040911015) (lf 16040911015)) (lf 3309875)) (node (node (lf 14161207443) (lf 1008892084880834588) (lf 14161207443) (lf 14161207443)) (node (lf 47833655336967) (lf 945860936517435434) (lf 47833655336967) (lf 47833655336967)) (lf 70926084153425) (lf 3342701)) (node (node (lf 8117414155484147122316) (lf 102266258800686) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16309248211) (lf 1099000917242314812) (lf 16309248211) (lf 16309248211)) (lf 1693423836756607080) (lf 878301994572759086)) (node (node (lf 1400875) (lf 117659958689846) (lf 1400875) (lf 1400875)) (node (lf 16980353181) (lf 7674728321559367811092) (lf 16980353181) (lf 16980353181)) (lf 2023663) (lf 9663873040))) (node (node (node (lf 9887580933094851559428) (lf 131948911951896) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11585104750433446215706) (lf 1004423672578670604) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 132506789388457) (lf 3506497)) (node (node (lf 5838675991) (lf 113260167282716) (lf 5838675991) (lf 5838675991)) (node (lf 12175256455500754599946) (lf 122608700391472) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 7852679251) (lf 3539321)) (node (node (lf 1826971) (lf 136351119769646) (lf 1826971) (lf 1826971)) (node (lf 1613973) (lf 1062972120894373958) (lf 1613973) (lf 1613973)) (lf 16846315739) (lf 123158389325876)) (node (node (lf 1941693) (lf 136351925076026) (lf 1941693) (lf 1941693)) (node (lf 106390194929471084095471648) (lf 108863999754288) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 1056865) (lf 8855139796094808195088))) (node (node (node (lf 5301985295) (lf 15033171992) (lf 5301985295) (lf 5301985295)) (node (lf 68723570860061) (lf 1004411578487455764) (lf 68723570860061) (lf 68723570860061)) (lf 16040943787) (lf 3457359)) (node (node (lf 6107144219) (lf 9150666010240467468316) (lf 6107144219) (lf 6107144219)) (node (lf 8781650092566125297862) (lf 1004423675128807474) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 13724936103172250681444) (lf 963877532305375248)) (node (node (lf 794657) (lf 1135007169977434164) (lf 794657) (lf 794657)) (node (lf 2040023) (lf 1044957723861254236) (lf 2040023) (lf 2040023)) (lf 114852675792886373586534460) (lf 113262784528456)) (node (node (lf 3288670225) (lf 1117012562409111624) (lf 3288670225) (lf 3288670225)) (node (lf 1990891) (lf 990900775847247920) (lf 1990891) (lf 1990891)) (lf 3293453) (lf 963849490866274320)))) (node (node (node (node (lf 2617368583) (lf 9150512881256066826256) (lf 2617368583) (lf 2617368583)) (node (lf 1387141674136125460) (lf 136354072559706) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 1876165) (lf 1044938479991849020) (lf 1876165) (lf 1876165)) (lf 3162407)) (node (node (lf 936836693155233932) (lf 95667980976156) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 680003) (lf 1044957720237375526) (lf 680003) (lf 680003)) (lf 16175194287) (lf 3473761)) (node (node (lf 85837127663781805736280084) (lf 837765192095268910) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 131956429430990) (lf 134155385372788) (lf 131956429430990) (lf 131956429430990)) (lf 16577880279) (lf 783712101566103580)) (node (node (lf 1035927981128999046) (lf 1008919572671742004) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 68725718605853) (lf 882786895388868628) (lf 68725718605853) (lf 68725718605853)) (lf 1007727) (lf 1008926176385433690))) (node (node (node (lf 2885787659) (lf 819750793317302296) (lf 2885787659) (lf 2885787659)) (node (lf 136901614297257) (lf 9298240000213807661152) (lf 136901614297257) (lf 136901614297257)) (node (lf 9076870068535266164902) (lf 1044956072177893468) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408183)) (node (node (lf 1220629) (lf 102265050841116) (lf 1220629) (lf 1220629)) (node (lf 127007486173319) (lf 1044957720505810986) (lf 127007486173319) (lf 127007486173319)) (lf 111225898279995991730552880) (lf 3482023)) (node (node (lf 221207) (lf 9150422825756193669166) (lf 221207) (lf 221207)) (node (lf 8929206034056095482002) (lf 1004418178778546244) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16712114361) (lf 1008913530592428078)) (node (node (lf 12550791339) (lf 136351656640566) (lf 12550791339) (lf 12550791339)) (node (lf 778331) (lf 990883183661023270) (lf 778331) (lf 778331)) (lf 1958079) (lf 1008885487810838544))) (node (node (node (lf 1206980094170578948) (lf 1080963973643681816) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 102816351084699) (lf 1098983321835044876) (lf 102816351084699) (lf 102816351084699)) (lf 1117024664621465768) (lf 3195205)) (node (node (lf 14429642899) (lf 131951865233436) (lf 14429642899) (lf 14429642899)) (node (lf 981897982089117834) (lf 122610311200816) (lf 981897982089117834) (lf 981897982089117834)) (lf 16577896691) (lf 3416479)) (node (node (lf 1564815) (lf 8265105211006091182126) (lf 1564815) (lf 1564815)) (node (lf 65426780905495) (lf 1004423676739420234) (lf 65426780905495) (lf 65426780905495)) (lf 16846119099) (lf 107214598111286)) (node (node (lf 26941189349415) (lf 9150666026733141884986) (lf 26941189349415) (lf 26941189349415)) (node (lf 15101206689) (lf 120958627840048) (lf 15101206689) (lf 15101206689)) (lf 17249018097) (lf 783705503489703952))) (node (node (node (lf 13892722831) (lf 1008919572671741976) (lf 13892722831) (lf 13892722831)) (node (lf 68723570810909) (lf 1004423673115541524) (lf 68723570810909) (lf 68723570810909)) (lf 1941613) (lf 3162451)) (node (node (lf 12550643867) (lf 8264925063722461151272) (lf 12550643867) (lf 12550643867)) (node (lf 8781650092016033906830) (lf 1099000916571226162) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16712114419) (lf 1135014318145765392)) (node (node (lf 319523) (lf 1080966172666970164) (lf 319523) (lf 319523)) (node (lf 51133398278219) (lf 1062977070374420584) (lf 51133398278219) (lf 51133398278219)) (lf 141304224522429) (lf 136352529055816)) (node (node (lf 1466419) (lf 1135030259721961544) (lf 1466419) (lf 1466419)) (node (lf 1876069) (lf 1044949469739221040) (lf 1876069) (lf 1876069)) (lf 3490065) (lf 100065222246416))))))
set_option maxRecDepth 524288 in
private def p20857 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x186a63ec49d05f931962058cf88ddb0e8468346eb81020792374c49f03cd1b9e32586a48dcb02f427782128aef1b242bb46df851a32ea36ec28f19b10f562e783d48db7005c63e46d9880e3262130c28b04c11b4e2a88ca28d9b0a6466746bf8036332a358c46d197d1a8e14d86b08d2f0a9465846798036328209cc5d9027106ee0c081ba8cb705cc63243d7877a0f5a0c7c17f031d06360bf818c85b30a7416c420583060812155c29905550abe14c82ae865f0a7c19742bb85360aea196c29f06590e1e1df838685db0f0c17646198cb6186232cc65b0cb1192e32d864a8c87196c321460d8cb618320a2c6a30289184e35186128c9b1a8c33c45ff8d4617fa305c6a30c15001e32680068bf319342fc45ed8d2e17b22fbc6970bed1a1634b86848d7b1afc35e46778d7e19da31dc6d30c751a2636986888d931b7c36e46478dbe191a31cc6df0c711aae37286aa8be31b942f846878dca1a1a33ac6e50ce9191637286448c7b1b9431e46b98d721b2234ac6b90d2919f6366867c8cdf1b3433746338d9a18ca33dc6db0cf518c636d86308d4f1b6435345e38db2178a33fc6d90cfd168e37685a28dc71b9c2d146af8dd6168a356c6e90b451aae37185a287cf1aac1f346a98d520f9a353c6a707cd187635783e68c371ab41f341458c36051230cc61d0289185e30c81448be3185c0a240078be2001a2f6c5ed000d179e2f380068bc7178c0034385877e0e121b0c3c106c10d8e1e0836286cb0f041b242f187860bc2177c3c305dd0b5e14e82d685b70a7416d4331853e0cc2683c3bd07a90f461de83d087a70ef41e94be982ee2fa2639c3c718e5339e0d58ce699c70a2c6714ca78bae329a668c46d19a132e61528cb8997b13bc65e4caf854a32ba640c2991901325e0158c9699670a946594cad878e32b263ac28f18e9079e14781e683db0a3c0f642ff87960bfa1c7c3c7071d0b9615282e485bf0a9416f42dd854a0b7217cc3cb05f10bde1e582f685fb0f2c17e4237851a08da11dc28d047508f6146823c84d30a2c13442638516098a19fc2a7067d0b1e15182c686e70f241b94235851a08d211cc28d04710b1615182c485830a8c16042c385460b0a170c2a505c10b8e15282e2872f0f1c1cb4393878e0e4a1c8c3c707210e561e3839487c30f141f042c985460b22682c41d030d32261468c889a0703ac680c69d0c131b4c30441e98336067c21b81e8806b0794041807d006933fe00d82ac8c4f1b4c313468d8d461a32320c6d30c8133f624f84ca84c306fc1304cfb81fe04ba67cc4f9055a199436542c9806210f41644cf78106020400a42ad85320ab25f4c3bd0bae0f525d0cba117d204545c84cf5851e01f463a46158cb618521ecc3bd07b133ce24d849907f933c634e86d18da61b42677c069026d33b614c801b018e33241564ceb81fa019c0974ce98bb6122c2c5426585160992673c029006918be326862e99cb00a40cf443b887610dc2e042038306080a671c55504c93386470826f13ad328e2ed8ca288630a8c21882c484cf0a2c1334cdf851615541334cdd8b8a13d42ba4cdb82f201a404f41eb851e07aa228c40508a106e60c0803f037133660f38cd7894e128c1fe41bd830200fc0de4cd5943a28ac1cd8a2299a700646674cd1830201140de4ccf88120aba314c40908ce0a640c0803f003206f431482ae8ccb1a5c332441f883e061a666c41d0a15180634b860099970a6408b8c811942332633386038c9a180a2b0c3f107e61582663c5cb05253316203856d0905330e65a85d90b81330615183cb07920b2265fc045037518d636c8634997b02f419f4cbb802a319c10482389973012416f4cb78792038c00a80fb02c5183e36f860e996b15442a783fc996701241704cb188f20b742ab83fc875f154c1d7858e85f70f2c04282fa995f01241714cad8aae0cdc1c94cab850e1642654c6570d431a8c3504ca782ee0a5a652c54d01f20952651c4990b8104e6282858c826f04dc0a3813899270f9c64984829943086c05180c8993f01341fa83f10392040c00a4c9d8bb6162264dc6870dca181264cc56b0905325e1f783e9058932561f38c938d661b643534c9188ca1202647c467090132362418c8b8cc21ad636686b4990f15b427d4629990e18a2644c52701ca08e2336c66d190f1b6432e4c85895a0c8a641c11700bd3206205801b055d31fe05280c898fb045c0304c7b81ae144c077853518f3182c35186d498ef12742674c75893e07aa639c553072531be1528c6e89a731b406644cd899a16a42694c7188ca120a637c47d00a20b82636c0af015a058a17dc4a905f531ae14781e88b270f2c25482fe8b2316442d285928c4b0f2c17d45f38be61892334c6d90cd917962f286688d071b6431445eb8bd61a0a358c427057517a62f486b085630a8420f82b08ce717bc31646218db61882208c2a108220ac20f2c28f03c917be2f786728c3f1b6430f4c6985420ac22fec69f0d7e17f2071c0df01c60052633c0e101ba0052632c06f03e20242631c033002912d625c84b5188131860a481510269317e60e8c13043230ea0a5c14b02a604d23a0c23104891bce379874103e21bea62ccc5918b631764f48313100d316e1868305141131665118817061e27aa379c1f303f61bca39dc73b03e61e223f4c1f303f61fa262bc1770525) (ReplayFast.packedGroup 6 0x136e26d854b040923a60188d28919723a46e288ca95ab36042274ab780460632342c0411c5118de342863694a732545294aaf8aa60e3a538c47d05c529a61ed831e8903119416c8a69190a1202534c04100b52996080839694bf1194529c4b109010b66020846505b11886118819e8bcf18842f345ed808211942f64a438c06031a319c5271b7d188e0c681fd0c66188a4c0c6650a6125be36785348907119c24146658cb21b5a021c667055d007e0bf8043003e001a2f9c5f30ccd03263328c80817b38b46f680bd03622c7205ec28b051a083410783f7051e003c0e48ded15e211fc7168e2b151a16d42df85ad017a290c5378a6503aa06cc2c58a7114d22a04265856d03be12cc4b740bd85160a34106820f07ee0a3c00781c9014237b4578847f1c5a297c05e8a8d0b6a16b40648a53155e07542c58b21168a2b52064c47f151a16d42d6828f130207542c580c915b62cac55b8b4583be08742b6892c930306c452640c988fe16d42d6858b019206c458040c980360a2c10e856d190e2604365826f01912bc65a28af116312d160ec8a4d15e306c46f64a5f94be102c2038a5303b22d1252fc28b051a2bc42048e0114be07645c14e2f855e322c2404249851a150c1244e2d85160a347004c8789ae321a578c1ff15e138ae145828d1b35349669280ee8db3119c36c4e2986fe0b6a713c05f073e31c2712c3f703912a367128a8c8c3b11b430e8cd09c4b06ac6f44e2398f203aa5a4c3f70a15090e146824295e30a2c1468b491c022bc2710c03f00b5387e04c83db0651387632e82ac9c3712c44f54e1985160a3c70bc47d00a20722300c4670d4d032630080c89c2b06a40c34e138fc607cc40b4e1186fe236a707c3c300ee0512642c2e7010e3212706c473195d01ae01b800900d5382e1b38e0980560b1a703c04508da0b6a05ec28b051a02f427782149c0b1ad4241492b83e224aa701c4b309013806272820e9bdf09bc4c04a8d9bde06c45464dff849e26026fec03f00bd37ee23381bc9bf30b3421384509bef1374055832e9beb24840f9898a9be7158c08782888487090c6f8c5ad051a16ec12085449bdf0a341208a8c9bdb0a2c146820f1bd70fb40c34de9851a0a3c0cdc029033531f618d8c7c9bcf152c355497984f609c44bc4de584e2036c28b8201045a331c6f1c63d0c9d3786456898d04ee25e26efc3f3058a0cf619e837289db177c22c84ca89d313b42744ddd8a2a08041154ddb89ea30ea6c4c01519ee362220dc41b18d137662f0817d063a0f826ebc5010a12335a6eacc6b03d6070c0ca83fc9ac701dc6b14dd38b4e16dc2654dd18a26035c1b24dcf8216157c1c94dcd82e20c3c6b44dcb80f201ec00a4d1b9a360a5a66fc28319bd08be28b80db045d372606b851306c51b8e32386e29b8f0e6c50f48e9861a0c0c4744dc5861223426e1c0d50a2a08ba6e0c54b09261aaa6dfc0e506e536f60b880ee9b77144c29840bb81aa36c205bc0bb016e058a6dcc33306f936de43e83a1106936d606a80d7136d36ce00480389b63173c6a5c1711a9536be0b78dad84f6331a6d5c28b01fe058a6d4c0ff04cd369e254808505f9364606d8d90824f049c6364ca18c8e1942308ca29061a27b2230c0ff19c5117e22f83e908c1059e65083d8811303d40b38611023a02246d2cda50c2d18463088da58c1203a26c9c4a91b25368e09f80e88c0f03ac12a86470c0d368651283a111c1367e33b869e9b3b08046524d9b816208326ccccf703d5365e15382a507213656248806c9b2702140f54d918a2e08b26c7c00b0199363636f83fc9b1704140b14d89838231aa6c3c189036e079a6c2c19103ce07942db81590475332e0428cca9b0717e43334d818bd2197a6b3c48b1acd35fe3048653052d35f6017836d08720b1a6bdc48b099d344e0bb8d129af3042c1324d778c26195a6bac1b5099934ae2ee8d2a9ae706ac0f24d7181f603f46314d5581ea35526b7c0fb01fa00526aac2771aa935b606a80ee9ad703ec06581329ad30f6468080f08d6f17e435b4d678aaa163a6b2c51f0b81358e24b82ec89d313a42e04d5981fe35626b0c5ef0c35357e00c805e9abb00ac01b4d5b84fa172c14a43d7874217241eb4d59837e34c669885b104cd355e07a8d558a96095a6a9c1770bae0f626a8c6c90ca1353e2208cfc9a47064411d815918e90506356868906c901b603681411a4535360ba8d4b87b2352668080ee9a8f0a4c6a2cd0b01dd350e633823a9a8301dc1774d3f8abe0e5a69ec48907f934ee03280149a730ccc1cb4d37856a145c06d83649a6b1564081820b04d11b8624a81f30dc134ce03e8d31837e31aa370cd210d8612f230ac6150dc134be07c854d04ad34b603e8cda833b00a40ce4d2b82f60ed41f04d29887a0b1a1c3c0f7073e15241c34d278216157c1ca4d258c1a1a4a691c257036e31aa690c1691a39345e68b8d1f8cae1a841ec4d1d8baa0a5268dc5ff0cad346603e8c6a9a2f175c14a4d1580fa333a689c5d7052a32a41eb4d118d7a12fa62bc5d718ad343e2a983949a1b124c15a82ee8d8719643614d0b8c16195a684c6a10d81336603e81bf199f127c6354ccb895231aa65fc5eb0cc532ee32b86a117d118be332861a8c3b18bc30e4cb18826061a651cbe3178e2f543148b88994317c434c4c99804a009c0b145ed8bda)) (q (ReplayFast.packedGroup 6 0xf8c13b864b000a00640038405055e197433f837f066202a419680d9014219a402082d70cc61a5435c86670bf20eec64284f70ad20334087805907460c2c038817502cd00161e283c916762e0c002414187920f2c214842715260b2459c400596960d1c59f80070082100c1bf84d7053a0eec340832d0662001406c86c70d0a19c42f786b90c3613dc2118425084e15942b481408d8f11942368b47039e2ac2340c6810cfe19bc36282db09ee11942b78b4703ae2c8a349c1ad0d2300a401c467987920f2c55182c916b102ce1e483c70165192e13b800716f6192c1ab8b4108060abc32f85e90cce17e4719852916be2d040208635078a0f2c33c8b6b0642021c02d4679878a0f2c168844d13c60c244f4464b80320d5c5a0463587920f2c2148427153a0b245a943a5803a0f241e582c28697342425e4277800e0d6453f8a79008209dc54283a5069629d42028019055e199c2fc805f0236136e0eb8a72874b29fc02a814f02ae04c453e837f0b66055c1e381d7039e29cc133811b118209b445a42778082001c2008465074a29f41a58a7500320abc32e86670cc219a42fc86b504ee0b6a1d2c465000e1a1433486b308ca10041c2ce0314d50aa627280b18162084a13bc0411c4d080e0d88186825737f46c186cc800f001c1e283c906fa14fc58b40c586fe0312063c3c7079632e2062c3c713cd01ce011842b0575007e04c8320800f001c5a1801f069e2ddc1a18b7100ea2db41e383cb19722d8c1bf807280eb16f42d583c50796380418f4073878e0f2c50383c514360c0c4f3401f800e2d0c7168b5514b60f240a78157078e0f2c1a7834306ae2ddc5b88a830262045c00f8b6306fe239c47782b51199007e1e383cb05ba0fac63440079702102c00380190036296c541834716e2135c58b801f03b207542948b7f166607342b68abf09ee119c70286c6803f06c412540079702102c15786630d72007c26b8073014a031427b84f9043a2ccc03a85cb000d01d65c08b770ad6075c5bf4007855e197433f832f0cce0a641cc8b330ac601d406b83c5078e0ee40968a5b018e0f141e58a0913d20ad45aa8e37000e01045b140c782e2352468340c580ea2e0400f84d708160abc32e867f00e6029419780bf06560aa41e2851306b60e6406284f50182031c0b885cf1a0e04466788534818f289c1db88dc818b0f1426b840b055e198c35c86670c06022e1e38c7f09f6043c06240739702007c26b807308160abc33186b91506031c27d808b0749031e0638a831702007c03984f506a62ddc1bf8c8d16c5031e5c0801f09ae01cc20582af0cc61ae427b812b01170dfc2b580c716c5007e0398b8108160abc33186b90cba18d4333807507920eec1e38b71054e32f457d801f068e2a0a00fc4d90c06102c14c821b0cf2028c27d84f902ca03dc26d820504060e7c1c2827701aa1a4434986410c9618646e1801f1aad01ce5c0840b055e198c35c86670c06197431a829900ea0f241e3808b16e20a9c65e8afb030613641a08b77068e2a0c10d8679014613e40b28111040601cc1d084fa80e70f141e483bb078e0f2c51b8a3101b637240398e318d12185a045cb8108160abc32e867f09ae0cc40528a8301160e961a98b7682572ddc1a98a82811701d45c0840b055e198c26b865d0cfe0cb419880a5150602a4050800301ae1a5433385f907760334076810f0c0a0e941d185690ade05c46a58b330be204ac52d808b00b1001e1e483cb05920b0c54f801d02fe001a660c02b198138b61e483cb1641290e1bf89e692cb0f241e383cb05be0b7400783f7067d183e521866687a707cc4b242e584d20a2212cc3c70796014423e82e48243139410940c7968a2dfa062c563077101d603a85631c5a0f141e383b9021e0d4c1a7834106a22a0c5a18b711702006c64080a5018901d67188e2d0b6616ac43e807506a2162a03ac3c510ee38b443e83b7106a05ac1e3887501ee38c403a8b7f073209ac2c28b8106a60d3c1e98a8316861a6434d801b018e1b34322860f043619740908afb194a1a0c4308dfb04b22afa03ac5bd0b560f1418084c900ea21dc184887880eb0f2c438407380e601d42f14e3f8da214d2718ce3106a638b2718c87d150638b42c0858717022ccc10e80c7970238b4063834f1685031e1e483c70036102c64086670cc6180c35c80c709f6028405284d5067e2dc2716ce311c5938f636485729c77075c2c44e3987920f1c6434e3787920f1c1e582c105860fc400482e49c6338c45bb83c5078e20d443b839d10e938d62d9815d0b5616e40eb80cd0b1202c420e85051c2a08f41224e31850e38c2719c3c507920df2718ce310b6616ac1ac858c9c632ccc5bb814f02ae2a0c0998119106938b65bb83c51c5a21dc717c39b10f938b61e388749c5304d40ec858e991b0f1c1e58cb905ba0b7c5a28a5b08c60fc40048b7f19822d5414d8409191a334a664c3c9078e28441cd8a18818b33240624e018996105e20b8c689bdb0a1c2c74d119a220a5a6e2cd09097d1b8e2a686e31b39344668886549b7f05dc2eb8549073609ec6d68d510ae9351616083e918d102ce059833e9a5302c40664c95883206c45274c87854e32f220cc419030d32161e283c9170714a41be4b45878e0f2c595c47305b92c8601582c295e3035c2e88d45052d2b6e23284091c5d) (q (ReplayFast.packedGroup 6 0x2a740a0829b037a0f1c1e58a9905762a5c12c8a8903020b745a2846314a62a8215dc3c707960ba41bf8a06855305042208343152610140cf82cd06862a4c1e483c7054e32f454583c5068a2a8c10d84d9170633e213bc1b10071067e00d8004828338b454a814107d206ac0c34141833e09dc1548140833f330454a802902ba16e40ff82bb047206ac0cf42a999820aa2192c1ab1a090bae136886484ef0f241e58276859314fc71941bd884e10a40de842105770f241e582c10d262a52154ca95035a00a4310427795ea0b2454541bd8852109c0a0c3c907962c341648a8e800b0084003800503b22a142de85b30b56055c0ea81cd14e629ac265826709662754136899680430d4c01040d98b7a16ac1e283cb09960c7a002c021000a0d4c52240b3830210043004021800a16cc2d58021028202cc2c781d5050e38d452740b38282008400280070b7a16cc0b085ab078a055c1e380b304ee0bac0ea81cd099631ac13380d9037a10741548e1505762de45508ae3166a2b0457e81df049e24e41cd893a8577055c2d9826702c216f463582bb15be2bdc5978abb153a12cc12781df12790aee0b085bd18d60f141e3857115a62a4415d8aac85d7001c2de81610b560f141e38a5714ba15ac2b88a6114a210740e58e1518d629242658a4b148e0aee0ef84b312c60e6c4b34277949e075406c8359037b2e145bd8571166d036606c856b0ade29740ea8b3481b3295c5bc856d03aa2cba059c1410042001400385bd0b6616ac0ab84cb057603640598a5716f207540e684b3165e099c4f0826d135103662de8161078e28ec2598a5d039a31ac1e940b385760f241e382770966297406c81d5039a031c59a8ac116ca06f40c0829d054e32f41a680b315fa2d1c26a824f080a187216bc0eb05ab342c14942bb878e0f2c5258ae315be07540e6840115a62a9c15d8cb915b10aee2338c71008a1acc341866919a20b6c127837f159238e456e4277878a0f1c66a41bd96ca0dfc5b9414194fe00845428005148a001c2de85b30b560f141e381d50b1e29ac26584b319a9008600281d9192900160028b45000a096400381bd080200842118a670302119c0a0834106a20d3c53e8a8714ea0a7c17541418042001412c8a67037a001c53f8467084610040a08a87068a0d5453e8a75053e334c33086b5070905062338181057615ac53a834314fa0a7c16a4021837a00141a98357000e100412c8c8500422aec5588299068e2ae466986630cbe1ae42f4827709ae050213bc259000e2b1468281a31bf238dc55941418ad613da010c18106ae001c2008259068e050419282d7167e0a7c13b86b300422b5a16bc00706ae0d1c0a0832508020b5c26a835916ea13743148aff049a02c2192c0070852109c1ac867885af0a64233818105ad050623381810802050414c82bb0c6a2dbc175c4d705af18bc669414188ce06042008b3f02822d0414f856b05ab135c64942bb85321b646458cd2837b001c54281bd080a0aea0dec007000a2a144b28b7304b22b0416a80d9078e0f2c16e846306ae2d1c00c8e1d030206f206cc3c9079610a421380d8837b0a7c34186a7037a137426b824d15fa0aa45c242d59c6e2d5c16682bb86ae2d1a15cc6670bf2388213bc4670d061a9c6fd84dd09ae093457982a9169500865a38ab108ce380a002c00506a60082102c587077102ae055820482270ba403940a7880a029a06ccb5705922a82053c2ad059a0b447168b4e814305dc2eb8cbb052d01666c182ac8043001453c80a70042028453a8019000e101416682ad0cbe17a433186b90cce17e40208423078a0f1c1e5835106822a1c53e84d7190a113427b84ad0ac60c941dc8087021e0162050c0750043001c53d82e9059e0f2c4f14005800e09dc0028a7f14f2028401080a79c5a29da010ca8714fe29d42018019055e1974334804100aa053c0ab813100420b6c2328a8508d611a41f283e305ae0a741e483c7059a0bac06c89f308060064157865d0572029c2f140d986560d6a053c0d90806006415786630d2a1ae41e483bb078e29f41538cbd14da029c089851309ee15bc26d411386c61a3c34486190d5a044c1e783a28043108c2018019055e198c35c86670bf219742f28041053a0f241dd83c706fe0e0453e82a7197a29b40c184d9065a14ac29686a708d20b54357868d084a0d841b182cd00420aea212c3c507920f2c517839d11c9108e1e483cb0852109c53182c914ed0cb626c84f7073e017a054c8e1073a2892050c3c9078e0f2c1a18a7d06fe028453b8a11140e0ad44f340a187920f2c6a2400586ae192c13b80070b6616ac1a380050532101400c80a101522d745b384d7055e197419686a703022ad40e7858916ca15ac3c6432d87920f2c2148427152e0b245a640a98032001c20280a900321a1433682ae8153001c2028347078a0f2471682af16a2197c2f4837d065a14a454d8df9034a2b72050c64b04ee001400c8007080a0d1c05082af0cba38b45a882cd0152008c1968a9a81530d1c7168b510bca2d742328b7316ea16cc2d583c70d460b540eb858d165a15bc4fc40a184ee02845b3864b000a001c1f180a8865b16ac1e283c90b72059e1be86930a8902a600c8405055e198c35c83c507922e0c27b856b0ade2d940eb8b26814309dc232846d01422e140e78ac48143) (ReplayFast.packedGroup 6 0x39426a84ef06e531f632c8dae98f30c0c15a83d91b3e350249dc5b10b52130449d4aa782d209e4149446388c62a9a638c3f307ee12aa30ac0c104f2185252ec0d7168518560b282930ca6195c304861314b9047e08f861519b92c5e06a8515162d31560608224989f035429b4c4d8a2a1a6a4c0c159013d1a6e6d784f5130105ae2e2816b0d35312e1fc84aa989334046834c478a02162234dc27f0d35297652e80ea8d370e8427a869b1a0d30e66e5816288b70b14319442d885a116a1c0c4a507012ed60b6867697632ec42598bae97070cdc2b24b8198f20f4a5bfc4db18c51c466eb87108b2f165c54e453782de14da5bbc6d10a2e13cc6dd496f888a017229bc0c104f20b5a277c2a709de0ff228bc51701b616c42db86890c8214da2cbc5130d0e25ba29bc3631b220cac0ff84f08a6714dc2cb853296eb144c29a4b7195f613325b6c27b11691a6e34e869b0da21b24298859d19b92dae1cb815106e52d9606a8dbc926b25ac4b8892d13e624d25b1c0d714612d5e50689bf142e238450f83c300ee035428b88c102ca03dc718492786ea249a5aac867060621c25a7c0d512652d362a58252968f1b443648ab389ea2aca2e4c5c91a952d0e13e8a3a8aef17146d7827b09ea15da599cc37185a0b34613446388c6312c1678c46965f14243884621901e1ffc40d88030786188258bce230a612bee24e83208dc725344ac8937126225441e185c50a2a1b8a57ac9530616253256bc32109992b262e783d88c4314542e284f51bce1882560c0e504792afe1a08396956f0c3425d46b18ba61ac2559c5730b3a14c225dc44509752a461868a908d1f03542e680bb1b7a12e430586d500b91a2e06a8a848cef035c54e860d993603ba1eac3a104fa1e3209ec0d5056a145c1b2868b0d1e19dc30683d5027a03ba553c46318912a7606b8a9c9543054411e4a9f81aa15aa34fc44502ee1a7a54ec2b50a260d9254dc5d307b12a662e983d0952f0ea41ca4a9584f222d2549c14305dd2a46222869e951f0c0c45a4a8b98da039a544c5bf0b7a16dc11e825f02c51a7e2e9869f07b12a162eb8d4a85ab05bc060827905aa03b253fc09300660fbc1f583e90b7e16f42db84ab034229fc6318c6704722a0e05c816294ff01fc53f45778aee194253fc04700920f9450882f894f3175c5184a7784f21e32539c0ef18f214c2535c0e50475299e00580368bfb05d41ec85fd011d298e2158ab694bf02e412d40f182d209f466340e9818203a2076c0f1027603b252ec13f023d296e27a80c1176911462288d810555294e1be834106e5292e0818c6294931744523c0d5146128ee2e88a30896b12d461c84b3186d28de44182b5110128c60b78d46945f009c1b949398ba205bc49c47118b6216a438849c781ae03544e34a11805e0db4163425b84b6084a4fcc98b134e215c4f089a093e705c428a80d50b9e0f6434e86090c821b442b580eb043614c24f3c5c509ea14c24f0c16f06061dca4b2c029004e08f24b1c5cf02e20f622f9c5f3055124f606a8d4a92770f6c2c449399b86378c14940618b9e0182477c2931c7e194a473c16f0ee523960bb8060919b340c1ec48c1856a0d9245bc13f023922d60bb87728f1b2fa46548c568ee7175c68f8c568e230ec42c44111816e0cfa030c11107b1017628a853480030184000805c886300ac21846e184ca02d463144bb8b9a145425d85350da21aea36fc07d03c91a7e34f86bd09751b6627a8c228d9b002401b46c782f204ba358c0d71a951ab601582c48d472b5415646218d9e14c2118c3ed07d208c4310800b04290e1618883848d2b335c6ea469382e235a2342c3fb0dbd1a0600d82ae8cf305b46b646718baa1b82336c30f1a990aa620282a88c97102463846358802297a314c2811ab10f561828d0c832f0ef41ea40e181c2065a19ec51f067918760b48d5a87af05ac1eb461b8532334a30cc1810d61008605f80208c0301fc63e403d807a2a7a2f7c14702a6027a0ddc03f08ce06ea2b8c02b007110be216842f0b8115a61d685688ad7145411645698666159608083928a5b16dc2d884f119e514ae1fa83ef08b513760a881490261136e00580df1bbd135621a82c4805b00b40b144a1894220541838a0889430c3c181880e88d711ac187830d102d11ae40a83111445065e0cb823a80f705e403d816288d306c401d446388c60b341658c5488c7313c1688c4c884b06d465842439a0a061c2098242884713a410943e5879601fc0b143d382de03aa1e7c71107f90e8e0b4817302de1eba1c5c26d04de22da1c2c0710cae17fc048438189420ff21b0c04f07160b8a1a6c5a90b6216221a1c3c71b150cb60be831d013d0c962e78dba85bf2d9c12c8ac485530b3467f419f87920f1c1ce8a10818b0f2446c408b89ca142a00fc3c50796007a03ac325007b1104002814100ea2a4c1668441033e101415686630d72199c30182a9153600f454e835115460314550808b043a075c548408b89ae0f1404540c585522a6c0a0807515260b34220819f080a0ab432e803d153a0d4455184d7018a2a5c14d81bd057711943b986a6818b050414d81bd04b22d1454480b3154100f60a0807515260b34220819f080a0ab433385f905522a6c1e383cb018a2a5c16f8cb9007a320c5234075888201d41548a9b06aa2a8c26b8403069e)))) (q (q (ReplayFast.packedGroup 6 0xc0c44348999386313451a48879bb602ec4e6468b9a0626844ba83030175184668486110d16272a25ac0fd1c0616c4067815102b2260418084b51b62340c3d18e2304d609b40ed86e113b512d65428d08824f16dc5a740fd9c0612d44c08159107203f44fc8c4b1ae231c40bc80330b7e16f42db8887036206ac1ed8131024e360c11b8cdc910f0f6c63044b59c0620e407e89f9189635c40bc85bf0b7a058c04a84b48ed316c42d483b51bd903f607e831f09691cee0f98daf12e103f6443883901f6033c03f8cdb06021da46d88d7681f705e42df83e501fa03ec39d8c628ed320e403f8cdb060205e42df85b71a12174c6a580cf01aa0f9407e80fb18c62d3c3b44839913221e44568899107209ac6a688b89073380c4568899107228a42db8a3b169e0dd44e34839945227e46258491019e05440ac8981060223e44378839109633c44408ca51bf60f0c03b8657028a193407a8d631a8221941698a3701c62ec60e2805291f323e46a6897f84d628ea479c0f502ca03041e188f291f322e451d48f380ee369244cc887115a380c4fc88f91a9a09ac61081f30b9a23cc0be85b7036206ac25a80951ada2ec451880cf01aa08ec48e80c1113123e64bf8c211c0622b44fc8c4b02fa16fc2d885bd11f20a240e584b5012a292c134816303fe17346528dfb03e6194c31d8de310ae213c27a82209497041c5254de3819e28c2370c1c50dc1375646589989a9b16c42d483b10b1d30866ea8e03115a27e4479817d036212d45d880951ad927e60be807f0632027a47cc425036230842598c1e9197175416a48bd8baa0a4a456c5b71c6e22b445e88f910f217442d885a91166239c3c68301073236346a685890a020e0446582d513f122ce4598d0291f316dc71b88ad117a16c42d4826b11f133c642b8279107122f645c88bd1bc61e5245eca3b019e035445e8b4f836238c2456ce370b9a2d3c3ca8d5902ee111418683d90d4a19647028cf104d622b2702c17712fe37ea5a7ce371c7e33c41358b4f096922ce16a88b293f727ec11c4b4f8b6e0c0470281b1035608ec5a74e41809a356a71fce3f096b10940d884b49c7f38dc2db8301036206ac1be8a6b12fe2d3e51d88e703e62d3a71bcd09111a23d471ac9990bae0b52718c1ab0475389e2e982d49c470c0470a88b50f29387651583d511bd38562df85bd013a058c702c0cf1475380e04c8d8d00ca01a421281b1035606140ea81cd18c631a470281031c0538162d882671c0712d44628c1d17822f2c60c8c1f03be0b444a44e018172318a6fdc5d1052532be50882f9074e32ba6c6c2a31b1937e64718271117d36866d08a2c9bc720e41ea888e845303541144ddf8026084a6ebc1f312ad37564cc888d018223d26cfc1f312d5364619c839699e316c42d488f999e2162a45ec9cd117a0f544e448b991f222e26c6c2a51896362e03f82f892ff07cc4bf48ef8ba223ba6c1cd29050202c26c0c30d1aef07cc4a94d6d8b7e16f426948b9917209f44d44d5b88ee0722160c435058122366ad888c91ab0fa446a4d6987620f82497c1f3125d20fe0f9883e982f085c60b4c2398462e9c10d8c109ab707cc4264d5983e6210a652c16902de20e40f9883290af215c0f9883c935f16dc4d74c8b90f2221e0f988448f2b1e5444349af86e6322c15383808f2b07cc424478f81ae03544d740e181c21a12394c0e11b191926430885b10ea21cc65285170c91165e2e885970e521e3c52e87949aaf355c4cc87ad0b9618526abc5d10c2a1d4c52e875a93bb0ff41048d3a918f09b413c827b118d25f61be88c38b6e0dcc64582a719e50e2e1c589dd118609fc4be4cbb81ae14da62bc24513f706a411e49a586fa16dc645818519e5251e4a389fa91a323440f9889c91e327ac0f98942824709e45538d77024523ae2eb81770ee609e445388d311e231e4475498d83e6252a216c40d085923d645381f311ed22ce45988f492ef07cc49148f38b7e16c42de85a9085e10b446ac3eb095522ce0f988a291630c0c3ba48ad8f1a315c1cc8653069a1b4465d48ab82ee22d41ec869d0d4a1a2432c88d51b5a0f5445588b3116234dc45648d591aa25dc4c689a51a6e268a46ac17704f2351447688d518f223ca6a6c50906991b6613d86d8823b05a413c8aa71aee04726a4c8b51a9235341ea88971a8222c26a6c92d1a82268a6a4c2791a8a09ec6a088ec867716c42db83fb09e20cec00a4d4787f608424bfc8f9112e09f4496489b84f209b444d48c5918a22e4137897e918b09e413688c498970fd462548f991f207cc6a2c27904f622a247cc27904f623e221dc5bf0b6216f42d4843a9a1b11d41704d09947a07cc4b4494783e6251a681c9a703e624a2272c4e5199934062d885a919f333a4678c3510b1d2a4e28982b515260d9221dc43b034133761ba80e699af004c69a8cf2835b09140d6863301ca13bc11e4c3982fa126c24e85b7065a17bc0ac80790d5a0dcc153849d0b7e16f42db8cf301c6136c61c4cd582f217bc0984cd386a20d042964cd18766376265ec3b11bb132ee2798532930305244c04b17818205942e284f5162d047e2a4839f01ee047a64dc39b1325324e01380e68b2f165c3c24337874e0cdc6e74c8d8786379a434c30910d1322e19a837299130c0c5054b83875a2e0a642c39906b5320e2db80e11912) (ReplayFast.packedGroup 6 0x32f41cc84c3065a01e425d44c3893a126c24c803309aa049c0d6839900ca12ee25585970882133423f8d570e6215dc39144379bb20c740938437065a01e43c584ab99a633cc1048c62886f12646ec849b00660c74093835106821e2c4ee852c83a703f41ba81d2885b16c42db8b6a86c712742db8b7f19e5074e1b180fb01fa074c18e8d750f1e376465e831d024e10840ec8cd319e60cb46e5820b1476231c6f044218f022d0c393436381f603f40e9831d1bb232f46ba849d06a209140eb85d102de0d8c33b899105aa23621b1c5d106c60b5436c88ec86c722bc4ce8a5d1345098e04984b51a75074e07e837501f603f418e81271bb212741d3835103a61dfc4da894b11a627c43c789f513ee33cc0b283c300ee145c07b861683a703ec07e8dd9074e12745ab895681fb03ec07e8033093a135424c849b030a0df40d6c5b7035a320a093c4570912133207ec0fd10ce03f443b80fb01fa21ec019849d09aa173c0bb8b5507b21a74368812703a613342448c6904c5074e43d849d16aa00cc26a80990982074c680834984d622d20e9c5cf093a2d540bb83d90d3a1b4434c8675024e16c42488db7036206144558c69116a3524461826b02a2076c6378d39077230fc1668c28824f110402e885a81fb03ec07e8489098200cc24e84d503a6049a131c2451665074e0ec80fd83a600cc07d849d09aa16c407e826300220fbc00983fb06921334180836304d6076c6ad821104ca05444be43498066127426a84c3024d098e07d81d301fa00cc24e84d504c61334180818506c609ac1a4436391ce28ec06780d501ae230c4e243498ba200cc24e84d50b62076c4d28d01019e054444386e1071628ea0e9c1d301f5098e2618d7483a703f40e9826309990bae1668ba884c703f4019849d09aa06144cc8301144a127424885d711d6221c46141d38066127426a84c308ae049e4c0897c81fb02646ba40fb8066124407d847f08de03f40e9817900d2049c13184d5189623546b88437111a1e542e782eb10de212c4408177151e31e41358883026a04bc1a4863285d722343ca8d5909561a7a131c0fd03a6223403489f90f2a173c1de807f19b60bcc180812702f216fc2d8849104c61c5c45a8d7102ee09ac1f283d9019e0394633869d0d32220c02986890a260d8c37086ab065621941cb854d1109098e0e9807f19b60c0407e806913f21e5444680fb08fe124434f8d58824f074c034817901fa03ec237847f04c6312c46a8d71086e22342488795024e0ef42e7886f10be220428a830302ee2a3c1ec826b0d3a1a6409a86d10d5614c42b383b7111d098e07e81d300d203ec23f85b1092201fc4fc8cdb0f2a0c0442b812703ae073c45a8da905d5074e07d84bb084212ec07d81d913f2074c07d8033087603f421685b1111a35641228857088a2f140eb81cf183e098c5e781df113512ee07e80fb08fe12443ca888d02ee21e45488d58895712ac434886c89570c34182887e824f1e546ac888d156e20fa07ec0fb08de049c0be80fd00d227e462588d51ae210de24783b5050e04d207ec0fb024e03f4210c1b108de16c42db843702fa00cc2db831913f210846c6806514fe1a141c0425b8b7e16f42db823d02c612d412d443798e212ac21b81d7039e2d3c11b815101ba099c109442182fa11bc2d484a500fe0c644fc8d8d07c2019465788ac81fb049c07d81d913f203f40e9c0fb08de12ac210803309aa10ec04381a30b6209140eb81cf04c623145e08bcb1836077c011862281fb03f407d842d0b6209140eb81cf04c6074c60f844511a2232c6fa41d383e6226c4bb40fd824e03ec0ec89f90b62074c4e581d7039e035413180fc83a7375447a41278976074c0bc80690c221a3c2e8812702a205644c080e5110e28e468185131c2a1a6c1358a3f076e04d2347c5b7147a175c45c46118976074c07d85b103ae073c6d486110ba21a3c68189c913b603541368a3a8d1f01a40bc85bf02e2221c3478c4b1ae204bc09a80bf07323124076468f82f201fc1f28cdb1ae20c043ac89f30ecd074e34784bb01f616dc2e8883911661cec0e988c51476033c5a741d38b6e0a0c0e988b9910e2d3a39dc5b103ae073c39d826384ce098c52580b91a8d22b62df85bd0b6e08f47008162907312ec34785d11c3a22ca39dc8df13aa26f41378a4883a716c4032809903a6363466f8e0104c51a3e25d88f71c6a28f225dc0fb085a11fc24881b110721cec456848d0d1e251c2228d81186e12ec1be831f05ea03944d748ad836203ec21688390e7611bc34789471a06367c22284f50d16310a347c5cd00d203ec23f84910b6e05c4548868f110e2d3c497473b80d22664684898d0ba60c3439d8693050e02fc1db8136910f033c4c083011a951cee2e98171061a0f6435286590e7520e607d8491110e173423f88b302ee20e2443c9991a12389c47a4839952223c225dc947097607cc499468b882a123a25ac5bf0b7a02d454140fd933223dc4b689df11e628ca07dc0fd10f203f4701883902f216fc2de85a901f627e46258d71145212d40b1809507660f8225ac0cf12fe0ecc63040fb81fa20e40bc85bf0b7a16dc25a80fb18e2312c0d88b4f1ae2058c04a8611113217443458df5140231344d9468b8ba2221c34548998b6216a414383b70b1d221e6668899110e27246268a3e910f)) (q (ReplayFast.packedGroup 6 0x7c4047884484c707c4419411f83e2211a08ec1f11081034e07d808f0f8a0e8c3e185c5023a1ecc6d684f50ca61b446dd83750f75034621b849b0932019c2db81db018606140e28728818710dc24d849900ce076c0c281c504c60ff2047c11f01f610dc3e88795093a12440b681f10ba222a438e871f1142225c44e807109ea09ec6d783070ca6195c328869b1476182436885ff0c9a1b24287851101a2034c0768533011e0bb455980c3088617b208fc4210656047c08e81f10b8a297416a89268657108408f81f10ba20b54496420786ea253a08fc421023a10dc07d84ab030a1714370832b0512047c37a8cbb06ea1bda08fc165198e194c2e2849b0932081c1fe80c11976047c1ba833710410cae195801307f61bd4066850b14b50cae24e85c509760f0c0b28cc70c9e194c31d832b0a2e13d462a45178b8a12443f783751bce144c3fb432b82ca331c329863b0b8a16c410384f5018232ec111811f06ea07fc6bc8820840f126c24c83fd0da21a241ba87f716ee0cac10387ec89771fd465d8375103912ae07d8421023a1ff42e88cbb06ea2092210c78101f610842e5811d133232ec1ba8822885b207c0f8895c88431dfc418411d81f6145c309859701f610dc24e85170c2615dc2e8852d097605b432481f1084212ac6d788a312b6194c32b80c10c12193408f8961066610b40468da3023910b624882ef05da0acc169842c831f008c0c7461381f610dc24e86130a2d17f62e785fd022a3732309c7e70ee5145e28b88290f7e20ac3fc87d507461b846fd84f50182194c31d82248a2f05dc37085d70526195c350881910360d8c3e844bb83e225aa21bc067086e145c14385b10b520edc2c68359026d10de37180fb086e12ec30986770ba207c416a88a48dc707ec30943638b8a1bb211cc3b10b19088613c826d0f99019e07d8067025318443db406b83e2213a033c1d50e760d8c035817b0c4204a4371818510121fec03385b703e2256449184f504f636bc329863b044208940ff80bf076604cc0a88c57047120263c087fa900b05bc2e88dfb1036194c3f986d109ea36ec40847fb81f60d8c035873b0c4220642e8881b0fe61a6c289837510211b8e2d881cd1b5118862458768825301ac1b18499093a32cc07d85b1092218840ea81cd1b521e0401b8027004a04a43f581f112b209ec37147eb83e2248a310c73b06c601ac0bd849d01f616f42488037004e00946d588190c421fca255c1f112d612ac4af47d78df207c439f473b83b203ec1b1849d036a2b5a296c1f112510cae6e48dbb065613cc296464980e201bc4ad46178aee20a213fc27f023d048e06081228c2307c442240fd87622cbc07e8cf280d703ec03544ab89ea17140b98dad0cca36ea1b1c73b01f612ac1b1851703b21da228bc5170c4607ec28bc0fb086e205c25d86170c921f5c27a853318fa1b5a255c0fb097612ac33b843700aa174428b44ab81f612ec02a85d1086e192425586108fd31b3c4f344ab874612aa237c46f091d1f9e18581f112991dce0ba81f10ee6351444b83d512591f960ba81f10ee61f946d6826d12811f9648f8271125904a62df85b10b7a04041ca812902c51f1e0bb83d88e771cec24e83cd036a03ec3e347df82ee347c0bb87730fbe1ff413887ee8fc3200c138881a8fbf1dcc6d6826d10091f6e1948c368faf1114261473b81f610dc3e080550e76184e07d8e128a2f07ec0f88517114912ae0f984ab0fae195c060853704f2184c45b47c783b22b5a37ec1f1116a09b449f468f8d1e1bf23e0c7810f051ec61858a0c8f2b07c4453478381f620623c0c1f112ad1dfe0f889708ef30ea42c4474383e22bd2250c4a1100d1cee2fe81d28e4f174447246e18dc209ec13e87c88dc31f6c13c87fc8d3f0c0c54a468f83e21d0a0a3c14707c11a160f887028c9319243ef467783f624aa324c1f30ff517f62e7830f0cda050c2fe462383e2255230bc7eb03e620ba0e9c1fb03a518463f387c70fbe175428bc0c10a6e04fc08e44c3898620221b1c36303f6145a1b1c363104d165e0f888488aef07c44b4456783e2213228bc1f112cd130e0f987e0897712ec3f481f112d912ee3f4882c886f10dc0fd81f30f6112ae3fd8aa70fad10de3e081f11095108621081f11a8a24a2210c7f904f21f521b1c1f30fc908e62db80e10472377c6794263848a16dc6ad8c67040e315a0e9c1f1129102ae26c80aa81fb16c42d48c4681f703ec07e8cd103a603f4034803301f6127426a837d06c601a40bc8033093a135424c8095030a230c0a885bf0b62082c2b4826b03960b740298cb70e1e1c54547870a83a703f407d81d300d200cc24e84d504c60d8e09389811185098e03481790066127426a8095030a230c0678151093a12642df85b10ad20b74105826b0396014c65b8a3b0f15082e09a8353025d074e668837c835b1e1c458878281fb03ec07e81ad04161c3418e812702fa376401984ab03a6130a105c1ad01f603f4105831d024e30e4032870d06c5082e07d80fd035a1c346ec8351074e32f418e812702fa00cc6698cf303a607fc1968dcb0416214c463864883a7098c66941ad81f603f40e9849d0936126401984d5063a049c0d68cbd1bb210dc25d842119a612ac4ee84c380f20cb2210c77901ae108225dc437093a12646ec849b0066135418e8127035a) (q (ReplayFast.packedGroup 6 0x1942198c4d70661023e10085150a961fa431e8645011d05d60ba8ca90e391ef628384ff07f91eee0bc80690269042667984d0820b042408245758aea35446fd47b98216157c13247b58d66323a082c10500290be617b82f90b6e05641b9455b821634fa0a3c5dd0752051c34f45578aae156c1fe47b39bae28a23d8c04f05c519f603f8cda8cd719f433541b9849e077c0dc42db88ca0b6a3d7c18707d206723cac4851a791e0e0288a708f030c6c03e8c75006300c421e82c489cf13ac27385c089bf138426f85c0812307dc0b9830701211dfe24584cc8ee7146c28c83fc897f0a5c0a186530c1212fa3a1c1731afe19e239dc49f0e53122c276471f82e6346c048471d83f610da37ec317093a130e2f084d0897f05b407741758ba605d2189c5a1097d05d60ba831307b10b1e1b8802f058d10e621c85c083a7074c26142c191d207ac25482c08d83005467b802903d51aee24985cd088a12fc35d86c10d121bf2296c52d17751bf63268a928def111429a408b8ca6193c3208645011608b237ac3b70b211bc62d885a509951bbe2d885a50dce132a221c5cd061a110a376c5d1075f05dc1d746e788aa115c65a407580ea001a371c4590dc3177c26846d9912207cc44a411b822e046c5ce452d976e0b345dc44ef8a5a13ba364cb3308ee30ac1658c2e8d8717746b4469f8aa62a5a26dc51f09b51a3e2ab8b828d0b149c535433d81be0cf2230c28508c119de5cc8b97059a2e52332cbe117aa0b345eb4649805628ba310c01b15b5185e0fc81f311f90f860be83e08573006415c82ac815302a450f461381321332308c00b007117f60d386270ca50b7623a82dc8aef15dc62d8c888bdb00ac26a44bd897a07e40f789488b2f0ddc704457798b6288a2b3c1ef12a90a460778d0b0521128625088c88697174c1a58a988a5b07bc0fc89668a2f243c184890c8843108468e451182de2bc2216c42d13d5108636184208a1f029467644fb89ae13ea277c91703e623fa25ec8fb03e6242a25dc44b089228a2255c01b18c90f5e25583d717de0b2c5fc44ab97da2fcc1668bfe8943237c18288d688ef2ccc16882cf1849110e54d84451b8910de2ea8296885b0c244f144218baa12f21ebc2cf05a22faa1d7cd1f194d0cde0bb85d71a2d0cae0bb816f02d220da131c1bf01fe0a0413342218baa28c2103c31f1a5904fe1eb86e71aa9047e0828d90823b1e0440c40fd850e0eba069c0d31b5903ee23a82f305b903462df85bd08ee0724720804b02c5023e2b5808b827e0952035c3ab0b11019e035861100cd01ae3e0806b086e019c0f8849d128625345da820680cf03ec3db806700d610dc3c1808b01f618843f9827b06ea2012045c06b086e019c31080fb103501ae068861101a2030c068843700d612740f88af509161e04045808e81a303ec3db80fb086e01ac24588190ba205bc23f881b01161fcc3f08dad09ea1a6c328859d1c79022e03385b10502073c6d4406b80ce226407d8129011601ac061c1f112a501ae0458437093a1d0c045878100d6023e0b68ac90d4a19643f2408b80d610dc24e80fb1032128440a85d10fbd01ae0338437093a126c24c80fb0b6203fc1408da904ca061463784ef0116299404780d100d6159c342832b01861b62068c7c50f7a1efc3e187b309ea36fa047c437093a03f43a180fd0f02023c0338281030a03fc2d88265011603ec0f880d10db209ec06188e70fad03460338281126a1d14068408f80ce0a0404740fd886e127407d84a101f6019c2d8828101fe099440c81ff102a05c4564869d0c822a7c47380fd04f61bfc068880081fb019c14080fb0dea03443f6408f8a5a047c06880bb03e22472033c2210c22019c110808f086e122c08e80fd03e21c8208ec221023a1fac112c5d105a9047e0f88734823b1e041104067844210dc24e8067023e098c112811d065609cc0f88849151e210a195c1f11079089611080670d0a0892033c421086e0614033826b0442127419581f111462284547889c865710dc110832b030a110c216406780ce10dc047848b093612642d88ce903b6356c0088336885b10b40f88896885b14b424e81f1124a24842fe89e0884308840f884210e420892210c08f044205b4195818508861082112c225086d108621b848b0b5216c4141858f073233a4279849d01f614b42e78d070d3a1b44299844115ad0cae1108437093a03ec30b87b106561bf44cc432b886e03ec3478225811e126c24c85b10506061419b8ce88443023c21b848b01f6088411286ef01f9089611080fb011e10dc24587f30f06089437880fc844b05bc245832b04d603042d885a90ba237ec30a8653073218ec2c484f304490cae2458d4c844303ec21b849d04421efc3d787b90f661a7c3da4221884203ec21b849d085a0cac3ea87d30f9e08844f0432b81f610dc24e8421085a0cac0c28443886e023c24585b10b52174429b8615019e0e641be85890a02230c1518cf2885b1fe43e487f10fea1fbc13789e08843023c21b848b0506353421b808f091616a42d882830b1e0e6407d84210f7e1ebc53b87b2884310dc047848b0b5216c4141858f073233a40c280fb093a126c24c832b0842174430a87d50de21f4c3e780d1060602ec3e544218dea0cde28083fc8657185c3ec842d1332202c13c89e081a719944f3408f81a6) (ReplayFast.packedGroup 6 0x1dac2f842f7875621020c5c74d109e062c130c3ef030d062e08785d11976144c06b816f03ee098432982970316176c3eb848b0996110463d42eb8bb6359a130c6090da203ac10e853083ef05bc2e882a1054e0a4c16b86530cae02fc36886a10a6213cc1ad8399076e0ec45f4872c832f0fec00982110e4a11843ae418b82de174406b851307820d7408782a1054e0df42ee83b1031613cc1ad80bf05ae0f4c2f3826b04da1814304858d0ca6151c2aa82970d5612bc3b7418b8ba205bc06b851314e5043e0c5875b0f5a1c6c3b383fb07de142c00982a1054e1744087816f0e62065c1ad80bf05ae0f4c135826d0c121dc432980ff052e1eec37f81fb03e207dc3d587450e661f5c13181bf04c216bc0f382110e82348a0cbc16f0ece0e641d987a70f1a065c34e86090da203ac10e832483c30bac5d5418b83c2062c1fd83ef07f20fd42ba8719110217144f386cf05ee1c541ba83cf07820f443558de70c290f4624a84970e2e212438742f79102279c36a86a10d9e171415182a5077a05ac380883d0e2615241cd86ab07a2124424b830105ed15d6352818b07f60fbc285827b1b5e194c30485750d361cba2bacdaf0ca61b442e584f51b7615d2352c18b07f60fbc28585cb021d18562a4870883c3062c1fd83ef0a16078438c85cb0c291a6e41e879b0f421e941cd878c83c3062c1fd83ef0a16171427a86a5107e07842898dbb0d361b5436b870f0d1a19646d6813b1182219a0f0c3fb07de0fe41fa8575079e0dd40f087148aeb09ec27a85c505420a8c153869b02de14342ce857507320d6c05f82d7019e0dcc3c246a58b8a1c0c34d85130a2a1cda0f0c27b035a22d20c5c705133217141fd801305460a9c0b787c10eae0ef41ea88570e461a7435286a1107a182432086590eaa331c653854904d609c43a480ff03161d4c31982110e8e098428a8dc30e6a078435747c1933217141fd83ef0a160dd43a5875314ba1c8c44286050c161a1c36a87c10dee21243ac488585420a9c1d9835b06ea02fc441875290af2fa41cd83d50eaa20f439146159b5e194c32b86090d42043c397879b107a1e943d0839b17d1043e00982a1054e043c30a80cd19091e6e15082a710ae0d6c1ba80bf0f36220e06b83d291030fec1f783f907ea0a8c15385130a2a0f3c319870690ff06dc0ff8b4c90bf125c63c483d875a20f2421c2a3054e144c28a88428ed701c4037885e8e130a9415387088ecf0a8c15380d701aa1daa192c5cf05460a9c29883250a2a1daa39ec767088a1d7a39bc2a3054e1cdc319873c85ef0bdc387477785460a9418083091b161dda437c5d70b961e9a436c2a3054a21a618f832900fe0bfa432c493092a217e3c8883f0e7d215e1d9872e909f004c00680110e1921360ab85c0906f147411b47b58c321a0c3da4833906e20ca3cec5cb116a1e5c5b18714831f10ac0c7476b8ed618cc3ce484b876e0a1407f87ba90930a8c152849d062e0bda384c7130ab61c22423c2a3054e035406b88438eca18cc3cb47a990861e942e987a8908717342e787a290830a941538aae907f12a415182a5010a0bfa41ec1011b2d164e04285928243048437280b918e520e62ec84cd1276132a229c3e907e6114c15d482d905a243a41bc27d1bf120ce6fc88c71bdd20c665080f09013202448844d59b2613540f5480b8afa15e42e047dd90161f72417c28119f520b644983d5122920ae18d84cc9053041c5d844c3863a130a413c07f0636027a412c93116ca2112411c5d90a0a1512410cdb305c1207e18189a6903b12742f6480b83e223f2404c1fb0fb920162d284f08ff7364c68687fa900307e40fb88168ffb0fac5a447fb98de079a3fcc4fd0a060ff23fbc17d013d1fd66c98c6e8c47188c40b47ef80320ab23f6c1b11a091fa608f83b88c5700640468e2087ef0fdc31547e783ee07bc3f147e580fe01e417047e18816101462147df80321f6620284290d451f5e24f80668fab169c2db84d08c1b035c3068dd08fa701f40f547cf80fe127418d86248c63149c560462b83861b720fec62b0c6207f237bc5130ded1f360ef81ba8d7b0804608465587923592129c1b704a50c4e2e686530caa1b4435e83130a691f2e29087c884eb167412a408f84ea023a3e4c24b04751c3638680148f8703b40b78d7e8f831d2c4cc8751153a1d4a3dfc47305c5046e0f7811a8c2f116426645679516058a02cc6170ace2442000c2d100b20002111c27b09ea088a2f3c5d101ae2e045ba43a59ade04ba15dccf3099506362f3818c80bf005c08a805e84872c1c0fac1b10485062e06b8dbc8237062c5de40c782362e1c08c8b8a808b0ac45a08425000e1f0c1588b41084a001c202800500360ab433086b50cce17e432e80c716be0aec52b81cd157601140fa42bb85622d042128007080a001400d82ad0cba199c2fc86610d6a031c5af81bd053201040fa8abb074a01d45bd87c1039e0aec5bc43a585622d04212800500361efc14c817f0bc60e940118b5283eb0ac45a08425000a006c3df8007037a101414c818108da178c35383a50f822d4c5bd802300e9031e34182b116821094002801b000e101412c80c7168a2aec52b8b790376388464781f515bd1f160c0803f0bc51f0e1668e2d16a51efe05280a30f7d1f0626c84d70f7f2bdc71c8b6e8ca3172c6638653168e))))) (q (q (q (ReplayFast.packedGroup 6 0x5841dd86450d56095c2498497036e288c667895280db38e41e2826513a626541cc85b300da289c09c83c5132a38e413289d300da289c1cc85b30b56141471d406d84da0f141e38a1b01f215341e58a090792284c2de83bb10ee035c0b78daf0cae193c0a28e0f0c8a01b44a942658b66055c1328283050219e234ac37f15b10e6e40d839b10251a4e6e38a2c8d0f38bc43a4679878a0f1c1cfc3a1144e286c1cf88dc87430e84471839b11b50e861ce83a1144118be1e283c70c5e266a28dc30911be0e7450e411982323842267c3c5078e0f2c5038a09073a235a22ac1f31135067e26b84d9167e38e457940c5833e0312219c51b0a3216dc29e84ec824f049c2198109099e115429e466d8bb635ea321c41303f918ce052832e8c5f326c4ca402f81ae0b5a016c02f005918962d181308c2b383417184790b1d07f60d98186837707f40dd440b8c16132a064c40b09f20324365460b8b6e16a42a24231835208c40c3405d88b2017221cc287026d10d621a8438801b00343fc4453801a114a2f8c00d1b310fde00683f68bcf00343de4557801a155a15dc00d057504160068104874b00341d24109801a04222e7c00d0d81171600686ee8b4700346b74587801a1b9a2bac00d0ee5151e0068d428a7b00343ca4539801a292a299c00d1ae114c60068e00870300341c0452b801a1c42257c00d1b1111de0068dca88c3003434a445b801a34ea219c00d19e50ff600686dc87f7003466143f9801a32d21fac00d18cd038e00680e287df00346314015801a00521ecc00d07f909d6329864f0c82191413a43d181ae2a12148c16f05210f0e2d884d0877f055442643bd8b9a1bda035c55300d505d60bb8174812301c404843af8ba232ea192c33506490e0e0b9871c86c706ac3d7435f801a33da1a5c44108ed048e0b7812281c3148407043278ba225ba192c3f308b50c0e0b2836285f301fc31242f1878619d46f385f106be0bc217bc0710e3d0bae1bd824a84eb09d411642a58ba21c7a023c00d00fe0a34072852713f60f947008047013d0a8e1438cee85430ad433a868705de168446042618fea1b7a0d6c4a91a19065e21981af19c904f629c853d0b8103fe13d88e2818f031c5d0405d893a1b82009c801101100462ea8d10801b1d34009800d00221c343ba80ff04c2065c02e837b027a0c440d686f8827b01741bb837b0f2e065c00682a3054a00e401b8d8b0f220ad409e82a1185909863ba819700ba00342e9830d02e20f6434e860901da36f449e8039006e0ddc05f80c1019e035c02e83fb00261d8c395851d02f201a44fd882f042503fe02e837b04c21c544238197001a00dc04e80990baa14dc518872d04d609b410580ff0ed90a8611f876484c30c040cb84ad04c20c9c41f82ea84c30c040cb84ad054e22d40f9827b04f209b4130831f107e1c84425873884c31d14398877100fa18a20cbc789001a09dc0cb41f782f2082a0cbc2a30542017413084590eea1b24180800d006e0c743c3884f03ee175c45a893d0d261d1c06082f904da065a175c6f3054d07de02e81f7047e0982153c5d7075d07de13082a3054e18cc0fb871705ee1e6406b805d0efa0bac1bd87a285d70a8c15282eb15090bde0fb86fb03ee1c5c15182a70c661e6406b82f70f46175c336877c85ef0dec02e41f7801a00dc02e851d1a461164009800d0022208c1bd82f706021c3443782a3054e18cc0b781f705f21e9c13d879c85f32a1445a827b0ecd0bde02e845905420a8c364877485d70c046c583028553177c22c854483ef0a8c3a587590eae1d4c39a860110be1d420d6c2a3054a0c04182830d1b161e420c5c5b10b19043e28e823a81ef16bc2c6405d8f16062c07b82a3054e07dc319805d109e0c0405d876080bb0a8c0fb82a5054e0be4319818b01ee173c0d6810f0882213c4b1869d0da201743b0410f821e1dfc15182a703ee18cc0c580f7021e0a9429582a905f20bac1e88013001a004417b89630e190bde2e783bd05ee0a94153869d0d321824192834b0e26220438b870f088a124c6298c5107061aaa1a5cb650ec10c9638580bb0ebd0bae006803685530aa418081f7031603dc15182a70c66173c15087c70d3a1b4417584f306b602fc19287070e2e25bc385432582ee0a8c15386330b9e233406780d506e61cf4286872685d714c429985150e790aa615182a703ee18cc0c580f7021e0fbc1db8a6906a221b44d780cf02a20fec0098211092229a441f83990602003401c8067055211fc2c3834b19c61c5c4628a78855316c42d4858b04d6344a142c4050552109c31741f786fa062e0c583750f0903de0c5810f05460a9c42187970c661d9438a832501ee1ea43d1886503ee1cb4142860b0daa14d4222877a850b1c540b282a3054e18cc3b280d505d603aa0fbc76505ee1e7c1df884307f6004c3ab821108c21db42a682010b46190c54f40f782de0a943e7879101aa0bdc3cf83bf03ee18f46e1818919ea1cfc03b85f101ee03e4396884b0ed907de421860501d60a143b682eb0eae09b40fb4285850a1cb4175c0c10ead0a161db828505d50c9638a82a3054e18cc3b280d505ee1e7c37c816d064a181433c43258df21dac1df863d0be20c942b580f903fe11843b643d3893a132a1e8c3030eee1df2181c303061a1e4a1e7c7d709950c9639686f901ee) (ReplayFast.packedGroup 6 0x6c00380a70cc61ae433386030cba19fc202801f004201b4022803d00b601d45b3834116ba017e05284d718fe0cc427d850f0c6605941c380d71a49016e003803d016602a201ec05b007a001418080d90036001c05386610d6a18d4571403d800a0c0406c801b000e029c32f867b0152007c25c81a5028200f41748315010e339a02dc0050602036400d8007014e199c2fc80c503b232540eb804100be016c0468ad2818b001418080d90036001c05386670bf2001406c81d9039e2b6464a862b156902ce0d28ad88153036400d8005060202a405980a7000d02a600f80a90cbe17a400f80d9000e06f4202844f000a001c25c80c503622b3a062c3cb078a145c00240b3803e02a60da8908803f036400283c907960b2c1688b21000e04e45864005884a036400f800707960f2459082cd080a001400d802100da01141a88341018a2d645a8865d0cce198c26b80a50cfe180c35c80a90c6631fc05984f8803f38cc0e8852901b20084036804501d60d4c1a0811914f629f4543801f09ae291400c8c64823303640108b1f0956135c58840eb8a5203642a18007000a06f4202801b055a197c2f4844d00420f141e4898713121ac442840d9831a0364010898281b338b459c80d901d62d2c0cf802100da01141e283c907960df42948353068229d459f80a5084a001c20182cf09f22cf4362801f0cfe29541978119002e0ad415b874f0bc50466020803f023103ae1aa82c9161102ce0b2860c804708fc1be4021804201b402280b3025a008c0b885bd02c205740a785b901d60fb40d881cb105e31ac1208363047a184410940eb8406008a06cc29905362ce2059c023016604e400340b3816600840b0814f03aa027c234802281670084102844101b101de2f9818e804302cc011802100ee1fb457f4077884a01dc0c080b3000a03ac00b8115004606c43f6841f08322b145a5812b170903ae00385b302ae01dc13380b300460f2c0d887ed030e1064530823107fe0fac5c2803d196603aa0c6c06d069e011203bc0b30046109400380050fda096401181b1083e10645c2807709662b9a0c0c18d016702cc002821d043629440e68aad030202cc002821d04ae0f1c1e4802302e207f464380b3000a087459684d7053e001c0d8841f030e2c8c1f4828519822c9210dc3c70792008c0b881fd190e02cc002821d165a135c14f8007080606f410d8aad0302095c353865d0362107c20c8b230c362cd212bc3c70796119c23686991669086e01180b3000a087410d8b230362107a10dc0230166001410e8259164e001c20186810cc21ad40d88419166a32442598ad283fb0084577821d14d902ce20981fd0047074458f8023160a08741324023884a001c0ea8a4f03962aac01181d71635008e0e88b1f037a0f1c1e4802115d6321c58884d7053e01b402280b30cba186c1a78b088043008c10b821903a22a1c12b80208047099410d8023031b2c141648b3680470994011821b03a22c7a011c265084a001c0de821b0146060c2de816103621fb40e5841f030e07546358ac516960fa45308ae706c600fc14c801b19822a8c5ac81df034a008c0c641bb83be12cc0dd4265884a001212bc643163d08160368045078a0f1c10241d180da0d4402241718c86008209cc3c50792150c1be400385b6000c19841199676096455840f987920f1c57e8c8716e503ae5738b67158a12cc0ef87b4818b101434040a99902006c307407796962e143108b66805f05bc017406d815216cc03b85ab0732163c24583c707962cac2c6806d078a0314267851b06b20d1418f8a7b16522d6c08c8b68818b0e640a7815700ee16cc2d58e29015301dc0368399029e055c1e383cb0742332431787bb026602fc343817101ae03ac30486530d3a36bc6a98a0f0616206a03bc06d078e09ac03b82871992175c5b1868680ef01dc135806d073216f42d981610b560f1c26786790a0a16240bb847f0916074428d8c6b01520e7446f889f092607cc21040a9943a236c338895080ef09ac1e283c700ee02a40368177018a19e426785bd0b560f1c28988ef116a1104180851b0916132203bc26b00da05841e383cb050e3324317869302ee144c06988b5141e0c041858cdb103501b61e2899504ca274c03680f9027201dc51240f9878a0eea036c69b078a265413289d304da01b41e38a1b0732053c0ab83cb026a2cb465c869480ef1a6c1e283c7143609944e980f900da26541e58a090792284c2de8161050e289c2e58de51376095c635895300ee125c360837f05e21a92360c3c50b7a058463589530b722b7455c81f303de077c511890f047e116403a82a884af0f141438a2704da0f1c50d80f90a9a06dc12b86450d4b21dc3278dae8d370f1413289d3132a0e642d985ab0cf223740b48139144a141434d8588827309b41e483c51426144c2e88dfb0272193a34dc1d7078a265413289d304da01b41e38a1b073216cc2d583cb165a163c1bf869996562c9a132c3c500da26541e38a1b02ae099433c88dd0506337c13c8259165a1a561bf8b2684cb0f14132895300da0f1c50d8399029e055c1e582810f7604d440a8cb903e21a5456e42658b66055c13181bf19be19e2036c3c51c7209944e989950792284c136806d144a144c2e881390c9e0a4c1ddc16f10ed04e61e283c7143603e42a683cb1412)) (q (ReplayFast.packedGroup 6 0xdf2052c08f09120f2c085803301560c6c26084c7013a02541be81d7039e06ac052818f0a7a136c19a851f06e605440ad80e70d2e0812052c37d00660dac35681d10b6a0fec052856083a30efc01081d1041620cc580413f9112218c1b7888a81570f2c085808f091231a42f782cf03ae073c0e8820301560d442858cad0f760aa409f8c3485530e8415e420382160df41e5848918d20d9c24b40ab811e0f2c0eb82cf039e0744085848918d20df41ae85ef0406083c1548c3b18be304c60e8bcd1866093c05542a985521eec1c98833027e0adc15ec4231b410aa61cc83530d8e04fa101c08f0796075c16781cf03a2042c2448c6906fa0af433e8d2906b60e6409f8833183904fe20884290716080c60f400d88b2122c006410b8796023c21982a90bbe042c27684530932179a085c485011e0f2c22c84330552108408584c106ee179c59081ab087d042e2ef84ff024d023e21283cb011e176c24584cb0932126c156877f0de2374c0fe809d02160a0c143810c8217122c6828386817302e400f40bb90ee218443e813f1069023e21283e9011d02866e985df08a61132047c08f19b20a2c1e58419099a374c04e80950176046c01c802b004e01b4529837d011a042c1b98347085e0e84050411b9ba6341421a40bb811e106426682b10602374c4158cd903360f2c1358187192e107421a811b0cca104c05d44358bbe1512047c08f07d30764309408f8796113c20c84cd10560c0420f818707d20fac64b8ce519ea023c0ed8db30391023e1358435011e1994209c8b5082510d645a8434892f1b2404744778f1a22d41cc830119a911b65128ce1116904366d9861100720df403686491b720432233cbe105a22f52227c3cb0832177c265849b0932374c226c5e70a89023e4c189ed139e27bc04789ac885310a44c44435920a246c4808919011e241a217c90f11ba254c0f780c6885327fc4d889fd119e14540b480d2857b180418d836b059e0af2107c20d09b6083a211ca27137621dc46e8b171329108618d805c8777152c1dd441383de254a16fc28b10520b7a208c8330f19102e1f780e300ea0dca1fdc5af020a155c0c0843e857b180415e836709e214f21f3c30106910f2e0d88240879301340e44177957e0ee2050c3cd105a175c0bb8d0701421a740f7860910490f1e2c38020837b064467a405f8bb633e2006c5db03fa374c22981bd00be00321e2c09d012a007a1e1c27b0ca1018e0318014854305a414b40ef81ae03bc15086048003006400043bb8b9615cc6a88dae873b168c09a4391820a0e421cac28d07ea005400f80b904790026004801e85d304143d842bd857a18020c6c06d0319063e291843e8177244c41d89030176243a08dc9431212046c4d6411382260ba40c7438f814226520c0c0050302007a118c24b04610e1e2ed858a86ff03043e1436f811e21721a2c87d10c2023c42d433190f628942e48a2c865f10142008bf0862b06bc309430f854e27a2185cb89177a2f545f086650fbd057e04b815e85b7260c16d89e885e3173429a415f812600f41f740ab815618dc6fb40f9975a30cc61d8c27190232fc07c40a58a72057c00f80b501490b7e29c80e3003d057e1458539003e09a42d7855d0ab20f640af843e853b1b2414e8b0f162a0b44121400f8852109c5e140098012003a13fc0c104fd0b6e4d6886713e627b2169c5df08150b3e2d283c2826305e4098429f8af60a7a005c00900150b261dc83410ab50b16238855907b10ade1d0878c855b0034305429f8afe008214ec0eb05890a66292852107b10a16082839481cf007c32a80e6801f003c073426586de0df212cc53b0a82008212bc5870b1d08c6342837c84370b0c356836d193e007a102c3ef08ee014a101c2d1183107f62d685bf0995074629c8266838f15d42a241bd8c1613b2005c00b0b9d067e2d785a50a8900c6015803109a9063e3358314831b039c00f4171884e05c202dc57500b506061b682c282e310143514163880a2b543f7415f86da2c8204fc14d02be027a0aec557071d028e051815c800710ac001416185360a7c5fa415d9c421f142fa40a5814a08420a7c14f02ba0c1440f415d829e2684186899e82af1b946938c868007101c232829d06fe135c35483e70cde17ac001414f9316261418489888283105c20884cc827b0c6c63b4139861a354a096c30f054d046628685a71a9e0182088c5df08b233f2083c1c7020e34c207cc4d70c6503a6026801e805b05a40744005800a00b2075c00508690366002813c8193001440540c5800a159a05bc005084502ce00284e68153001426f407b800a01ea053c005085d029600284e8811b00146d54075800a02da036c0051931017e00286d280b700141fd4045800a134a01ec00518d9008600285c0803f00140b14007800a139c088400584ca109406c801b000a0c0400380a70cc21ad401e82d304b22d1400f80d9080a00140228021170a1fb458d404585be1fb455540218962323a00fc03d168a0964002830101b2006c00380a70cc21ad4054805b008a00f45a280050602036400d8007014e197c2f48405037a007c010844d019212c426c80f8808b0364202806d008a111c1a08ab9191e2dca02dc03d05a6001418080d90036001c05386630d72199c301865d0cfe101400f802100bd00f6002830101b2) (q (ReplayFast.packedGroup 6 0x43c0cb8013027a364c18f410f802600a40878611003a04f400b803b012a15c430581490832061c1f6821102ae07bc0ed415787ce13ba0a4c029021e18443058db30b9d007601d801d005105066c98058811f0404047410f8052042e01d8241003b18446d980130832061c34883f507da0072014c013027a117c125861100520f6c08581871a0a0fb410880e1187e2e645d78c2b182a1afc621410b80520dd400983db00760c646d9824b030e341434883f507d60d6c11a82e102ad00a6009837d1b66092c09e845f0076027400b8571060210640c3869107d61a1401484bd09de042c08681cb039205244178141022a19da086c34903b500a66d9801306fa038c308809d0ae20a3c01485cf039606fc2db810d14a604da085c1e1175d023e1d68130802f36cc21280170c220334009803b012a027401c8027011a1a44047810b021e366c015837b068e0d641a9813d033e182c6f88565001601b4092831f03de0bfc3df81da8217023c09e845f014703845f0408f802e184406680130076025404e8039004e023412582410a3a042c4b240438bf2010a00bc41f002d00a601486de802f34142128016803b027404a828d0a3a023c0de83c4802f10640098611002e0dec01d809d012a021c09e831f030e00e434883ed003a00ac0138d9303fa0844120860b05fe08540e580a283fb0a3428e808f07ca06f652f821304be076a0adc3771321005e20f8017048e082200bc013027a117c01d809d010e0a3420c818700720ffc1f5806d002e03845f78b9317463034157865d0cce198433485f90d6a120436d8bfd06c2301a070c15b097624442228912803703845e34013883e061c1f5801b0ae2004c09e80591b4e20820cec5d90a89006e01d808700362fb45c78bdb049614a4658841917fe300419787ed1806006415786670cc619842fc86b90d6a38845e481cb17ce33142b683e309ed006e20f8425033a15c400d813d0415067600d813d0832081a054cc710151006e321824b04820a34009813d033a15c401d801b00b2369c03d419d883e004c1258241051a00ec0ce801b8fee006c3f2419d848200ec2f78981051a04f403d83e502f2046c0fe83d6823727a443389eb130623242e9837e803711d423c8258802f005c00d8019170d027e3fe868a80f715dc0de4013884a107c11982310ae204f400980590406027c2f7898100fa34b43fb819d00f61b24296824b0a7e0ddc231811b0182087445a88dc846708c42b8813d0466004a11bc179105d01ee308807b007508ce6c582330aee0672119c7f700fa0162118c425083e106401d813d040e092c1bd823107ae362c4f489e313d60c24187423186ee08c203dc03900f60332118cb211c12129417c421583b6386411882150789071e24681c684631fec0f44141828207e436c421584be389410a420b8d920672104c13d08be08242b88664841304f422f815b17c1081e5f18bd517b62f841688e1a840721e40fc883a83fb00ac13b41ef863e0bfc0f4c7830f72385a0e8c5b70b6213c41c041bd885a27a20cec90903f227aa051cb8917ae2f1c5cd8bd517a2006414d80a283370534097418187e60cfa00bcb8d002e2e7a0adc90913da111c4f541499836307c1668c1882831b640f788a4827f237c51183d5145500a66f48029033601f40f4413d80a600ea095c6190ce6381a08dc991132a0f4442941138a8e1484292853d1ba504261f583f6820f0c1435d40e1803204aa040c081020d03760b782d68157014c1034001880a000203cc7e70fb9014e0298cbd00a60c7421284cd03b2014c21284c3093a17b418e84cd082e122423f82cf0faa1784196802500f2037405583cb07de073c66b8497086a13cc14e89ef139e219c4c18979077502ae029832d00f20c7426684890bc202ac084820907dd0376029832d004a00e205bc16504fd023e4b2839480a7023c02980b701c214744b28038816f037404c80dd01c2177c05b8453011e014c04a809d084a33f4265819d096a061c08d83ed0466084c12d8a8903b5042e6f580b081c3014c04786910461037605b8425099902de2448053030d02ae4c087d513f5014e0d8805281430cc445a8a3b10ed014e04780a1090a1224029806501c214f414c81990a8d014e04780a1035612242428299051a08ec11b8547039e05440a4815901ba26040298827098e130459580210abe02da050c0a1011e06f41be83630d09028622c84ed09320282052c20101ea09d2047c08f014a122c2ed813d02160f2c256808701560194309831501320504218866d0fae34345ed8bbd17aa2f5c5ec82cb022502ae0478033014a122c2ed810b079606d40d184ad19fa132c15887d7103a10ec18540a5811e06d40528613015502ee0e582e4815702942668dd303fa023c085809d012a02ec68a81c10f0202aa05dc0a5099a025404e808f00660c046e981fd10560f2c08582b106fa04fc0ed81b718de086c16f82db081619940268067003e082c26580cf017611b42e18d4b084504fe052810b0796023c41581fd099a0c0404e809505620df413581cb02b6007c0c080cf01c6014c09f8281065622d4214866500ce132c2e18a3110aa2224445885d031f1454069413f84d6133418086f1051215a416e84cb0b8622d4518813f10a9056e29985390511039e1a2887a814b076405240ab8816) (ReplayFast.packedGroup 6 0xa2c0d9828116f906ce0d98b1905160a060ec804e84fb09bc13e424984de092413ecb3103662c02124ca8d0492077c715828b051e109457c824f126d092613e8ae0830f06dc137847f030e05640ed418788fe06dc1378a8d05160a3c14081b315c22cc454081df0492015405e818715f10a0623f81b704de2b2c1248055017a2c0410bca8d03be0a2c1478a6f15d2061e10b8186849309bc0ed41b383660922137c42504dd09f63218aca84df090c137801915c22a3414581d703962df455e84090f9a18b434185f70d6637f46f9848284df075452c404f84d6013c07b426d8baa0a82098c0690a6604c212bc30912c5057e0ac815e846b177411a40b98b6e02e202dc28f00b508d62a98778843b06c401241418502050210cc4590916003429f88388237122c08d41f9836a134208dc4250bb6046a0fac5cd0b8e280a0cbcdcf1c2e0e42070c20b032e122c4f5848d090e07d40fc88f103f62424403842500fa219c23083f303ae307c25c88e713d2038410e41f583ae2f4a0cbc20b004a065a0f1c07d08c1074e2ea85cb145507460c5881a835706ac001419b8bc20f3a01cc0390469062e0f8895882eb074417f415986a607540e6805506ae02f40ac835902ea16b42da858d0516062c5728ac7154a2b4410c856f1bfd062e0c581f515d1062e2da85ad0b1a066c0c5856f04162c720cdc1f51601062e147818b1586086413e418b951a0a2c14781df049e25020c3c24f123d05d600181b1162505662df85ad084a0764265414b8382078c2db8546829327bc13d8982803b3864028801c826b0ccc1d38dce81fb05bc2ea84490bfa0b0207bc05f117e09b4457405f84de09e44bd402581ee04d407e8069004a1094143804913d2201c0ba805f13d503f6034802501fa1094024814b02920ca20a5cd5d0695017e378805e826b03dc0348425004a04cc02481350bb610740c38be1099600343eb4135837a1f6a07bc0f702650106020864b0d6e357a099c287004a1bd2085cc230216305c5d94025850e01242458003004a04cc1944025826a0124245800300f603f4212820b006e009401581cf1ae61b240e98bda826b000c143813380d214cc0fb407b860201ec33e81bc81fb105c1aa82870de903de1db83590871013e0aa819a80930ed407b8cab009203dc2ee83b5050e163c3788257081e061a024c04f076a10e4695813501ee013c1ef85dd076a052c07e82870ed204cc2c7804902a6168c2a882ff057e03820a5c0f7076a32aa09acd2b0646013c1da82a281ef0a1c1da804f03b204da00dcbe31712006c5ea404f809e076414383b502b1013e14383b502b234ac143848709160ed41ef8135029617741ce835901ee062c165802b009e0c8a0acc3590b2102e60ac80b8859714cc00142c383f60c4415e40b5816a0c7a12fc1fb04be0e0a160c1f9052d0af60b685d1097e1c7a15bc05315f50abe1ed80b514d10aae44f81f10fa100be2ea802e8553169c40240618b42018214ec8df061a237214dc1f312b10a362ea80dc8503014c47841ef880e100460740db8f1e21ac06d8858809f0bfc02781ef077d071e2c081c684ff237c0f9889e83df0e341714085810a07ba13ec92d03e626a212fc4450625096e0c88d9284b3101415542418482384a061c0c31029091e3f587f2848307ec31141c997a22f4c10b8b9a809721e40fd87b6801307241e4804b001108f61cd8814846f008421f8556838f121c2be81c681ff0eb407f421b80d208da051c02b043501260248614805300a4051423b83221a1211cc19103c908d64cd827112f508ce4cb81fb0fe5083600b820c8463206c0fd8a2a843b17741fc8238842b064c257421381a20bfa0d6cd93035907f62028450835b07f40d6421185aa260a105c1b1000508261b6837c810b0b0404180850585081e1fe8d3504070d7c0f241fd98de1baa0f7cccb0f06164a0cbc1971305016e0ca81e300b507b64a981f3144502b669480cd015a08f20f0c4950d5d06f62358c5d13d5062e2d4818a832f09e446440f78b4e03da0c1c3f50479055e23987b08293176c1e9832081d3012c0744141900e07c44a141258bbe046e029810f96e2132a086c05300f1042e10c821d174903fe19c856481c3140428483d88197032c25740b99afa0bfa05ac0530641028e254808503d902360b78436807309b413d89d8806b00d4457827d133500b6304802c806b09e407f40298f060bea001c2b100060dec0144003807200ec00180530d22073401a80588073000c01d803900560264046842507ad0236001803b00d2014c08d4029856200a401d800300a6117c01c802b0132092c10540298076014c22f824b0145009e0828396803b005400bc0b50171004e24d843e800704f400b80130006117c348837b02820c7a001c0130076027404a801d0ae204f401483191b6618443488039019a009c1bd83b3011a0bac1ac83470216366c20c818707d60b840708c43182a31045e28c3f186230f461781830005042e11a87cb016100a601480130076027404a801d1b66184401c80cd004e023408583591be2182c1e2800b024a10640c381db07d60722085c10b0053004c01d809d012a007400b8301027a18443488039019a009c0468419030e0fac1a3837d0c9216dc2dd87d3078a13bc1e4810c803b107c014837b1a0a005c09e8059003a)))) (q (q (ReplayFast.packedGroup 6 0x29432940ab919628a2017c0c104e602ac514802f142d02ae0b2827300820ebc6fd8a15140a195c0fd86a11022095c36f87d31426073c29540a58c76087a050c16904e603d4001804110b621ec0c88dfb0c9e1914045804b0dbe1f4c0db81c10b6e09440ff818281170644084849f017e01a422b8298801b00340b480a10112080413980f50082077405280ab103214542b58dfb1bba022c0a186570c9e06242cf854d0c9a19146c9881304a2203c0db812b05da1ba40f3830118b206b40a3408980a60222055c0f504e60294100804103ba021c05586570c9e09d43268645028609446ce8255036e04ac2ce859f199608ac0c486e903ce07940d6815303f62874505869f18b20bb2055c273014237ec43d40a5840218fc31e86470c9e09542ca82928143080413980f501410036100827301ea000c105800d00ae0224050c16501820354050822d0b3a181a050c20104e618fc31c821e8113080413980f5008221e40b488bd0ca6193c320864504a209540db859d0dbe0624115407b84e603d4126828900f628b403c89c1040221f406080d5020609d46cd8aa703a6014c5768089103501e60018041047e1474691807900ad01ee0b4824d051209cc00180410ba20a4c329864100f6270412d819110fa03041d781031432363c3188325016101ee294824d044e080454f807a810301f404040799b0a06440a587d2809300fc020805700fa000c0bc80491a5a02ac29983c5095201e401e80df02620eb4042404986f600fc020805700fa000c050804903a634b43148533078a033c0528d8503820fd2052c049007228c403d40a180ae00fc020807d0006009469686290a660f1418080cf0072028202bc0570465020e0fd89bc805b0354016865280af032c02080a50946129c02b826b0096000c0418189035e034c4de893901aa28a415681d31461034e0fd810c81070104069808303c9034e0e580568197010402b80cb0005029602b800300820294065c1cb1b09029602b826b0096010406580a5004a08c406b88170ffe200c0b780d31179035e05280250462032c02b826b009605b40fd8041137a27546d680d38402194c32786410c8a08a46c38b4c814b032c02b826b0096039c06080a503f626f44ea80d501ea080404482750b362a9a052c0e70746015c135804b102e035c3ff8803014a22f2065c041037e06ac0f340578082015c061c00b006d015e00180410b6e04742d8804b0186039c060810d000601040fd8279137a2c0c06a808900ae2752061c10d009605b40018041004a08c408d81fb018616dc2d884a904c6275408e89bd1bca1af41078a148187012c012810d03f6046c0e980030082002c06580d3148e26f412d8c590185032e020800b019504760c88d850382151a08dc025008200e43148083810600da086c10d04f609e440d80250fa1043602580d70442205a06bc0030082035406b87ff04762042077c55500ad039e46f81fb0fa1034e0bd83b319d635ac00a40c38646307203dc0e710a501e610a85f080b319143278292808301ec02080790f6603bc2e8805901860b5410e827e80f701ec03c829b145501ee03c80d303da0f5413f80c304f601ec45a40d380f201043d980ef02de0dd4086851301a6030a086ca1503e6253a077c0791915030e4bb899680f3014c09480ef048e05bc0298079018611fc24583c303a1030e02980590082019c6e9819b099a01a4061830116da0742077c1b500b102fe2458dd300d101e6020811c80d300fc24585db078e132a020c04100d2014c0f880bf00d2014c1238079055609e402081f100b205043db89e1116a203c180805c80f301a4029824700b201040f88079017f0dec40a4079879a046c2ef8053103609ec1e688b50f1a0c0411e868f024d01a602c8069043a01040f9887906ee28544cb88df01de035c2eb853680d301040f9806906ee2852034c04103e6265c1208879145636bc329860904f603bc43c83cd110604fc05f806908ed01064918059008221140b789550baa050403c82930cae1a8409c80ef86f607b203cc27b04f2256410e889e80b3043402c40418282010402987e306020c1c371849d1299010602987e302e6116402080c30dfa21144a6807101de0de44a7404180a60f3403c818b09161ca4020861680f322d403c81f104f6248a03cc05300f206d41e6805302aa206c24585db021d055602988b504f61fca0a6ce17042504be0d18002822b0654162410384162e9a07dc0fb05e60ea405a40bd80fa06fc11c4081837e31ac2d8805680bf06fc1034057837e02041338103002a064c101404f873e00d46224041856e0ca201fc2b1007e082c565403f841600fc02a8159017a07340ea805f160100fe1058041051600fc0aa81cb1602013c3dd80f6809f082c01f81cb16020a2c1a9804e80830a3c01f81cf0b7e16b402084410996090201fc18700a6021c1058041151a06941218aa9149a006401f81d703762c6201fca4d007e2a340ef828b051e2c0408a8e2b15d206e4127862d123e17dc13c8056822b2c04526828b029a05541478a6f025e04544628455112d061e10580410486061c166803700562c2a0c3c28f0281017e10b8aa88083090c1378187084a2af40e68a59051e0a2c70b8b611662073c5be81b30ac6017c02041b384de109414580391661061e13e8249030e) (q (ReplayFast.packedGroup 6 0x5bc14b88c9011a22ec46f844505860c4c3e88301094205f402380a51192237c41a808d1176149c07285290016224c07e80a983121f22046c8351192029405488df0016145422282f10dae196404640a9814a174402987d100161d0a052c0a500160a9c05480a5079a0a7446440a980a61f44052800b025a2322053c00b054d0296470837b11b9028e2ef805306f6043a050c0531ab9026e0da813c810302040f0408b81021aaa044c0250fda04ca041c00b07ad0206005820b159901f600b8014807f00fc074407b807e083203cc03f046d002601f8008802f00fc00b4075807e02a2036c03f078901ae01f818c80d300fc14f4061807e028a003c03f000d001601f800480bf00fc0754059807e036202bc03f0191015601f80c4809f00fc32a404b807e0f92024c03f0685011601f80a6808300fc03a403d807e01b201ac03f008900b601f803c804300fc63880b2803f057c001400d88861114186806080170104006849f0016014c01b400d801a000c0d88048801b00b41bb801f005a01e44b988bb006a0084029800d03a636d429b402d806a007c02b802100a600340e980410096013c02a816501ea00b44e089bf1b6a26dc2a580f10782144c32b864f028a379c3228d94805b00d40108053001a015c00f804b009e01540b281d300b20084020800303221b7c0db804f00a6003402b801f006a012c02a8d55005901560e980030082237c47188bb11c223640b7825b1bf60f0428988d71b82193a027c01f0042000c020804f117e02f445d404f809600d401080030082013c0c886df037e275c4e883af12f5013e0258035003e26fc4db83af12e5012e01a801f0042000c020804f009601540df86df032222ec4df897302d602dc4dd8135137101560018041117e275c4d580f1032218c432981ff0c7625ec06082228097013c01a801f00ae0084029800d03a6000c020804b02de0a4c45d864f032218c4322887f0dbd012e0278035003e012c010404f801a00b6016899a8097000c02080f10cae193c35086451aaa06dc36f8191137e0c0c1ba89ba806b007c010800d0006010441a885b10fa064436f81b7037e21844188d54803f0084029800d03a6010400f883510fa05a44298aa70112194c4308641037e1b7c0c4822f10e60ddc0c7887a803f035402b802100a600340e98041000605bc14986530c9e1904322805f003e06dc025853712f635544cd401f8082000c0108053001a074c0b780570526194c320805f1a32128c00f828903b60614247401f8042014c00681d302de015c14986530c82010436f80030326017c032845b006a01046658d19094632cc02a805303a605bc14986530c821b7c0c4822f0b6201f40258289003e05f404d811f0fd2013c1cf8123029d007e01f8045003e040c07180c1132100d60108053001a074c0b780570526194c32080410dbe0624117800300be00d405782890206012c060815a80bf06fc69986df0b62062411481ff0a7209a202bc02100060104135808101ed00d60b7802100a600340e980410526194c32786d10c8a00d46c986df0fa606dc0df849100ae145402f8069117e323446b406980a635544ea8327139d017e0298a2b064e27ba02bc8e1145a35544eb403580420354029800d03a6062449c88e10a6e2662006c0350082000c01080ab01ee158c029804b001a265c42981690baa0a4c329864100ae062449c822f02b6266202bc16900a6265c2ea82930c9e191432986d10082000c055897b0dbe1f4c0db81cf0b5234bc4c9805713320c9c4c1405780060104050806a809703dc0298041106a237c45f88af02de035445e82010ca6193c3208645045208b40c4859d04a61b7a01ac0410006008405580f700a600d412d819100f21b7c3e98261036e073c2db804b106a237c47088bf11ae05bc45e86570c9e1a8432282571a5e237446d869f046a0ea40908aa0809700840208003006a064436f81cf00f21f4c12d80ab01ee158c029800d132e2664429898f02d222f432b86a104ae14ac4ca40358082000c01080ab135622ec42d808b12e5008602f80e70042158c00682328043017c01080570106039c01a823303a6012c06080d501b9015e02f804b00be039c40b80210ffe00d411980c101aa0a32010c05f01ce015c0018041009608cc01a80c1032204240c2802105320a24056810280bf010424f80c2805f06d467e402d801a238a010c1a9030a017a006c003008200b4006828301dd0036017802d00420034001804101ee275c40181690ba237ec0fd865313aa1b4424f848b0cda02fc03485c506021104286852f09e6046464e83b113a500be0168021001a000c02080ab13ae0894430402d804200340018041006a276451681bf005e08c436f802d03222702017c041037e000c37481890322270449c887c804300fc0068003008200bc03d803513b206fc0168231093e177c08884330dd200842448114805b05a40298a2b10fa00b445e407b8006010439d807b014a02ae1418080814b275443085d5189d028628184fd03c501ee02080030e76082c02b402f80f2000c02089ab13820a0c39d808101061ffa006c07b001a00bc03c885b011700bc03c804100061cec46589bc805f09cc0508165018200bc4df8dfb0ca61824076402f8182059413980030082096c0c8808b005e18c40ff80ab1bf6) (ReplayFast.packedGroup 6 0x27404a800300120c640188c6f07ba0f6c019842500a601041f7803f06d2324c00a833f0382008200ac2850b5e16c423d84eb030a0f640cc8078801b00241ed801b002d002600d80030066026404a809d00120074028878308fa0ba400a802d0092010406f837d011e00341c4804b0f06000c019809d012a0074028847d05d200341c48007030a118402c81e8801b02540018033002a027402480df0082065c1c985a500890026003801b000600cc04a809d001a00242998105009a0ee4016801785620d6a004c01b00061094029800910d2005c011837c802f014c004886900da006c001842501ca005c011c1b10c15005e0018033016a014c0048869094a164c0d08023001a16c401382e7000e073c00d8099084a019c0b08017073e2fdc6048bbf17f6302c6038b91180a109c0f7817f08ca0b6426b8d60802f000c0198099013a005a011c053001221a42d8806d019e001c04c817703ee09ac0e98a3100090026036800d016a001c00d80030066026404a809d084a0ac4508820906da0fc421e8071006a0d4c011800904360b22011c023033e05dc0e583a4806b0d6c02a8023106e34a400bc1cb0739003600d80030066025404e842500a601041f7804d007e0d041b4806b06fa008c305819f10d20a140304007839e006c0018095013a014c03180171c2e003402083ef009a00fc1a08369069a343c00380610bba21a2006c063002e385c04a809d0112000c01a801b084a0ac41ad83db055e003402780b903620672027c063002e385c0018033013a01b40688c9f00fd003600d8095013a0224001803505620d6c15783db0732061403180171c2e0df4027806d01a200fc0a6853106d627ec034824502160032027c37d0412039403d8174802f025404e8089000600d400d80330382005400b8041056206141ad846107560abc154833b0a9e013c0424063800600cc04a809d0a72018c0e2807c80c30b1c1b88180806300c403040458036025421285af0b62059c0f5401b86a2000c04c8095013a006c0548035012d006e001803300360114666835109c2139404c8359015601661448539017501161ac8099000614fc019835101560dec27f8507008a006c1aa800b016a025c1c0828900b2093412e8ca280ff014c2cb8868808b0114029801b013d0116029801b082a123c237847100b1006e00181b1008a142404a809d011200d404c8c6900360d4404b401b8b0a072c046800b17122f7c08b801a808b025404e820b008a022401a8099014901c60ca8d9280c70a0c671405b884a0ac4105866480971464278404780161992014c2d10fb1009604980028023002c187400d80160e3a002c0110016001443b800d066d0046002887700e2029c43c400590ce0dec00887b700e221e4002825f10f50046038887900220c64438800b06f621ec083805a8023001402f400d801a21f413d8852800b003443e807110f20c0418883050f6e21c40be807f06f6004402383b306ea0f8443985a50b520be417e82b311d200143c1802504d609c46d48860800b04042b280ff009600141a3806309b9009643d851300e221e4006887d0b8e002c43a80290a92211404084950d1a022c1b2864f027602b2008c07110f20dec43d800d10fa002c30e86530da20dd41de8872801b219c03888790022026c005824b004a011c13686530da205a443d800d077a21dc02dc37510e5004602d887b00221edc433807110f20c4412f405b80e221e4005820b004a011c42982791a4200443db816910ce0e144388091108a332c6c9818500b5024618886570bfe196a008c07110f2002c1058025008e004442982791a42195c350886702720dec43b4011802221dc43d820b004a011c0b4807110f2002c0484011841600940be801106021b0a008c87b008e05a403888790016015c18c887110ce124c222801081370dec038887910ee026c053c30d10cd026e053887681230034433407180ba21dc02987b7001604b4433405d8136017437e887080bb219c02987b7060e01c402e887b0ba2002c38f405d80a6017418b8871060202dc05f87b700e2219c005883b01221c7c2fd85990cea0bbc15a80bc817f014c3db805d062e21c44338173047e214c42d821910fa36b432986891a6e02f61bc8872816f017418b88670136002c15883791642199202ec05f00a600ec02987b710ce0c1c02e8870814b002c0448583018e011a04bc00b018e0292049c097012502b614a8d1d015902ce194805680b7070c02d40b1836a00ea016c02d07dd01d603a8ccc815f000c019827680bf002c02bc20b17b50116070857d0af202bc02b840d0089015e02b834f0d9215e42be805f1c12382c1ae8581069e0d4c00580b080af123424580af055e0f6c1948057039e16dc07d82f507020df4529833d02a2387c10280028163119c07c405780ae0ca4057837d04ca0eac1b5886902ae01b2057c425038d024e1f78093002d02a629987ba808b011405440ad8ba2172c52040ab82f21892054c1b508b9029609b8046811b002c5cd4047906a029402388d900161442023c0a51192011c46e800b0dda04b414e80530fa1011e05285d1011a22ec29380e5119214a4005883502de0a5c3298627008e224c22580a9034d011e02385e100a61f4446480a5106a002c15e830711ae127418081f8808f002c05288350ba2))) (q (ReplayFast.packedGroup 4 0x15c2348be109622f8c0eb8bd301c20522002c9eb000e0014005805d13da14441ba89e4800f06d40068301002100160da80090145000e0de80b28003000c0d180050002001c0058425010e0ac405781ab17aa2f845c48467177a1f8400c82b9002a2f1c0e78be2800b001c005842500ca009415880048003000403280250836001c0058425000b0754057801f08ce07244c14001815e0d54002800700161094029808717aa2f845c48467000227ac25b8210802b12c4014401380a600ec02981b50d9a00240098d75060200540d580a10226002c02d82da802b109400980090249004e00a801700a600ec0da86cd05620f6c18b85e1001206ac20e8dd30996028415d80131a1a138c0ae800b17ba2f7c3328a4317b1005e00485e100a600ec01781b505620c5c18084cb01420b4c3eb866513da201c2e882a505ee01bc4a2401580a602c4006c4cd00131094001820b01420ac400683010106002c25681a303b22e245ea801900110036050820b082e017c26280470356076400584c5025e105c05084ad04162ef45ea8be117ae2e24215816280132f5c5f0817117a9001e02f80030362001c005801b0132109404382b117c22e245f28bc717aa100c00c80431c41001e0038003012a0274004800d005a00fc00580cf000a071401c82908013) (q (ReplayFast.packedGroup 3 0xac45ea4003800a0dec00084690016004c0014005800211a4009800b0006000401d8005000e002c01b802b036a068c2348a6703562f845de8bd705622f5420283df007a03cc0048089019a0e8c046837519fe01dc2ea82970cba089c32b85e50c3e036c0398e0f14c50026000846900160ac400383dd17aa00dc0158bd703562ef401d81b517c2004c0d182590cba179430f807314c60b9c0ee800900ea2f92004c001007600140fa846900160ac45ea81ab000211a401b802b007606d40058be1001e2f5c5de80070602068c12c81fd0cba179403982f70fe213d44064007800200ec0da803700560ac404180050016) (ReplayFast.packedGroup 1 0x800b007606d4001846917c1000e005800108d200dc0158bd700060b34005800108d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20857 : (runProg 6 (evenMask 217) (s20857,get4 s20857 0) p20857).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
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
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h28 h32 h38 h68 h76 h82 h86 h88 h90 h96 h100 h102 h106 h108
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u68 (R u65 Z64 65) 68) 82)
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s20857 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4837,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1236,(R Z5787 u100 100),Z1236,Z1236⟩,⟨(R u49 Z2542 49),(R Z7550 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3418⟩,⟨⟨(R u79 Z340 79),(R Z5033 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u86 Z1534 86),Z6158,(R u86 Z1534 86),(R u86 Z1534 86)⟩,(R (R Z2776 u22 22) u38 38),Z3701⟩,⟨⟨(R u79 Z648 79),(R Z5231 u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z2030,(R Z6450 u28 28),Z2030,Z2030⟩,(R u106 Z2997 106),(R Z4052 u76 76)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5531 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2303,Z6708,Z2303,Z2303⟩,Z3220,(R Z4588 u100 100)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4889,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1310 u18 18) u28 28),(R (R Z5810 u38 38) u102 102),(R (R Z1310 u18 18) u28 28),(R (R Z1310 u18 18) u28 28)⟩,⟨Z2594,(R Z7641 u28 28),Z2594,Z2594⟩,Z3500⟩,⟨⟨Z406,Z5094,Z406,Z406⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6288,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u127 Z2846 127),Z3762⟩,⟨⟨Z695,(R (R Z5421 u90 90) u100 100),Z695,Z695⟩,⟨(R (R Z2078 u100 100) u102 102),Z6494,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,(R u127 Z3057 127),Z4132⟩,⟨⟨(R Z969 u81 81),(R Z5563 u90 90),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2364,(R Z7091 u88 88),Z2364,Z2364⟩,(R u63 Z3241 63),Z4704⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4954 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z5872,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2647,(R Z7685 u28 28),Z2647,Z2647⟩,Z3575⟩,⟨⟨Z471,Z5133,Z471,Z471⟩,⟨(R Z1812 u100 100),Z6344,(R Z1812 u100 100),(R Z1812 u100 100)⟩,Z2888,Z3831⟩,⟨⟨(R u15 Z732 15),Z5453,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u108 (R u106 Z2163 106) 108),Z6556,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,(R u108 Z3116 108),Z4360⟩,⟨⟨(R u86 Z1052 86),(R (R Z5624 u38 38) u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7332 u28 28),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3263 127),(R Z4748 u76 76)⟩⟩,⟨⟨⟨(R (R Z273 u22 22) u38 38),(R (R (R Z4993 u38 38) u76 76) u102 102),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1494,Z6100,Z1494,Z1494⟩,(R Z2699 u100 100),Z3635⟩,⟨⟨(R u79 Z555 79),(R (R Z5163 u38 38) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1920 u102 102),(R Z6390 u88 88),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u113 Z2943 113),Z3879⟩,⟨⟨(R u79 Z755 79),Z5499,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z2210 u44 44),Z6618,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3175,(R (R Z4436 u38 38) u102 102)⟩,⟨⟨Z1136,Z5706,Z1136,Z1136⟩,⟨Z2504,(R (R Z7509 u28 28) u88 88),Z2504,Z2504⟩,(R u127 Z3298 127),(R Z4803 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4865 u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1277,(R (R Z5792 u38 38) u102 102),Z1277,Z1277⟩,⟨(R u49 Z2547 49),(R Z7562 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3434⟩,⟨⟨Z356,(R Z5052 u76 76),Z356,Z356⟩,⟨(R (R Z1549 u90 90) u96 96),Z6236,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,(R u86 Z2792 86),Z3719⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5268 u38 38) u100 100) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2038,(R Z6456 u28 28),Z2038,Z2038⟩,(R u106 Z3008 106),(R Z4076 u76 76)⟩,⟨⟨Z917,(R (R Z5547 u90 90) u100 100),Z917,Z917⟩,⟨Z2329,(R (R Z6947 u28 28) u88 88),Z2329,Z2329⟩,Z3224,(R (R Z4612 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4899,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z1362 u28 28) u31 31),(R (R Z5814 u38 38) u102 102),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u49 Z2598 49),(R Z7648 u28 28),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3517⟩,⟨⟨(R u1 Z424 1),Z5101,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1712,(R Z6302 u28 28),Z1712,Z1712⟩,(R u127 Z2852 127),Z3769⟩,⟨⟨Z712,(R Z5427 u90 90),Z712,Z712⟩,⟨(R (R Z2082 u100 100) u102 102),Z6508,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,Z3071,Z4160⟩,⟨⟨(R u82 Z998 82),(R Z5585 u90 90),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2377,(R Z7108 u28 28),Z2377,Z2377⟩,(R u127 Z3250 127),Z4724⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4962 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1445 u76 76) u96 96),Z6044,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2666,Z7753,Z2666,Z2666⟩,Z3593⟩,⟨⟨(R Z484 u42 42),(R (R (R Z5148 u38 38) u100 100) u102 102),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1817,(R Z6352 u88 88),Z1817,Z1817⟩,Z2906,Z3847⟩,⟨⟨(R u79 Z743 79),(R Z5470 u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u106 Z2169 106),Z6566,(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u63 Z3127 63),(R Z4376 u90 90)⟩,⟨⟨(R Z1075 u81 81),Z5647,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7404 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3267 63),(R Z4754 u90 90)⟩⟩,⟨⟨⟨(R u86 Z287 86),(R (R Z5013 u76 76) u100 100),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1499,(R Z6114 u88 88),Z1499,Z1499⟩,(R u49 Z2712 49),Z3642⟩,⟨⟨(R (R Z586 u4 4) u28 28),Z5169,(R (R Z586 u4 4) u28 28),(R (R Z586 u4 4) u28 28)⟩,⟨Z1978,(R Z6402 u28 28),Z1978,Z1978⟩,(R u113 Z2953 113),Z3883⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z5504,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u108 Z2219 108),Z6632,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3189,Z4464⟩,⟨⟨(R Z1179 u88 88),(R (R (R Z5757 u38 38) u100 100) u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u113 Z2525 113),(R Z7518 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3320,Z4811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4870 u38 38) u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z5802 u38 38) u102 102),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u113 Z2570 113),(R Z7567 u28 28),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3454⟩,⟨⟨(R Z378 u4 4),Z5058,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u32 (R (R Z1627 u28 28) u31 31) 32),Z6252,(R u32 (R (R Z1627 u28 28) u31 31) 32),(R u32 (R (R Z1627 u28 28) u31 31) 32)⟩,Z2806,Z3737⟩,⟨⟨Z678,(R (R Z5282 u38 38) u102 102),Z678,Z678⟩,⟨Z2049,(R Z6472 u28 28),Z2049,Z2049⟩,(R u63 Z3023 63),(R Z4100 u76 76)⟩,⟨⟨Z948,(R (R (R Z5553 u38 38) u90 90) u102 102),Z948,Z948⟩,⟨Z2343,(R Z6955 u88 88),Z2343,Z2343⟩,Z3228,Z4636⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4903,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1369,Z5828,Z1369,Z1369⟩,⟨(R u113 Z2623 113),(R Z7664 u28 28),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3546⟩,⟨⟨(R u65 Z440 65),(R Z5107 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1761 u66 66) u100 100) u102 102),Z6312,(R (R (R Z1761 u66 66) u100 100) u102 102),(R (R (R Z1761 u66 66) u100 100) u102 102)⟩,Z2871,Z3794⟩,⟨⟨Z719,(R (R Z5434 u38 38) u102 102),Z719,Z719⟩,⟨(R Z2108 u42 42),Z6522,(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R (R Z3094 u28 28) u44 44),Z4188⟩,⟨⟨(R u82 (R u68 Z1010 68) 82),(R Z5613 u100 100),(R u82 (R u68 Z1010 68) 82),(R u82 (R u68 Z1010 68) 82)⟩,⟨(R u106 Z2386 106),(R Z7116 u28 28),(R u106 Z2386 106),(R u106 Z2386 106)⟩,(R u127 Z3254 127),(R Z4736 u76 76)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R (R Z4969 u76 76) u90 90) u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1468 u31 31),Z6060,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨Z2671,Z7800,Z2671,Z2671⟩,Z3615⟩,⟨⟨(R u15 Z513 15),(R Z5154 u100 100),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1830,(R Z6358 u88 88),Z1830,Z1830⟩,(R Z2910 u88 88),Z3860⟩,⟨⟨(R u79 Z747 79),(R (R Z5476 u38 38) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u108 (R u106 Z2174 106) 108),Z6580,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,(R u127 Z3152 127),(R Z4392 u90 90)⟩,⟨⟨(R u86 Z1111 86),(R (R Z5674 u38 38) u102 102),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R Z2475 u44 44),(R (R Z7489 u28 28) u88 88),(R Z2475 u44 44),(R Z2475 u44 44)⟩,(R u63 (R u32 Z3271 32) 63),(R (R Z4759 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R (R (R Z5021 u38 38) u76 76) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u32 Z1504 32),Z6126,(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R u113 Z2731 113),Z3666⟩,⟨⟨(R (R (R Z591 u4 4) u28 28) u44 44),Z5181,(R (R (R Z591 u4 4) u28 28) u44 44),(R (R (R Z591 u4 4) u28 28) u44 44)⟩,⟨Z2003,Z6410,Z2003,Z2003⟩,Z2961,Z3980⟩,⟨⟨(R u15 Z765 15),Z5508,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2230,Z6664,Z2230,Z2230⟩,Z3197,Z4512⟩,⟨⟨(R u32 Z1190 32),(R Z5766 u100 100),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u113 Z2530 113),(R Z7529 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3327,(R (R Z4816 u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z4874 u38 38) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1295,(R (R Z5806 u38 38) u102 102),Z1295,Z1295⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z7633 u28 28),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3463⟩,⟨⟨(R u68 Z392 68),Z5089,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6268,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u127 Z2834 127),Z3758⟩,⟨⟨Z690,Z5308,Z690,Z690⟩,⟨Z2065,(R Z6486 u28 28),Z2065,Z2065⟩,(R u127 Z3045 127),(R Z4116 u76 76)⟩,⟨⟨Z952,(R (R (R Z5557 u38 38) u90 90) u102 102),Z952,Z952⟩,⟨Z2348,(R Z6979 u28 28),Z2348,Z2348⟩,(R u63 Z3234 63),Z4684⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u66 66) 68) u76 76) u100 100),(R Z4918 u76 76),(R (R (R u68 (R Z191 u66 66) 68) u76 76) u100 100),(R (R (R u68 (R Z191 u66 66) 68) u76 76) u100 100)⟩,⟨Z1390,Z5857,Z1390,Z1390⟩,⟨(R u113 Z2634 113),(R Z7671 u28 28),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3564⟩,⟨⟨(R u65 Z449 65),(R Z5112 u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1783,Z6328,Z1783,Z1783⟩,Z2878,Z3823⟩,⟨⟨Z723,Z5449,Z723,Z723⟩,⟨(R u106 Z2116 106),Z6536,(R u106 Z2116 106),(R u106 Z2116 106)⟩,(R u108 Z3100 108),Z4324⟩,⟨⟨(R Z1044 u22 22),(R (R Z5620 u38 38) u102 102),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2398 u102 102),Z7138,(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u127 Z3258 127),(R Z4743 u76 76)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R Z4981 u76 76) u100 100),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1478,Z6090,Z1478,Z1478⟩,Z2691,Z3619⟩,⟨⟨(R u15 Z525 15),(R (R Z5159 u38 38) u102 102),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1894 u38 38),(R Z6372 u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u49 Z2921 49),Z3866⟩,⟨⟨(R u79 Z751 79),(R (R Z5480 u38 38) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6600,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,(R u127 Z3163 127),(R Z4412 u90 90)⟩,⟨⟨(R u86 (R u82 Z1121 82) 86),(R (R Z5679 u38 38) u102 102),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨(R Z2479 u44 44),(R (R Z7504 u28 28) u88 88),(R Z2479 u44 44),(R Z2479 u44 44)⟩,(R u127 Z3291 127),Z4766⟩⟩,⟨⟨⟨(R u79 Z328 79),(R (R (R Z5026 u38 38) u76 76) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u32 Z1512 32),Z6140,(R u32 Z1512 32),(R u32 Z1512 32)⟩,(R u113 Z2743 113),Z3686⟩,⟨⟨(R u15 Z634 15),Z5191,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z2025,Z6438,Z2025,Z2025⟩,(R Z2989 u42 42),Z4036⟩,⟨⟨(R u79 Z786 79),(R (R Z5522 u90 90) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u108 Z2274 108),Z6696,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3211,(R Z4568 u100 100)⟩,⟨⟨(R u32 Z1200 32),(R Z5782 u100 100),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u113 Z2535 113),(R Z7536 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3380,(R Z4822 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4840 u38 38) u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1259,(R Z5788 u100 100),Z1259,Z1259⟩,⟨(R u49 Z2543 49),(R Z7551 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3420⟩,⟨⟨(R u79 Z343 79),(R Z5044 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u86 Z1535 86),Z6160,(R u86 Z1535 86),(R u86 Z1535 86)⟩,(R (R Z2778 u22 22) u38 38),Z3703⟩,⟨⟨(R u79 Z656 79),(R (R Z5238 u38 38) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z2035,(R Z6451 u28 28),Z2035,Z2035⟩,Z3002,(R Z4064 u76 76)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R (R Z5542 u38 38) u90 90) u100 100) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2312,Z6710,Z2312,Z2312⟩,Z3221,(R (R Z4592 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4892,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1311 u28 28),(R (R Z5811 u38 38) u102 102),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨(R u49 Z2595 49),(R Z7642 u28 28),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3501⟩,⟨⟨(R u1 Z414 1),Z5098,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6292,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u127 Z2847 127),Z3763⟩,⟨⟨Z697,(R (R (R Z5422 u38 38) u90 90) u102 102),Z697,Z697⟩,⟨(R (R Z2079 u100 100) u102 102),Z6496,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,(R u127 Z3061 127),(R Z4136 u90 90)⟩,⟨⟨Z970,(R Z5565 u90 90),Z970,Z970⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z7092 u88 88),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,(R u63 (R Z3247 u31 31) 63),Z4712⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4956 u76 76) u100 100),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1442 u90 90) u96 96),Z6030,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2661,(R Z7686 u28 28),Z2661,Z2661⟩,Z3579⟩,⟨⟨Z473,Z5134,Z473,Z473⟩,⟨(R Z1813 u100 100),Z6346,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2891,Z3832⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5464 u38 38) u100 100) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6560,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,(R u108 Z3117 108),Z4364⟩,⟨⟨(R u86 Z1053 86),Z5629,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7334 u28 28),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3264,(R Z4749 u76 76)⟩⟩,⟨⟨⟨Z275,(R Z4998 u76 76),Z275,Z275⟩,⟨Z1495,Z6108,Z1495,Z1495⟩,Z2700,Z3637⟩,⟨⟨(R u79 Z556 79),(R (R Z5164 u38 38) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1922 u102 102),(R Z6396 u88 88),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u113 Z2946 113),Z3880⟩,⟨⟨(R u79 Z757 79),Z5500,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2212 u44 44),Z6620,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3177,Z4448⟩,⟨⟨Z1168,(R (R (R Z5753 u38 38) u100 100) u102 102),Z1168,Z1168⟩,⟨(R u49 Z2518 49),(R (R Z7510 u28 28) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3317,(R (R Z4804 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4866 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1280,(R (R Z5793 u38 38) u102 102),Z1280,Z1280⟩,⟨(R u49 Z2549 49),(R Z7563 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3437⟩,⟨⟨Z357,(R Z5053 u76 76),Z357,Z357⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6244,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u86 Z2794 86),Z3721⟩,⟨⟨(R u79 Z660 79),(R Z5274 u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2039,(R Z6458 u28 28),Z2039,Z2039⟩,(R Z3013 u90 90),(R (R Z4084 u76 76) u100 100)⟩,⟨⟨Z922,(R (R Z5548 u90 90) u100 100),Z922,Z922⟩,⟨Z2330,(R Z6948 u88 88),Z2330,Z2330⟩,Z3225,(R (R Z4616 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4900,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R Z5815 u38 38) u102 102),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u49 Z2610 49),(R Z7649 u28 28),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3519⟩,⟨⟨(R u1 Z426 1),(R Z5102 u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z6304 u28 28),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,Z2855,Z3771⟩,⟨⟨Z714,(R Z5428 u90 90),Z714,Z714⟩,⟨Z2083,Z6510,Z2083,Z2083⟩,Z3073,Z4168⟩,⟨⟨(R u82 (R u68 Z999 68) 82),(R (R Z5589 u38 38) u102 102),(R u82 (R u68 Z999 68) 82),(R u82 (R u68 Z999 68) 82)⟩,⟨(R u106 Z2380 106),(R Z7109 u28 28),(R u106 Z2380 106),(R u106 Z2380 106)⟩,(R u127 Z3251 127),Z4728⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4963 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z6048 u88 88),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2667,Z7767,Z2667,Z2667⟩,Z3596⟩,⟨⟨(R u106 Z492 106),(R Z5149 u100 100),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1819,(R (R Z6354 u28 28) u88 88),Z1819,Z1819⟩,(R Z2907 u88 88),Z3848⟩,⟨⟨(R u79 Z744 79),(R Z5471 u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u106 Z2170 106),Z6568,(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R u63 Z3128 63),(R (R Z4384 u90 90) u100 100)⟩,⟨⟨(R u86 (R u82 Z1107 82) 86),Z5650,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7423 u28 28),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 (R u32 Z3268 32) 63),Z4755⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u102 102),(R (R Z5015 u76 76) u100 100),(R (R Z295 u66 66) u102 102),(R (R Z295 u66 66) u102 102)⟩,⟨Z1500,(R Z6116 u88 88),Z1500,Z1500⟩,(R u49 Z2717 49),Z3645⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z5170,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z1990,(R Z6404 u28 28),Z1990,Z1990⟩,(R u113 Z2955 113),Z3885⟩,⟨⟨(R u15 Z762 15),Z5505,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u108 Z2223 108),Z6640,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3194,Z4468⟩,⟨⟨(R Z1180 u88 88),(R (R (R Z5758 u38 38) u100 100) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u113 Z2526 113),(R Z7522 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3324,Z4812⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4871 u38 38) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z5803 u38 38) u102 102),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z7571 u28 28),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3456⟩,⟨⟨(R u68 Z380 68),(R (R Z5064 u38 38) u102 102),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u32 (R (R Z1629 u28 28) u31 31) 32),Z6256,(R u32 (R (R Z1629 u28 28) u31 31) 32),(R u32 (R (R Z1629 u28 28) u31 31) 32)⟩,(R u63 Z2814 63),Z3741⟩,⟨⟨Z686,(R (R Z5283 u38 38) u102 102),Z686,Z686⟩,⟨Z2050,(R Z6478 u28 28),Z2050,Z2050⟩,(R u63 Z3024 63),(R Z4104 u76 76)⟩,⟨⟨Z949,(R (R (R Z5554 u38 38) u90 90) u102 102),Z949,Z949⟩,⟨Z2344,(R Z6956 u88 88),Z2344,Z2344⟩,Z3229,Z4640⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4906 u76 76),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1370,Z5835,Z1370,Z1370⟩,⟨(R u113 Z2624 113),(R Z7667 u28 28),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3547⟩,⟨⟨(R u65 Z441 65),(R Z5109 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1765,Z6316,Z1765,Z1765⟩,Z2872,Z3810⟩,⟨⟨Z720,Z5439,Z720,Z720⟩,⟨(R u106 Z2110 106),Z6524,(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R (R Z3095 u28 28) u44 44),Z4252⟩,⟨⟨(R u82 Z1011 82),(R Z5614 u100 100),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u106 Z2387 106),(R Z7117 u28 28),(R u106 Z2387 106),(R u106 Z2387 106)⟩,(R u127 Z3255 127),(R (R Z4737 u76 76) u90 90)⟩⟩,⟨⟨⟨Z244,(R (R (R (R Z4970 u38 38) u76 76) u90 90) u102 102),Z244,Z244⟩,⟨(R Z1469 u31 31),Z6062,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2678,Z7820,Z2678,Z2678⟩,Z3616⟩,⟨⟨(R u15 Z517 15),(R Z5155 u100 100),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1871,(R Z6360 u88 88),Z1871,Z1871⟩,(R Z2911 u88 88),Z3861⟩,⟨⟨(R u79 Z748 79),(R (R Z5477 u38 38) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6588,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,(R u127 Z3153 127),(R Z4400 u90 90)⟩,⟨⟨(R u86 Z1112 86),(R (R Z5676 u38 38) u102 102),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R Z2476 u44 44),(R (R Z7501 u28 28) u88 88),(R Z2476 u44 44),(R Z2476 u44 44)⟩,(R u63 Z3272 63),Z4760⟩⟩,⟨⟨⟨(R u15 Z315 15),(R (R (R Z5023 u38 38) u76 76) u102 102),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1506,Z6128,Z1506,Z1506⟩,(R u113 Z2732 113),Z3668⟩,⟨⟨Z618,Z5182,Z618,Z618⟩,⟨Z2006,Z6412,Z2006,Z2006⟩,Z2965,Z3992⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R (R (R Z5512 u38 38) u90 90) u102 102),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z2241,Z6668,Z2241,Z2241⟩,Z3199,(R (R (R Z4553 u38 38) u100 100) u102 102)⟩,⟨⟨(R u32 Z1191 32),(R Z5774 u100 100),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u113 Z2531 113),(R Z7532 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3328,(R (R (R Z4817 u38 38) u90 90) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z4875 u38 38) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1298,(R (R Z5807 u38 38) u102 102),Z1298,Z1298⟩,⟨(R u113 Z2575 113),(R Z7634 u28 28),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3465⟩,⟨⟨Z394,Z5090,Z394,Z394⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6272,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u127 Z2837 127),Z3759⟩,⟨⟨Z691,Z5309,Z691,Z691⟩,⟨Z2066,(R Z6488 u28 28),Z2066,Z2066⟩,(R u127 Z3049 127),(R Z4120 u76 76)⟩,⟨⟨(R Z964 u81 81),(R (R (R Z5558 u38 38) u90 90) u102 102),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2351,(R (R Z7083 u28 28) u88 88),Z2351,Z2351⟩,(R u63 Z3235 63),Z4688⟩⟩,⟨⟨⟨(R (R (R u68 (R Z193 u66 66) 68) u76 76) u100 100),(R (R (R Z4928 u38 38) u76 76) u102 102),(R (R (R u68 (R Z193 u66 66) 68) u76 76) u100 100),(R (R (R u68 (R Z193 u66 66) 68) u76 76) u100 100)⟩,⟨Z1392,Z5867,Z1392,Z1392⟩,⟨(R u113 Z2635 113),(R Z7672 u28 28),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3566⟩,⟨⟨(R u65 Z450 65),(R (R Z5118 u38 38) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1788,Z6336,Z1788,Z1788⟩,Z2880,Z3828⟩,⟨⟨(R u15 Z727 15),Z5450,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u106 Z2119 106),Z6540,(R u106 Z2119 106),(R u106 Z2119 106)⟩,(R u108 Z3107 108),(R (R Z4336 u38 38) u102 102)⟩,⟨⟨(R Z1046 u22 22),(R (R Z5621 u38 38) u102 102),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2401,Z7155,Z2401,Z2401⟩,(R u127 Z3259 127),(R Z4745 u76 76)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R (R (R Z4982 u38 38) u76 76) u102 102),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1479,Z6092,Z1479,Z1479⟩,(R Z2694 u100 100),Z3620⟩,⟨⟨(R u15 Z531 15),(R (R Z5160 u38 38) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1896 u38 38),(R Z6378 u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u49 Z2930 49),Z3868⟩,⟨⟨(R u79 Z752 79),Z5484,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u106 Z2187 106),Z6604,(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R u127 Z3164 127),(R Z4420 u90 90)⟩,⟨⟨(R (R u86 Z1126 86) u88 88),Z5702,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨(R u108 Z2491 108),(R (R Z7505 u28 28) u88 88),(R u108 Z2491 108),(R u108 Z2491 108)⟩,(R u127 Z3292 127),Z4767⟩⟩,⟨⟨⟨(R u79 Z331 79),(R (R (R Z5027 u38 38) u76 76) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u32 Z1513 32),Z6144,(R u32 Z1513 32),(R u32 Z1513 32)⟩,(R u113 Z2744 113),Z3690⟩,⟨⟨(R u79 Z645 79),(R Z5212 u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z2027,Z6440,Z2027,Z2027⟩,(R Z2990 u42 42),Z4040⟩,⟨⟨(R u79 Z788 79),(R (R (R Z5523 u38 38) u90 90) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6700,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,Z3213,(R Z4576 u100 100)⟩,⟨⟨(R u32 Z1202 32),(R Z5783 u100 100),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u113 Z2537 113),(R Z7542 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3392,(R Z4823 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4848,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1260,(R (R Z5790 u38 38) u102 102),Z1260,Z1260⟩,⟨(R u49 Z2544 49),(R Z7553 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3432⟩,⟨⟨(R u79 Z346 79),(R Z5048 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1536,Z6164,Z1536,Z1536⟩,(R u86 Z2783 86),Z3704⟩,⟨⟨(R u79 Z657 79),Z5243,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2036,(R Z6452 u28 28),Z2036,Z2036⟩,(R u106 Z3003 106),(R (R Z4068 u76 76) u90 90)⟩,⟨⟨(R u86 (R u82 Z903 82) 86),(R (R Z5543 u90 90) u100 100),(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨Z2318,Z6712,Z2318,Z2318⟩,Z3222,(R (R Z4600 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4893,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R Z1314 u18 18) u28 28),(R (R Z5812 u38 38) u102 102),(R (R Z1314 u18 18) u28 28),(R (R Z1314 u18 18) u28 28)⟩,⟨(R u49 Z2596 49),(R Z7643 u28 28),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3506⟩,⟨⟨(R u1 Z415 1),Z5099,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6294 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u127 Z2849 127),Z3764⟩,⟨⟨Z703,(R Z5423 u90 90),Z703,Z703⟩,⟨(R Z2080 u102 102),Z6500,(R Z2080 u102 102),(R Z2080 u102 102)⟩,(R u127 Z3062 127),Z4140⟩,⟨⟨Z977,(R Z5576 u90 90),Z977,Z977⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z7095 u28 28),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,(R u127 Z3248 127),Z4716⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z4957 u38 38) u76 76) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z6032,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2664,Z7714,Z2664,Z2664⟩,Z3589⟩,⟨⟨(R Z481 u42 42),Z5135,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R Z1814 u100 100),Z6348,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2897,Z3842⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z5465 u100 100),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6562,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,Z3119,Z4368⟩,⟨⟨(R u86 Z1057 86),Z5639,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7340 u28 28),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u63 Z3265 63),(R Z4750 u76 76)⟩⟩,⟨⟨⟨(R u86 Z276 86),(R Z4999 u76 76),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1496,Z6110,Z1496,Z1496⟩,(R u49 Z2706 49),Z3639⟩,⟨⟨(R u79 Z557 79),Z5166,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1923,(R Z6398 u88 88),Z1923,Z1923⟩,(R u113 Z2947 113),Z3881⟩,⟨⟨(R u15 Z759 15),Z5502,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2214 u44 44),Z6624,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3183,Z4456⟩,⟨⟨(R Z1176 u88 88),(R (R (R Z5755 u38 38) u100 100) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u49 Z2520 49),(R (R Z7511 u28 28) u88 88),(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3318,Z4809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4867 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z5794 u38 38) u102 102),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u113 Z2568 113),(R Z7564 u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3439⟩,⟨⟨Z369,(R Z5054 u76 76),Z369,Z369⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6246 u28 28),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u86 Z2797 86),Z3722⟩,⟨⟨Z669,(R (R Z5277 u38 38) u102 102),Z669,Z669⟩,⟨Z2047,(R Z6460 u28 28),Z2047,Z2047⟩,Z3018,(R (R (R Z4088 u38 38) u76 76) u102 102)⟩,⟨⟨Z940,(R (R Z5550 u90 90) u100 100),Z940,Z940⟩,⟨Z2341,(R Z6949 u88 88),Z2341,Z2341⟩,Z3226,(R (R Z4617 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4901,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R Z5816 u38 38) u102 102),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u113 Z2621 113),(R Z7653 u28 28),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3524⟩,⟨⟨(R u65 Z434 65),(R (R Z5105 u90 90) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1736 u42 42),Z6308,(R Z1736 u42 42),(R Z1736 u42 42)⟩,Z2859,Z3773⟩,⟨⟨Z717,(R Z5430 u90 90),Z717,Z717⟩,⟨(R Z2104 u42 42),Z6512,(R Z2104 u42 42),(R Z2104 u42 42)⟩,Z3082,Z4176⟩,⟨⟨(R u68 Z1004 68),(R (R (R Z5608 u38 38) u100 100) u102 102),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u106 Z2381 106),(R Z7111 u28 28),(R u106 Z2381 106),(R u106 Z2381 106)⟩,(R u127 Z3252 127),Z4732⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4964 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1447,(R Z6054 u28 28),Z1447,Z1447⟩,⟨Z2668,Z7781,Z2668,Z2668⟩,Z3613⟩,⟨⟨(R (R (R Z506 u66 66) u76 76) u90 90),(R Z5152 u100 100),(R (R (R Z506 u66 66) u76 76) u90 90),(R (R (R Z506 u66 66) u76 76) u90 90)⟩,⟨Z1821,(R (R Z6355 u28 28) u88 88),Z1821,Z1821⟩,(R Z2908 u88 88),Z3854⟩,⟨⟨(R u79 Z745 79),(R (R Z5473 u38 38) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u106 Z2171 106),Z6572,(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u63 Z3140 63),(R (R (R Z4388 u38 38) u90 90) u102 102)⟩,⟨⟨(R u86 (R u82 Z1108 82) 86),Z5651,(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2454,(R Z7427 u28 28),Z2454,Z2454⟩,(R u63 Z3269 63),Z4756⟩⟩,⟨⟨⟨Z300,(R (R Z5017 u76 76) u100 100),Z300,Z300⟩,⟨(R u32 Z1501 32),Z6120,(R u32 Z1501 32),(R u32 Z1501 32)⟩,(R u49 Z2719 49),Z3661⟩,⟨⟨(R (R (R Z589 u4 4) u28 28) u44 44),Z5171,(R (R (R Z589 u4 4) u28 28) u44 44),(R (R (R Z589 u4 4) u28 28) u44 44)⟩,⟨Z2001,Z6407,Z2001,Z2001⟩,(R u113 Z2956 113),Z3886⟩,⟨⟨(R u15 Z763 15),Z5506,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u108 Z2224 108),Z6644,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3195,Z4500⟩,⟨⟨Z1181,(R (R (R Z5759 u38 38) u100 100) u102 102),Z1181,Z1181⟩,⟨(R u113 Z2527 113),(R Z7524 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3325,(R Z4813 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R (R Z4872 u38 38) u102 102),(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R Z1287 u81 81),(R (R Z5804 u38 38) u102 102),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u113 Z2572 113),(R Z7575 u28 28),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3458⟩,⟨⟨(R u68 Z386 68),Z5070,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R u32 (R Z1630 u31 31) 32),Z6260,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,(R u63 Z2815 63),Z3746⟩,⟨⟨Z688,(R (R Z5284 u38 38) u102 102),Z688,Z688⟩,⟨(R Z2053 u38 38),(R Z6482 u28 28),(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R u63 Z3025 63),(R Z4108 u76 76)⟩,⟨⟨Z950,(R (R (R Z5555 u38 38) u90 90) u102 102),Z950,Z950⟩,⟨Z2345,(R Z6972 u28 28),Z2345,Z2345⟩,(R u63 Z3232 63),Z4648⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u76 76),(R (R (R Z4912 u38 38) u76 76) u102 102),(R (R u68 (R Z188 u66 66) 68) u76 76),(R (R u68 (R Z188 u66 66) 68) u76 76)⟩,⟨Z1388,Z5836,Z1388,Z1388⟩,⟨(R u113 Z2632 113),(R Z7669 u28 28),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3553⟩,⟨⟨(R u65 Z446 65),(R Z5110 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1770,Z6320,Z1770,Z1770⟩,Z2875,Z3813⟩,⟨⟨Z721,Z5442,Z721,Z721⟩,⟨(R u106 Z2112 106),Z6528,(R u106 Z2112 106),(R u106 Z2112 106)⟩,(R (R Z3096 u28 28) u44 44),(R Z4316 u90 90)⟩,⟨⟨(R u82 (R u68 Z1012 68) 82),(R Z5615 u100 100),(R u82 (R u68 Z1012 68) 82),(R u82 (R u68 Z1012 68) 82)⟩,⟨Z2390,Z7127,Z2390,Z2390⟩,(R u127 Z3256 127),(R (R Z4741 u76 76) u100 100)⟩⟩,⟨⟨⟨Z247,(R (R Z4975 u76 76) u90 90),Z247,Z247⟩,⟨(R Z1470 u31 31),Z6064,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2680,Z7831,Z2680,Z2680⟩,Z3617⟩,⟨⟨(R u15 Z518 15),(R Z5156 u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1885,(R Z6362 u88 88),Z1885,Z1885⟩,Z2912,Z3863⟩,⟨⟨(R u79 Z749 79),(R (R Z5478 u38 38) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6592,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,(R u127 Z3154 127),(R Z4404 u90 90)⟩,⟨⟨(R u86 (R u82 Z1119 82) 86),(R (R Z5677 u38 38) u102 102),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨(R Z2477 u44 44),(R (R Z7502 u28 28) u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u63 (R u32 Z3273 32) 63),Z4764⟩⟩,⟨⟨⟨(R u15 Z318 15),(R (R (R Z5024 u38 38) u76 76) u102 102),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1507,Z6132,Z1507,Z1507⟩,(R u113 Z2738 113),Z3680⟩,⟨⟨(R u15 Z621 15),Z5187,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z2009,Z6416,Z2009,Z2009⟩,Z2978,(R Z3996 u90 90)⟩,⟨⟨(R u15 Z767 15),(R Z5518 u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6672,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,Z3200,(R (R (R Z4556 u38 38) u100 100) u102 102)⟩,⟨⟨Z1192,(R Z5777 u100 100),Z1192,Z1192⟩,⟨(R u113 Z2532 113),(R Z7533 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3372,(R Z4818 u90 90)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4877,Z88,Z88⟩,⟨Z1307,(R (R Z5808 u38 38) u102 102),Z1307,Z1307⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z7636 u28 28),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3467⟩,⟨⟨(R u68 Z397 68),(R Z5092 u100 100),(R u68 Z397 68),(R u68 Z397 68)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6280,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u127 Z2840 127),Z3760⟩,⟨⟨Z692,(R Z5418 u90 90),Z692,Z692⟩,⟨Z2076,(R Z6490 u28 28),Z2076,Z2076⟩,(R u127 Z3051 127),Z4129⟩,⟨⟨(R Z966 u81 81),(R Z5560 u90 90),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2352,(R Z7084 u88 88),Z2352,Z2352⟩,(R u63 Z3237 63),Z4692⟩⟩,⟨⟨⟨Z194,(R (R Z4952 u76 76) u90 90),Z194,Z194⟩,⟨Z1393,Z5869,Z1393,Z1393⟩,⟨(R u113 Z2636 113),(R Z7675 u28 28),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3572⟩,⟨⟨(R u65 Z452 65),Z5124,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1808,Z6338,Z1808,Z1808⟩,Z2883,Z3829⟩,⟨⟨(R u15 Z728 15),Z5451,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2125,Z6544,Z2125,Z2125⟩,(R u108 Z3109 108),Z4348⟩,⟨⟨(R Z1048 u22 22),(R (R Z5622 u38 38) u102 102),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7308 u28 28) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3260 127),(R Z4746 u76 76)⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),(R Z4987 u76 76),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1482,Z6096,Z1482,Z1482⟩,(R Z2697 u100 100),Z3632⟩,⟨⟨(R u79 Z550 79),(R (R Z5161 u38 38) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1918 u102 102),(R Z6380 u88 88),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u49 Z2932 49),Z3874⟩,⟨⟨(R u79 Z753 79),Z5486,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2189,Z6608,Z2189,Z2189⟩,(R u127 Z3165 127),Z4424⟩,⟨⟨Z1129,Z5704,Z1129,Z1129⟩,⟨(R u108 Z2497 108),(R (R Z7506 u28 28) u88 88),(R u108 Z2497 108),(R u108 Z2497 108)⟩,(R u127 Z3293 127),(R (R Z4775 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u79 Z334 79),(R (R (R Z5028 u38 38) u76 76) u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u32 Z1516 32),Z6148,(R u32 Z1516 32),(R u32 Z1516 32)⟩,(R u113 Z2745 113),Z3691⟩,⟨⟨(R u79 Z646 79),(R (R Z5213 u38 38) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z2028,Z6444,Z2028,Z2028⟩,Z2992,Z4044⟩,⟨⟨(R u79 Z793 79),(R Z5528 u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6702,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,Z3217,(R Z4580 u100 100)⟩,⟨⟨(R Z1205 u22 22),(R Z5784 u100 100),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z7543 u88 88),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3395,(R Z4825 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4859 u38 38) u100 100) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1274,(R (R Z5791 u38 38) u102 102),Z1274,Z1274⟩,⟨(R u49 Z2546 49),(R Z7561 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3433⟩,⟨⟨Z353,(R Z5051 u76 76),Z353,Z353⟩,⟨(R u86 Z1546 86),Z6168,(R u86 Z1546 86),(R u86 Z1546 86)⟩,(R u86 Z2788 86),Z3716⟩,⟨⟨(R u79 Z658 79),Z5254,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z2037,(R Z6454 u28 28),Z2037,Z2037⟩,(R u106 Z3005 106),(R Z4072 u76 76)⟩,⟨⟨(R (R u82 (R (R Z914 u66 66) u81 81) 82) u90 90),(R (R Z5545 u90 90) u100 100),(R (R u82 (R (R Z914 u66 66) u81 81) 82) u90 90),(R (R u82 (R (R Z914 u66 66) u81 81) 82) u90 90)⟩,⟨Z2319,(R Z6887 u88 88),Z2319,Z2319⟩,Z3223,(R (R Z4608 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4898,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1341,(R (R Z5813 u38 38) u102 102),Z1341,Z1341⟩,⟨(R u49 Z2597 49),(R Z7645 u28 28),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3510⟩,⟨⟨(R u1 Z423 1),Z5100,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6296 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u127 Z2850 127),Z3765⟩,⟨⟨Z709,(R Z5425 u90 90),Z709,Z709⟩,⟨(R Z2081 u100 100),Z6504,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u127 Z3063 127),(R Z4152 u100 100)⟩,⟨⟨(R (R Z995 u4 4) u28 28),(R Z5581 u90 90),(R (R Z995 u4 4) u28 28),(R (R Z995 u4 4) u28 28)⟩,⟨(R u106 Z2375 106),(R Z7107 u28 28),(R u106 Z2375 106),(R u106 Z2375 106)⟩,(R u127 Z3249 127),Z4720⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4958 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1444 u76 76) u90 90),Z6040,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2665,Z7740,Z2665,Z2665⟩,Z3591⟩,⟨⟨(R Z483 u42 42),Z5137,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R Z1815 u100 100),(R Z6350 u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2899,Z3845⟩,⟨⟨(R u79 Z742 79),(R Z5469 u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6564,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,Z3124,(R Z4372 u90 90)⟩,⟨⟨Z1063,Z5640,Z1063,Z1063⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7399 u28 28) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3266 63),Z4753⟩⟩,⟨⟨⟨(R u86 Z281 86),(R (R (R (R Z5012 u38 38) u76 76) u100 100) u102 102),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1497,Z6112,Z1497,Z1497⟩,(R u49 Z2707 49),Z3641⟩,⟨⟨(R Z562 u76 76),Z5167,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1977,(R Z6400 u88 88),Z1977,Z1977⟩,(R u113 Z2952 113),Z3882⟩,⟨⟨(R u15 Z760 15),Z5503,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u108 Z2217 108),Z6628,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3184,Z4460⟩,⟨⟨(R Z1177 u88 88),(R (R (R Z5756 u38 38) u100 100) u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u49 Z2524 49),(R Z7515 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3319,Z4810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4868 u38 38) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z5795 u38 38) u102 102),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u113 Z2569 113),(R Z7565 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3452⟩,⟨⟨(R Z375 u4 4),(R Z5055 u76 76),(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6248 u28 28),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R Z2800 u102 102),Z3724⟩,⟨⟨Z671,(R (R Z5281 u38 38) u102 102),Z671,Z671⟩,⟨Z2048,(R Z6466 u28 28),Z2048,Z2048⟩,(R u63 Z3019 63),(R Z4092 u76 76)⟩,⟨⟨Z941,(R (R (R Z5551 u38 38) u90 90) u102 102),Z941,Z941⟩,⟨Z2342,(R Z6952 u88 88),Z2342,Z2342⟩,Z3227,Z4628⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4902,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1366 u28 28) u31 31),Z5824,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u113 Z2622 113),(R Z7657 u28 28),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3525⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5106 u38 38) u90 90) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6310,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,Z2866,Z3774⟩,⟨⟨Z718,(R Z5433 u100 100),Z718,Z718⟩,⟨(R Z2107 u42 42),Z6520,(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R Z3093 u28 28),Z4184⟩,⟨⟨(R u68 Z1006 68),(R Z5611 u100 100),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2384,(R Z7115 u28 28),Z2384,Z2384⟩,(R u127 Z3253 127),(R Z4733 u76 76)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4965 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1452,(R Z6056 u28 28),Z1452,Z1452⟩,⟨Z2670,Z7795,Z2670,Z2670⟩,Z3614⟩,⟨⟨Z512,(R Z5153 u100 100),Z512,Z512⟩,⟨Z1824,(R (R Z6356 u28 28) u88 88),Z1824,Z1824⟩,(R Z2909 u88 88),Z3858⟩,⟨⟨(R u79 Z746 79),(R (R Z5475 u38 38) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u108 (R u106 Z2173 106) 108),Z6576,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,(R u127 Z3151 127),(R Z4389 u90 90)⟩,⟨⟨(R u86 (R u82 Z1109 82) 86),(R (R (R Z5663 u38 38) u100 100) u102 102),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z2470,(R Z7431 u28 28),Z2470,Z2470⟩,(R u63 Z3270 63),(R Z4758 u100 100)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R Z5018 u76 76) u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u32 Z1503 32),(R Z6122 u28 28),(R u32 Z1503 32),(R u32 Z1503 32)⟩,(R u113 Z2727 113),Z3665⟩,⟨⟨(R (R (R Z590 u4 4) u28 28) u44 44),Z5178,(R (R (R Z590 u4 4) u28 28) u44 44),(R (R (R Z590 u4 4) u28 28) u44 44)⟩,⟨Z2002,Z6408,Z2002,Z2002⟩,(R u113 Z2958 113),(R Z3976 u76 76)⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z5507,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u108 Z2225 108),Z6660,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3196,Z4504⟩,⟨⟨(R u32 Z1187 32),(R (R (R Z5760 u38 38) u100 100) u102 102),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u113 Z2528 113),(R Z7528 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3326,(R Z4814 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z4873 u38 38) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1294,(R (R Z5805 u38 38) u102 102),Z1294,Z1294⟩,⟨(R u113 Z2573 113),(R Z7577 u28 28),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3460⟩,⟨⟨(R u68 Z390 68),(R Z5088 u90 90),(R u68 Z390 68),(R u68 Z390 68)⟩,⟨(R u32 (R (R Z1631 u28 28) u31 31) 32),Z6264,(R u32 (R (R Z1631 u28 28) u31 31) 32),(R u32 (R (R Z1631 u28 28) u31 31) 32)⟩,(R u63 Z2826 63),Z3756⟩,⟨⟨Z689,Z5307,Z689,Z689⟩,⟨Z2064,(R Z6484 u28 28),Z2064,Z2064⟩,(R u63 Z3037 63),(R Z4112 u76 76)⟩,⟨⟨Z951,(R (R (R Z5556 u38 38) u90 90) u102 102),Z951,Z951⟩,⟨Z2347,(R Z6973 u28 28),Z2347,Z2347⟩,(R u63 Z3233 63),Z4680⟩⟩,⟨⟨⟨(R (R (R u68 (R Z189 u66 66) 68) u76 76) u100 100),(R Z4917 u76 76),(R (R (R u68 (R Z189 u66 66) 68) u76 76) u100 100),(R (R (R u68 (R Z189 u66 66) 68) u76 76) u100 100)⟩,⟨Z1389,Z5853,Z1389,Z1389⟩,⟨(R u113 Z2633 113),(R Z7670 u28 28),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3560⟩,⟨⟨(R u65 Z447 65),(R Z5111 u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1774,Z6326,Z1774,Z1774⟩,Z2876,Z3817⟩,⟨⟨Z722,(R (R Z5445 u38 38) u102 102),Z722,Z722⟩,⟨(R u106 Z2115 106),Z6532,(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R (R Z3097 u28 28) u44 44),Z4320⟩,⟨⟨Z1023,(R (R Z5619 u38 38) u102 102),Z1023,Z1023⟩,⟨(R u106 Z2393 106),Z7130,(R u106 Z2393 106),(R u106 Z2393 106)⟩,(R u127 Z3257 127),(R (R (R Z4742 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R Z268 u22 22),(R (R Z4976 u76 76) u90 90),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1471 u31 31),Z6088,(R Z1471 u31 31),(R Z1471 u31 31)⟩,Z2686,Z3618⟩,⟨⟨(R u15 Z519 15),(R (R Z5157 u38 38) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1893 u38 38),(R Z6364 u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u49 Z2920 49),Z3864⟩,⟨⟨(R u79 Z750 79),(R (R Z5479 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6596,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,(R u127 Z3162 127),(R Z4408 u90 90)⟩,⟨⟨(R u86 (R u82 Z1120 82) 86),(R (R Z5678 u38 38) u102 102),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z2478,(R (R Z7503 u28 28) u88 88),Z2478,Z2478⟩,(R u63 (R u32 Z3274 32) 63),Z4765⟩⟩,⟨⟨⟨(R u15 Z320 15),(R (R (R Z5025 u38 38) u76 76) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1510,Z6136,Z1510,Z1510⟩,(R u113 Z2739 113),Z3684⟩,⟨⟨(R u15 Z622 15),Z5190,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z2024,Z6436,Z2024,Z2024⟩,(R Z2986 u42 42),Z4028⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z5520 u90 90),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6692,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,Z3203,(R Z4560 u100 100)⟩,⟨⟨(R u32 Z1199 32),(R Z5781 u100 100),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u113 Z2534 113),(R Z7535 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3378,(R Z4820 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4881,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1309 u18 18) u28 28),(R (R Z5809 u38 38) u102 102),(R (R Z1309 u18 18) u28 28),(R (R Z1309 u18 18) u28 28)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z7640 u28 28),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3498⟩,⟨⟨(R Z403 u88 88),(R (R Z5093 u38 38) u102 102),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6284,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u127 Z2841 127),Z3761⟩,⟨⟨Z694,(R Z5419 u90 90),Z694,Z694⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z6492 u28 28),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,(R u127 Z3056 127),Z4131⟩,⟨⟨(R Z967 u81 81),(R Z5562 u90 90),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2358,(R Z7085 u88 88),Z2358,Z2358⟩,(R u63 Z3238 63),Z4696⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4953 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1429,Z5870,Z1429,Z1429⟩,⟨Z2645,(R Z7682 u28 28),Z2645,Z2645⟩,Z3574⟩,⟨⟨Z459,(R (R Z5129 u38 38) u102 102),Z459,Z459⟩,⟨Z1810,Z6340,Z1810,Z1810⟩,Z2884,Z3830⟩,⟨⟨(R u15 Z731 15),Z5452,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2135,Z6548,Z2135,Z2135⟩,(R u108 Z3113 108),Z4356⟩,⟨⟨(R u86 Z1051 86),(R (R Z5623 u38 38) u102 102),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7316 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3261 127),(R Z4747 u76 76)⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),(R Z4988 u76 76),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1490,Z6098,Z1490,Z1490⟩,(R Z2698 u100 100),Z3633⟩,⟨⟨(R u79 Z551 79),(R (R Z5162 u38 38) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1919 u102 102),(R Z6388 u88 88),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u113 Z2940 113),Z3875⟩,⟨⟨(R u79 Z754 79),Z5495,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2209,Z6616,Z2209,Z2209⟩,(R u127 Z3166 127),(R Z4432 u100 100)⟩,⟨⟨Z1130,Z5705,Z1130,Z1130⟩,⟨(R u108 Z2498 108),(R (R Z7508 u28 28) u88 88),(R u108 Z2498 108),(R u108 Z2498 108)⟩,(R u127 Z3295 127),(R Z4799 u90 90)⟩⟩,⟨⟨⟨(R u79 Z335 79),(R Z5032 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1519,Z6156,Z1519,Z1519⟩,Z2753,Z3697⟩,⟨⟨(R u79 Z647 79),Z5218,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z2029,Z6448,Z2029,Z2029⟩,(R u106 Z2994 106),Z4048⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5529 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2300,Z6704,Z2300,Z2300⟩,Z3219,(R Z4584 u100 100)⟩,⟨⟨Z1235,(R Z5785 u100 100),Z1235,Z1235⟩,⟨Z2541,(R Z7549 u88 88),Z2541,Z2541⟩,Z3397,(R (R Z4829 u38 38) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20857 ok20857)
