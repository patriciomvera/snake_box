import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s38948 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244397) (lf 945864778902454332) (lf 57349)) (node (lf 127005875314855) (lf 1080962874132037678) (lf 127005875314855) (lf 127005875314855)) (node (lf 1053955576127045770) (lf 891817741928415288) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8255348851) (lf 9002893894868871446548) (lf 8255348851) (lf 8255348851))) (node (node (lf 1269899) (lf 786499) (lf 8117513262709334491216) (lf 1269899)) (node (lf 15906218155) (lf 13825409102) (lf 15906218155) (lf 15906218155)) (node (lf 2007261) (lf 936859785985917002) (lf 2007261) (lf 2007261)) (node (lf 16846250203) (lf 7748515306650433257508) (lf 16846250203) (lf 16846250203))) (node (node (lf 29139004497941) (lf 1134999473395925016) (lf 29139004497941) (lf 29139004497941)) (node (lf 64324987297813) (lf 122610311200776) (lf 64324987297813) (lf 64324987297813)) (node (lf 843843) (lf 882796790993436680) (lf 843843) (lf 843843)) (node (lf 3252619) (lf 8707854085975643488294) (lf 3252619) (lf 3252619))) (node (node (lf 270351) (lf 8855247895680004816936) (lf 270351) (lf 270351)) (node (lf 138001260109995) (lf 1098983323445657636) (lf 138001260109995) (lf 138001260109995)) (node (lf 16846266603) (lf 129749620686856) (lf 16846266603) (lf 16846266603)) (node (lf 3440955) (lf 8707746006181656166450) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335431) (lf 3506553) (lf 120953259130940) (lf 1335431)) (node (lf 31338833174537) (lf 113257751363630) (lf 31338833174537) (lf 31338833174537)) (node (lf 1695823) (lf 108864469516348) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 9003074038853966594068) (lf 2007157) (lf 2007157))) (node (node (lf 85771571773572) (lf 6641584550441164013584) (lf 85771571773572) (lf 85771571773572)) (node (lf 3020234769) (lf 16912449656) (lf 3020234769) (lf 3020234769)) (node (lf 67626072694811) (lf 1062972121565462608) (lf 67626072694811) (lf 67626072694811)) (node (lf 114852675792889672121417788) (lf 8117513238520078680100) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5838675991) (lf 16912449560) (lf 5838675991) (lf 5838675991)) (node (lf 1499191) (lf 1004400583371014164) (lf 1499191) (lf 1499191)) (node (lf 1990819) (lf 1098971775351734280) (lf 1990819) (lf 1990819)) (node (lf 3326229) (lf 8707691958588081111082) (lf 3326229) (lf 3326229))) (node (node (lf 1564815) (lf 927833888658145320) (lf 1564815) (lf 1564815)) (node (lf 68723570810909) (lf 945860936248999974) (lf 68723570810909) (lf 68723570810909)) (node (lf 8389500973) (lf 8707610881700160389140) (lf 8389500973) (lf 8389500973)) (node (lf 3211591) (lf 1062947375842918450) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1613957) (lf 1080943082922598416) (lf 8707773037675025088580) (lf 1613957)) (node (lf 11342758052) (lf 138550545711156) (lf 11342758052) (lf 11342758052)) (node (lf 62128917192783) (lf 134155384815676) (lf 62128917192783) (lf 62128917192783)) (node (lf 16443547829) (lf 765702103586127908) (lf 16443547829) (lf 16443547829))) (node (node (lf 13892706439) (lf 79171280027664) (lf 13892706439) (lf 13892706439)) (node (lf 100617462112403) (lf 138546787582048) (lf 100617462112403) (lf 100617462112403)) (node (lf 68725987057755) (lf 129755190755432) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056887) (lf 8117369124431514189862) (lf 1056887) (lf 1056887))) (node (node (lf 6107389979) (lf 9297969746852769595420) (lf 6107389979) (lf 6107389979)) (node (lf 9076653869361651925158) (lf 105013293416468) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16443547845) (lf 1062950674377408520) (lf 16443547845) (lf 16443547845)) (node (lf 3227941) (lf 8117459198623085019178) (lf 3227941) (lf 3227941))) (node (node (lf 1351843) (lf 98967589650476) (lf 1351843) (lf 1351843)) (node (lf 1630403) (lf 891817740988891178) (lf 1630403) (lf 1630403)) (node (lf 7584211051) (lf 7231925398996240449556) (lf 7584211051) (lf 7584211051)) (node (lf 3342675) (lf 882806689014251576) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13745036271623) (lf 1135001672419401772) (lf 8117504250012521594950) (lf 13745036271623)) (node (lf 1053944578930204834) (lf 138550679928886) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 12470512453668770955282) (lf 1062957277017636932) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13872528070710259515448) (lf 8117396144929766834212) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5570256915) (lf 8855419019271705673744) (lf 5570256915) (lf 5570256915)) (node (lf 64325255864371) (lf 105015708942344) (lf 64325255864371) (lf 64325255864371)) (node (lf 778331) (lf 1098959680723648520) (lf 778331) (lf 778331)) (node (lf 1958079) (lf 990883183661121574) (lf 1958079) (lf 1958079))) (node (node (lf 51129505521685) (lf 6641602578033813061672) (lf 51129505521685) (lf 51129505521685)) (node (lf 101717107974313) (lf 882810541331480612) (lf 101717107974313) (lf 101717107974313)) (node (lf 66528037642343) (lf 1062957271447273480) (lf 66528037642343) (lf 66528037642343)) (node (lf 3506479) (lf 7231952437086679138354) (lf 3506479) (lf 3506479))) (node (node (lf 99517413499013) (lf 11543511084) (lf 99517413499013) (lf 99517413499013)) (node (lf 14027382981) (lf 891817741525762098) (lf 14027382981) (lf 14027382981)) (node (lf 70926084186217) (lf 8707691946493453205524) (lf 70926084186217) (lf 70926084186217)) (node (lf 3473761) (lf 9002947957855609290808) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 90119) (lf 3285391) (lf 1098987168514752572) (lf 90119)) (node (lf 1035927981128999074) (lf 100063611633710) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 6241787979) (lf 936853738202202168) (lf 6241787979) (lf 6241787979)) (node (lf 8255332403) (lf 8117477200926966628372) (lf 8255332403) (lf 8255332403))) (node (node (lf 13624270987) (lf 1335416) (lf 8707854109065387671632) (lf 13624270987)) (node (lf 3154468879) (lf 16107044950) (lf 3154468879) (lf 3154468879)) (node (lf 2007189) (lf 111063493050442) (lf 2007189) (lf 2007189)) (node (lf 2072701) (lf 9002893903664964468772) (lf 2072701) (lf 2072701))) (node (node (lf 10182836929063844724740) (lf 1135001672419213336) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 99517816152213) (lf 129757338238984) (lf 99517816152213) (lf 99517816152213)) (node (lf 1892581) (lf 91266444738568) (lf 1892581) (lf 1892581)) (node (lf 3326211) (lf 801734196187250730) (lf 3326211) (lf 3326211))) (node (node (lf 86441664369572614215221262) (lf 102265856147496) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1126004372998078634) (lf 860285396503117862) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16040943787) (lf 6567779561946705330196) (lf 16040943787) (lf 16040943787)) (node (lf 3244349) (lf 8707773027779420438578) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1597579) (lf 3391869) (lf 134148204068924) (lf 1597579)) (node (lf 2751766537) (lf 138546787385390) (lf 2751766537) (lf 2751766537)) (node (lf 114912858300615) (lf 115461539381308) (lf 114912858300615) (lf 114912858300615)) (node (lf 13724936103172250681444) (lf 7231871364596804927524) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 94568470151300) (lf 756683908678221840) (lf 94568470151300) (lf 94568470151300)) (node (lf 1369119578441187344) (lf 113257751511118) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 138003542139083) (lf 1004423677276291154) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067180253) (lf 1062939679261524004) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 100065692762246) (lf 8043537106642709839900) (lf 100065692762246) (lf 100065692762246)) (node (lf 93696104730989123407855638) (lf 122605479100436) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7852597349) (lf 936846584397053960) (lf 7852597349) (lf 7852597349)) (node (lf 3244315) (lf 936842186350624810) (lf 3244315) (lf 3244315))) (node (node (lf 2214830105) (lf 981877084186689576) (lf 2214830105) (lf 2214830105)) (node (lf 95509714816837451367415836) (lf 105014501376038) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 139104127639725) (lf 765693304540315668) (lf 139104127639725) (lf 139104127639725)) (node (lf 3375437) (lf 891813885987225656) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1006706695) (lf 10940022812) (lf 9002947964452679057476) (lf 1006706695)) (node (lf 1400875) (lf 981883681256456244) (lf 1400875) (lf 1400875)) (node (lf 6510223377) (lf 1004413780731969604) (lf 6510223377) (lf 6510223377)) (node (lf 8121147495) (lf 801730897652367396) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214731785) (lf 100065222246416) (lf 2214731785) (lf 2214731785)) (node (lf 102816619585683) (lf 107764958093380) (lf 102816619585683) (lf 102816619585683)) (node (lf 68725718605853) (lf 1099008064269221996) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105595) (lf 828753594928267302) (lf 2105595) (lf 2105595))) (node (node (lf 12550643867) (lf 113260167282716) (lf 12550643867) (lf 12550643867)) (node (lf 1515577) (lf 1098983322371915796) (lf 1515577) (lf 1515577)) (node (lf 1892455) (lf 111055640952840) (lf 1892455) (lf 1892455)) (node (lf 3162407) (lf 9002920928561263624234) (lf 3162407) (lf 3162407))) (node (node (lf 1351717) (lf 6863008545114027376684) (lf 1351717) (lf 1351717)) (node (lf 1459221259480481796) (lf 990896932791222314) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449731119) (lf 7748434233061047418900) (lf 7449731119) (lf 7449731119)) (node (lf 3490135) (lf 7674737348549831868472) (lf 3490135) (lf 3490135)))) (node (node (node (lf 79790579942186610048679940) (lf 12080930868) (lf 8707854103567829532742) (lf 79790579942186610048679940)) (node (lf 3020251173) (lf 12483035194) (lf 3020251173) (lf 3020251173)) (node (lf 1089990970752647314) (lf 1099000917779185732) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2056315) (lf 882795691481989156) (lf 2056315) (lf 2056315))) (node (node (lf 12013707411) (lf 1134986279256850448) (lf 12013707411) (lf 12013707411)) (node (lf 29140480991253) (lf 14965768200) (lf 29140480991253) (lf 29140480991253)) (node (lf 1827023) (lf 828752495148040200) (lf 1827023) (lf 1827023)) (node (lf 8658067569) (lf 7305793449980110340134) (lf 8658067569) (lf 8658067569))) (node (node (lf 85837127663781805736280084) (lf 810740295393460264) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 101717040857256) (lf 909832139095752740) (lf 101717040857256) (lf 101717040857256)) (node (lf 66528037642281) (lf 1062960569982205960) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162419) (lf 891810587452342322) (lf 3162419) (lf 3162419))) (node (node (lf 8412490009117514285188) (lf 927836087681400876) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13960265924) (lf 945860937054306354) (lf 13960265924) (lf 13960265924)) (node (lf 8657969257) (lf 909808493555843092) (lf 8657969257) (lf 8657969257)) (node (lf 3162467) (lf 1062950674377801784) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195253) (lf 1062960569982206012) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 13825065006) (lf 1384489) (lf 1384489)) (node (lf 7315628107) (lf 1004423675531460664) (lf 7315628107) (lf 7315628107)) (node (lf 16443662547) (lf 8117504222524730900500) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537279627) (lf 16913031292) (lf 9003074071839315427408) (lf 10537279627)) (node (lf 61026049777679) (lf 131956025983066) (lf 61026049777679) (lf 61026049777679)) (node (lf 16443285653) (lf 1098989372571549770) (lf 16443285653) (lf 16443285653)) (node (lf 70926889558077) (lf 9002902910864219226148) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 10537312403) (lf 1135006070465789976) (lf 10537312403) (lf 10537312403)) (node (lf 134702591025317) (lf 134155384815624) (lf 134702591025317) (lf 134702591025317)) (node (lf 1925351) (lf 828755793682972680) (lf 1925351) (lf 1925351)) (node (lf 3260681) (lf 9002812842170206535722) (lf 3260681) (lf 3260681))) (node (node (lf 1564833) (lf 837761897721184296) (lf 1564833) (lf 1564833)) (node (lf 33539064504365) (lf 105014501015590) (lf 33539064504365) (lf 33539064504365)) (node (lf 9224444023324234301610) (lf 7305649324896429572116) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3547567) (lf 936846586007912498) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409359877) (lf 3359103) (lf 8117459212916736180292) (lf 1409359877)) (node (lf 57727112224777) (lf 9297978767246163886132) (lf 57727112224777) (lf 57727112224777)) (node (lf 8191291231262545068174) (lf 120952655151164) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13724936101522781798452) (lf 6789167521225479897124) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5301723147) (lf 94567664025616) (lf 5301723147) (lf 5301723147)) (node (lf 1466419) (lf 1135026961187029078) (lf 1466419) (lf 1466419)) (node (lf 120410684874907) (lf 1098993770618060882) (lf 120410684874907) (lf 120410684874907)) (node (lf 139104664527069) (lf 7305676356389798494246) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10330428900450345598996) (lf 94568469331996) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 135802102669491) (lf 1004411578487455764) (lf 135802102669491) (lf 135802102669491)) (node (lf 7315693637) (lf 1062947375842476040) (lf 7315693637) (lf 7315693637)) (node (lf 3522845) (lf 1098971775351881770) (lf 3522845) (lf 3522845))) (node (node (lf 6509830169) (lf 92367030583336) (lf 6509830169) (lf 6509830169)) (node (lf 516143) (lf 1098983323579875366) (lf 516143) (lf 516143)) (node (lf 139104127590573) (lf 7674611227969055965204) (lf 139104127590573) (lf 139104127590573)) (node (lf 3408207) (lf 101162049568824) (lf 3408207) (lf 3408207)))) (node (node (node (lf 2617368583) (lf 11275624488) (lf 990899677141106756) (lf 2617368583)) (node (lf 90068884478223274941366282) (lf 9298239976024551850036) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448465) (lf 1004418178778546244) (lf 14027448465) (lf 14027448465)) (node (lf 16577880247) (lf 8117369123332002562084) (lf 16577880247) (lf 16577880247))) (node (node (lf 14027071633) (lf 9664380944) (lf 14027071633) (lf 14027071633)) (node (lf 8929061901273753084066) (lf 122605478772744) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8389369885) (lf 801722100888010760) (lf 8389369885) (lf 8389369885)) (node (lf 2105535) (lf 7674674288259443916838) (lf 2105535) (lf 2105535))) (node (node (lf 12550627467) (lf 131951865233436) (lf 12550627467) (lf 12550627467)) (node (lf 31339772715033) (lf 860280998322323492) (lf 31339772715033) (lf 31339772715033)) (node (lf 7047274535) (lf 6979813384) (lf 7047274535) (lf 7047274535)) (node (lf 3326247) (lf 9002947950159027896362) (lf 3326247) (lf 3326247))) (node (node (lf 88255274414891845003001860) (lf 9297978762848117375020) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 47834057990151) (lf 1062972119015325738) (lf 47834057990151) (lf 47834057990151)) (node (lf 16175194319) (lf 9002812830075578630164) (lf 16175194319) (lf 16175194319)) (node (lf 3440987) (lf 8117477220718175928376) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9740061028098951421956) (lf 13087752250) (lf 8707800062571324244042) (lf 9740061028098951421956)) (node (lf 59926403964965) (lf 981886981401952314) (lf 59926403964965) (lf 59926403964965)) (node (lf 1728661) (lf 945864786217418822) (lf 1728661) (lf 1728661)) (node (lf 8389615675) (lf 945846087204700196) (lf 8389615675) (lf 8389615675))) (node (node (lf 12013756563) (lf 810740295393411096) (lf 12013756563) (lf 12013756563)) (node (lf 33538930286613) (lf 122608834625544) (lf 33538930286613) (lf 33538930286613)) (node (lf 106390194929471084095471648) (lf 936838887815544840) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8657969249) (lf 8707755006783841157158) (lf 8657969249) (lf 8657969249))) (node (node (lf 10537361557) (lf 1134999473395974184) (lf 10537361557) (lf 10537361557)) (node (lf 33539064487979) (lf 945860936114782244) (lf 33539064487979) (lf 33539064487979)) (node (lf 13282196226605860044840) (lf 114356189265928) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3326259) (lf 1062947375842558002) (lf 3326259) (lf 3326259))) (node (node (lf 30239724216359) (lf 1080958476085887020) (lf 30239724216359) (lf 30239724216359)) (node (lf 58829979639883) (lf 1062954527366152242) (lf 58829979639883) (lf 58829979639883)) (node (lf 141303419347153) (lf 1062930883168141332) (lf 141303419347153) (lf 141303419347153)) (node (lf 3178857) (lf 909834881834975292) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1062963868517138492) (lf 1335429)) (node (lf 57727112241189) (lf 16107044910) (lf 57727112241189) (lf 57727112241189)) (node (lf 7315628101) (lf 1098983324787834936) (lf 7315628101) (lf 7315628101)) (node (lf 16846315731) (lf 8707854076080038838292) (lf 16846315731) (lf 16846315731))) (node (node (lf 11611021445) (lf 79172890460176) (lf 9003074078436385194076) (lf 11611021445)) (node (lf 7583686701) (lf 983136) (lf 7583686701) (lf 7583686701)) (node (lf 1794139) (lf 990906280049344592) (lf 1794139) (lf 1794139)) (node (lf 68726792364093) (lf 8117504231320823922724) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12147925125) (lf 14630469656) (lf 12147925125) (lf 12147925125)) (node (lf 1098979476296319140) (lf 1004393986301149204) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1990891) (lf 936842186350477320) (lf 1990891) (lf 1990891)) (node (lf 3178773) (lf 7453313361573549899818) (lf 3178773) (lf 3178773))) (node (node (lf 1564827) (lf 11275075624) (lf 1564827) (lf 1564827)) (node (lf 68723570860077) (lf 1004411579695415334) (lf 68723570860077) (lf 68723570860077)) (node (lf 8389501035) (lf 9002749779680795328532) (lf 8389501035) (lf 8389501035)) (node (lf 3260741) (lf 8707809056576439468082) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630683653) (lf 3506559) (lf 7674755369545411149892) (lf 4630683653)) (node (lf 57728185999369) (lf 119858847760436) (lf 57728185999369) (lf 57728185999369)) (node (lf 1712209) (lf 129755190755388) (lf 1712209) (lf 1712209)) (node (lf 16443662517) (lf 7453250307880231714852) (lf 16443662517) (lf 16443662517))) (node (node (lf 9731956875) (lf 774698308798349328) (lf 9731956875) (lf 9731956875)) (node (lf 92487031319406406334308386) (lf 1135026961187078234) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 9224371956933029609626) (lf 1062970471157170268) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609606910172) (lf 8707628905994274553894) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 3959660571) (lf 98966515908636) (lf 3959660571) (lf 3959660571)) (node (lf 100617327796375) (lf 1004417076045676564) (lf 100617327796375) (lf 100617327796375)) (node (lf 6778560549) (lf 909828284765110280) (lf 6778560549) (lf 6778560549)) (node (lf 3490079) (lf 8117450191423830261802) (lf 3490079) (lf 3490079))) (node (node (lf 303139) (lf 837764092583591980) (lf 303139) (lf 303139)) (node (lf 581699) (lf 105014769451050) (lf 581699) (lf 581699)) (node (lf 1135039063399415980) (lf 8707628896098669903892) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3162451) (lf 7453367412465659838520) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11208417415) (lf 11543085091) (lf 1098986069003403332) (lf 11208417415)) (node (lf 129205167038635) (lf 119858981978166) (lf 129205167038635) (lf 129205167038635)) (node (lf 1728595) (lf 107764958167108) (lf 1728595) (lf 1728595)) (node (lf 66528440393785) (lf 828752495416639524) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1812111379) (lf 9664659472) (lf 1812111379) (lf 1812111379)) (node (lf 1482805) (lf 122606686879752) (lf 1482805) (lf 1482805)) (node (lf 16980353181) (lf 936830091722391560) (lf 16980353181) (lf 16980353181)) (node (lf 2056383) (lf 882796790993616934) (lf 2056383) (lf 2056383))) (node (node (lf 1286173) (lf 8855419025868775440412) (lf 1286173) (lf 1286173)) (node (lf 66524279119913) (lf 860288694903832612) (lf 66524279119913) (lf 66524279119913)) (node (lf 16577781959) (lf 936856480001851400) (lf 16577781959) (lf 16577781959)) (node (lf 3260715) (lf 9003001993354556440618) (lf 3260715) (lf 3260715))) (node (node (lf 125905692598437) (lf 837764096744439852) (lf 125905692598437) (lf 125905692598437)) (node (lf 13893165191) (lf 105015306321970) (lf 13893165191) (lf 13893165191)) (node (lf 1974385) (lf 7453313349478921994260) (lf 1974385) (lf 1974385)) (node (lf 3318163) (lf 7748569360841078079544) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2885902347) (lf 14631067738) (lf 8707854105766852788298) (lf 2885902347)) (node (lf 7315365933) (lf 1135009369001230394) (lf 7315365933) (lf 7315365933)) (node (lf 16443400389) (lf 1062958376529264710) (lf 16443400389) (lf 16443400389)) (node (lf 16980599003) (lf 1098968476816998436) (lf 16980599003) (lf 16980599003))) (node (node (lf 1220629) (lf 981877083783626776) (lf 1220629) (lf 1220629)) (node (lf 64325255864341) (lf 122609505796104) (lf 64325255864341) (lf 64325255864341)) (node (lf 942181) (lf 1098968476816801800) (lf 942181) (lf 942181)) (node (lf 3187075) (lf 8117504232420335550502) (lf 3187075) (lf 3187075))) (node (node (lf 14832345237) (lf 7600869298665473605672) (lf 14832345237) (lf 14832345237)) (node (lf 94905178124558541550665754) (lf 105014367158308) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315742795) (lf 1098993765584617480) (lf 7315742795) (lf 7315742795)) (node (lf 3522871) (lf 7674728338052042227762) (lf 3522871) (lf 3522871))) (node (node (lf 88859811120685952419553314) (lf 1135001672419835948) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 129206509461643) (lf 105015708975160) (lf 129206509461643) (lf 129206509461643)) (node (lf 140753663541456) (lf 7674728321559367811092) (lf 140753663541456) (lf 140753663541456)) (node (lf 3309929) (lf 1062957271447273532) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 90117) (lf 3260781) (lf 990900775847247932) (lf 90117)) (node (lf 127004935774343) (lf 1135006070465789998) (lf 127004935774343) (lf 127004935774343)) (node (lf 1053962173196812426) (lf 1004411580903374904) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7852679251) (lf 7674737328758622568468) (lf 7852679251) (lf 7852679251))) (node (node (lf 1400971) (lf 1597536) (lf 945870277937086544) (lf 1400971)) (node (lf 15906218149) (lf 138552290541646) (lf 15906218149) (lf 15906218149)) (node (lf 1810581) (lf 1004417079669555274) (lf 1810581) (lf 1810581)) (node (lf 16846250171) (lf 8117450188125295378468) (lf 16846250171) (lf 16846250171))) (node (node (lf 29138736029701) (lf 810742494416699416) (lf 29138736029701) (lf 29138736029701)) (node (lf 101716973740197) (lf 12818645000) (lf 101716973740197) (lf 101716973740197)) (node (lf 843811) (lf 909818389160312840) (lf 843811) (lf 843811)) (node (lf 3285391) (lf 1062940778773151782) (lf 3285391) (lf 3285391))) (node (node (lf 221207) (lf 9297969753449839362088) (lf 221207) (lf 221207)) (node (lf 138001260109979) (lf 1099000915631702052) (lf 138001260109979) (lf 138001260109979)) (node (lf 15906726091) (lf 134148204068872) (lf 15906726091) (lf 15906726091)) (node (lf 3506491) (lf 9002893911361545863218) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597575) (lf 3539321) (lf 1062970465587003452) (lf 1597575)) (node (lf 57728185999399) (lf 119853210615854) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535523139655) (lf 122608834625596) (lf 44535523139655) (lf 44535523139655)) (node (lf 66528306159669) (lf 6272640672762163413028) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 94567664795780) (lf 6862945479326081286160) (lf 94567664795780) (lf 94567664795780)) (node (lf 7583670313) (lf 113256140816462) (lf 7583670313) (lf 7583670313)) (node (lf 104576584825608357357961242) (lf 1098992671106433104) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792886373586534460) (lf 990882084955062308) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 5838921751) (lf 8053850136) (lf 5838921751) (lf 5838921751)) (node (lf 31339772796967) (lf 860288693830090772) (lf 31339772796967) (lf 31339772796967)) (node (lf 8929278100447367282850) (lf 97860561813512) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375385) (lf 882798990016872490) (lf 3375385) (lf 3375385))) (node (node (lf 1826959) (lf 8855364989270316662824) (lf 1826959) (lf 1826959)) (node (lf 68723570745373) (lf 1004418176765280294) (lf 68723570745373) (lf 68723570745373)) (node (lf 110016824881924623630630956) (lf 9002758786880050085908) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3260743) (lf 1098976173398753330) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074183301) (lf 1080943082922860560) (lf 8117504248913009967172) (lf 11074183301)) (node (lf 101166412513444) (lf 927840485727911988) (lf 101166412513444) (lf 101166412513444)) (node (lf 53331750412305) (lf 891820491177246788) (lf 53331750412305) (lf 53331750412305)) (node (lf 1135041812513980596) (lf 8707628904894762926116) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 927820697673220230) (lf 98965710602256) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 133602945179827) (lf 1135039055815180400) (lf 133602945179827) (lf 133602945179827)) (node (lf 53332555816989) (lf 129757338239080) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007735) (lf 801732000116785190) (lf 1007735) (lf 1007735))) (node (node (lf 85232590957988797898440714) (lf 100066027552796) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 9076653869361651925142) (lf 122605479460884) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443547813) (lf 1098979471933243400) (lf 16443547813) (lf 16443547813)) (node (lf 3260709) (lf 7674755355251759988778) (lf 3260709) (lf 3260709))) (node (node (lf 1368227) (lf 810742496698466348) (lf 1368227) (lf 1368227)) (node (lf 1663171) (lf 1004411579963850794) (lf 1663171) (lf 1663171)) (node (lf 7584211047) (lf 7305712375291212873748) (lf 7584211047) (lf 7584211047)) (node (lf 3359063) (lf 8707746009480191049784) (lf 3359063) (lf 3359063)))) (node (node (node (lf 22541666164743) (lf 1335342) (lf 936857581124190278) (lf 22541666164743)) (node (lf 1053936882281627786) (lf 1080963973643943990) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 16309248211) (lf 1062957271447494724) (lf 16309248211) (lf 16309248211)) (node (lf 13872496543863466164280) (lf 828752498369429540) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5570453523) (lf 9298140877041540218896) (lf 5570453523) (lf 5570453523)) (node (lf 33538661834789) (lf 122607894986760) (lf 33538661834789) (lf 33538661834789)) (node (lf 778327) (lf 747687700647411720) (lf 778327) (lf 778327)) (node (lf 9445859000902036996286) (lf 91266444918822) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 51131384569877) (lf 94569274638376) (lf 51131384569877) (lf 51131384569877)) (node (lf 101717040857256) (lf 1004410480049553444) (lf 101717040857256) (lf 101717040857256)) (node (lf 62129454243881) (lf 1098986069003108360) (lf 62129454243881) (lf 62129454243881)) (node (lf 3211569) (lf 8707691962986127622194) (lf 3211569) (lf 3211569))) (node (node (lf 125906229502117) (lf 131952938975276) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630405) (lf 1004411580500721714) (lf 1630405) (lf 1630405)) (node (lf 62129722695761) (lf 9002839851673342902292) (lf 62129722695761) (lf 62129722695761)) (node (lf 3490145) (lf 990893080071340088) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 155655) (lf 3457393) (lf 936859778536783932) (lf 155655)) (node (lf 1035920284480454790) (lf 12482723886) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7315529803) (lf 945860937456959544) (lf 7315529803) (lf 7315529803)) (node (lf 7718199347) (lf 909808495569223700) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476885643) (lf 1597560) (lf 9003002014245277368400) (lf 11476885643)) (node (lf 7449468971) (lf 983126) (lf 7449468971) (lf 7449468971)) (node (lf 16443482309) (lf 122609103339594) (lf 16443482309) (lf 16443482309)) (node (lf 68727732084845) (lf 7453376408669798318116) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10182836931262867980292) (lf 376856) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 134702322573477) (lf 134148203733000) (lf 134702322573477) (lf 134702322573477)) (node (lf 1925349) (lf 1062940778772611080) (lf 1925349) (lf 1925349)) (node (lf 3350935) (lf 7231925411090868355114) (lf 3350935) (lf 3350935))) (node (node (lf 1319067) (lf 837761895439482920) (lf 1319067) (lf 1319067)) (node (lf 1126004372998078618) (lf 1004400584578973734) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16846250187) (lf 6789140490831622602772) (lf 16846250187) (lf 16846250187)) (node (lf 3277117) (lf 9002920932959310135346) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1597587) (lf 3416479) (lf 1099008059235991612) (lf 1597587)) (node (lf 7046766629) (lf 1135039055815114798) (lf 7046766629) (lf 7046766629)) (node (lf 131405666967755) (lf 115455096930364) (lf 131405666967755) (lf 131405666967755)) (node (lf 112434676557187077582389300) (lf 8117315080136474017828) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 3154255887) (lf 8855193839290336739344) (lf 3154255887) (lf 3154255887)) (node (lf 1369155862459154472) (lf 1135020364117311566) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 121510733373595) (lf 115461539561554) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304224719085) (lf 1098968476817358884) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 13745439023113) (lf 756690505747988508) (lf 13745439023113) (lf 13745439023113)) (node (lf 93696104730989123407757334) (lf 882810540257738772) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7047258181) (lf 945853783786012680) (lf 7047258181) (lf 7047258181)) (node (lf 3375389) (lf 990885382684377130) (lf 3375389) (lf 3375389))) (node (node (lf 2214830097) (lf 981877085797302312) (lf 2214830097) (lf 2214830097)) (node (lf 1564735) (lf 122606687420454) (lf 1564735) (lf 1564735)) (node (lf 139104396091621) (lf 7231889370199221420052) (lf 139104396091621) (lf 139104396091621)) (node (lf 3391821) (lf 909828284765143096) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1543577607) (lf 13087506460) (lf 8117513256112264724548) (lf 1543577607)) (node (lf 32438747504683) (lf 8855419039062914973748) (lf 32438747504683) (lf 32438747504683)) (node (lf 7583965201) (lf 936856487451033668) (lf 7583965201) (lf 7583965201)) (node (lf 8121147479) (lf 7231925407792333471780) (lf 8121147479) (lf 8121147479))) (node (node (lf 5435957257) (lf 102264245534736) (lf 5435957257) (lf 5435957257)) (node (lf 133603213631667) (lf 122608834625599) (lf 133603213631667) (lf 133603213631667)) (node (lf 8389402717) (lf 1099008066416705644) (lf 8389402717) (lf 8389402717)) (node (lf 2105591) (lf 7231952430489609371686) (lf 2105591) (lf 2105591))) (node (node (lf 14698127515) (lf 10469687324) (lf 14698127515) (lf 14698127515)) (node (lf 31339772813353) (lf 1099000914557960212) (lf 31339772813353) (lf 31339772813353)) (node (lf 7449944167) (lf 114354578489352) (lf 7449944167) (lf 7449944167)) (node (lf 3211559) (lf 8117504234619358806058) (lf 3211559) (lf 3211559))) (node (node (lf 88253503491431971867082756) (lf 100067101294636) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1876165) (lf 1004423674591936554) (lf 1876165) (lf 1876165)) (node (lf 110620845065368920025317422) (lf 8117369114535909539860) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3539287) (lf 8117459206319666413624) (lf 3539287) (lf 3539287)))) (node (node (node (lf 9740061023700435124228) (lf 13087703092) (lf 1062958370959196230) (lf 9740061023700435124228)) (node (lf 4094009387) (lf 131953878499386) (lf 4094009387) (lf 4094009387)) (node (lf 1810643) (lf 909835989198389318) (lf 1810643) (lf 1810643)) (node (lf 8389615731) (lf 891802890870947876) (lf 8389615731) (lf 8389615731))) (node (node (lf 14161191059) (lf 9298239956233342550032) (lf 14161191059) (lf 14161191059)) (node (lf 64324987412517) (lf 107764957872136) (lf 64324987412517) (lf 64324987412517)) (node (lf 12987084341976450695248) (lf 90163980304392) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 8658067553) (lf 7674728331454972461094) (lf 8658067553) (lf 8658067553))) (node (node (lf 10478164998020239958042) (lf 837761893560336424) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12416630952) (lf 1004413778584485924) (lf 12416630952) (lf 12416630952)) (node (lf 108807751488355205487820840) (lf 1098989367538040840) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3227955) (lf 936846584397135922) (lf 3227955) (lf 3227955))) (node (node (lf 8412526037914533249156) (lf 8855364991469339918380) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1663051) (lf 990896933328093234) (lf 1663051) (lf 1663051)) (node (lf 7584161873) (lf 936830091722719252) (lf 7584161873) (lf 7584161873)) (node (lf 3195235) (lf 1098979471933636664) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1106053) (lf 3277173) (lf 1098989367538040892) (lf 1106053)) (node (lf 2751782949) (lf 704558) (lf 2751782949) (lf 2751782949)) (node (lf 6241787973) (lf 105015709335608) (lf 6241787973) (lf 6241787973)) (node (lf 16443662515) (lf 936830093333495828) (lf 16443662515) (lf 16443662515))) (node (node (lf 11611021451) (lf 774698303697911824) (lf 9003074072938827055186) (lf 11611021451)) (node (lf 91277957943849737030778894) (lf 14630715482) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1098999269451923604) (lf 1099000918181838922) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 68727329366109) (lf 8117477209723059650596) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12147925139) (lf 12214255640) (lf 12147925139) (lf 12147925139)) (node (lf 134702591025301) (lf 860277698713649172) (lf 134702591025301) (lf 134702591025301)) (node (lf 1990887) (lf 93462515236872) (lf 1990887) (lf 1990887)) (node (lf 3293449) (lf 828755793951522858) (lf 3293449) (lf 3293449))) (node (node (lf 1826977) (lf 113260972589096) (lf 1826977) (lf 1826977)) (node (lf 33539064504349) (lf 122606687060006) (lf 33539064504349) (lf 33539064504349)) (node (lf 1941613) (lf 7674584206371291693076) (lf 1941613) (lf 1941613)) (node (lf 3178821) (lf 8707800049377184710706) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483101701) (lf 3383707) (lf 891820485338775620) (lf 2483101701)) (node (lf 3825541129) (lf 102266661453876) (lf 3825541129) (lf 3825541129)) (node (lf 8781650092566125297806) (lf 122610311200828) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13724936103172250566708) (lf 765702100633337892) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 3154239495) (lf 7600833256674315042832) (lf 3154239495) (lf 3154239495)) (node (lf 32439284441139) (lf 131949449314390) (lf 32439284441139) (lf 32439284441139)) (node (lf 9224371956933029675210) (lf 1099000918718709842) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445872513900345131228) (lf 7674611237864660615206) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10330428900450345598984) (lf 774704904257503260) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 101717107859607) (lf 909832138022010900) (lf 101717107859607) (lf 101717107859607)) (node (lf 7315693605) (lf 1098976173398310920) (lf 7315693605) (lf 7315693605)) (node (lf 3359007) (lf 7453367404769078444074) (lf 3359007) (lf 3359007))) (node (node (lf 6509830161) (lf 1134999473396383784) (lf 6509830161) (lf 6509830161)) (node (lf 1564859) (lf 1099000915765919782) (lf 1564859) (lf 1564859)) (node (lf 1135039063399416036) (lf 7748398204264028389396) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3457359) (lf 1062950674377441336) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4765048839) (lf 11274838056) (lf 8707854102468317904964) (lf 4765048839)) (node (lf 90068884532266470469812234) (lf 102266795671606) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 132505178595473) (lf 990899682979577924) (lf 132505178595473) (lf 132505178595473)) (node (lf 16577781943) (lf 801730900605157412) (lf 16577781943) (lf 16577781943))) (node (node (lf 114359947894926) (lf 119856431841296) (lf 114359947894926) (lf 114359947894926)) (node (lf 8929043885775664726162) (lf 105014366601224) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16980353243) (lf 828743699054886920) (lf 16980353243) (lf 16980353243)) (node (lf 2056439) (lf 8117396146029278461990) (lf 2056439) (lf 2056439))) (node (node (lf 14698111115) (lf 10469965852) (lf 14698111115) (lf 14698111115)) (node (lf 66524279136297) (lf 1004396186398179364) (lf 66524279136297) (lf 66524279136297)) (node (lf 6912794663) (lf 129749620326408) (lf 6912794663) (lf 6912794663)) (node (lf 3162411) (lf 8707809052178392956970) (lf 3162411) (lf 3162411))) (node (node (lf 88255274414894044026257412) (lf 102266124582956) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12027736546106338197510) (lf 1098983323848310826) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943823) (lf 828743699323617300) (lf 16040943823) (lf 16040943823)) (node (lf 3473755) (lf 909828286778523704) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1138699) (lf 13825761358) (lf 9002947967751213940810) (lf 1138699)) (node (lf 59927477723179) (lf 9298140900131284402234) (lf 59927477723179) (lf 59927477723179)) (node (lf 14832787653) (lf 1004418178912763974) (lf 14832787653) (lf 14832787653)) (node (lf 8255135803) (lf 990882084149493796) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161240211) (lf 819747494782369816) (lf 14161240211) (lf 14161240211)) (node (lf 64325524332597) (lf 111063492804616) (lf 64325524332597) (lf 64325524332597)) (node (lf 12987084341976450596896) (lf 990882084149297160) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 17249050865) (lf 9002902911963730853926) (lf 17249050865) (lf 17249050865))) (node (node (lf 14832345243) (lf 6715425583125804515368) (lf 14832345243) (lf 14832345243)) (node (lf 33539064487963) (lf 1004418176631062564) (lf 33539064487963) (lf 33539064487963)) (node (lf 13282196226605860028456) (lf 1062963868517138440) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3359031) (lf 1098976173398392882) (lf 3359031) (lf 3359031))) (node (node (lf 30239724199943) (lf 1135001672419639340) (lf 30239724199943) (lf 30239724199943)) (node (lf 50033081278475) (lf 1062972119552196658) (lf 50033081278475) (lf 50033081278475)) (node (lf 140753663541484) (lf 1098959680723976212) (lf 140753663541484) (lf 140753663541484)) (node (lf 3211625) (lf 936856480001851452) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1597573) (lf 3375481) (lf 1098992666072973372) (lf 1597573)) (node (lf 3825541159) (lf 983086) (lf 3825541159) (lf 3825541159)) (node (lf 1495254455284219972) (lf 1099000916973879352) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 16846315699) (lf 9003001981259928535060) (lf 16846315699) (lf 16846315699))) (node (node (lf 11611119761) (lf 85771570872336) (lf 1099008059235991656) (lf 11611119761)) (node (lf 3154452497) (lf 16912449632) (lf 3154452497) (lf 3154452497)) (node (lf 51133398278219) (lf 1004423677142073424) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658419804) (lf 936838889426518052) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 810733704834072708) (lf 786456) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1098979476296319124) (lf 860280997248581652) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1925315) (lf 990885382684229640) (lf 1925315) (lf 1925315)) (node (lf 3195157) (lf 7674674290458467172394) (lf 3195157) (lf 3195157))) (node (node (lf 1826971) (lf 131952670539816) (lf 1826971) (lf 1826971)) (node (lf 68723570860061) (lf 909832139229970470) (lf 68723570860061) (lf 68723570860061)) (node (lf 8389533805) (lf 6272640663966070390804) (lf 8389533805) (lf 8389533805)) (node (lf 3293509) (lf 990889781536456754) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630814725) (lf 3539327) (lf 7748542345840383574084) (lf 4630814725)) (node (lf 101716168335525) (lf 12080382004) (lf 101716168335525) (lf 101716168335525)) (node (lf 6510223439) (lf 129749620613180) (lf 6510223439) (lf 6510223439)) (node (lf 16980549861) (lf 7674611236765148987428) (lf 16980549861) (lf 16980549861))) (node (node (lf 9731956871) (lf 810727101253926928) (lf 9731956871) (lf 9731956871)) (node (lf 92487031301390908245950482) (lf 9298239996915272777818) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9224371956382669815962) (lf 1062972122370768988) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1139548161054703836) (lf 9002776811174164250662) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 6107144219) (lf 8043591149838238384156) (lf 6107144219) (lf 6107144219)) (node (lf 135801968418983) (lf 1004418175557320724) (lf 135801968418983) (lf 135801968418983)) (node (lf 16443613413) (lf 936849882931986440) (lf 16443613413) (lf 16443613413)) (node (lf 3522847) (lf 882798992432857130) (lf 3522847) (lf 3522847))) (node (node (lf 319523) (lf 11543101484) (lf 319523) (lf 319523)) (node (lf 614467) (lf 122606955495466) (lf 614467) (lf 614467)) (node (lf 1135037413930598572) (lf 9002776801278559600660) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3195219) (lf 7674728341350577111096) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13355901063) (lf 11544059948) (lf 9003074065242245660740) (lf 13355901063)) (node (lf 129204227498123) (lf 12214599734) (lf 129204227498123) (lf 129204227498123)) (node (lf 63227757748243) (lf 107759119622212) (lf 63227757748243) (lf 63227757748243)) (node (lf 70926621122665) (lf 7231952429390097743908) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 3422724115) (lf 138548129792016) (lf 3422724115) (lf 3422724115)) (node (lf 33538930286643) (lf 105014769303560) (lf 33538930286643) (lf 33538930286643)) (node (lf 138553297944732) (lf 990873288056143880) (lf 138553297944732) (lf 138553297944732)) (node (lf 2023663) (lf 891803990382575654) (lf 2023663) (lf 2023663))) (node (node (lf 33537051025429) (lf 9298140883638609985564) (lf 33537051025429) (lf 33537051025429)) (node (lf 66524279119897) (lf 1004403882979688484) (lf 66524279119897) (lf 66524279119897)) (node (lf 16577781927) (lf 945863679390810120) (lf 16577781927) (lf 16577781927)) (node (lf 3309867) (lf 1062942977796407338) (lf 3309867) (lf 3309867))) (node (node (lf 99517145063557) (lf 113261241024556) (lf 99517145063557) (lf 99517145063557)) (node (lf 15503777927) (lf 122607492366386) (lf 15503777927) (lf 15503777927)) (node (lf 62129856946281) (lf 7674674278363839266836) (lf 62129856946281) (lf 62129856946281)) (node (lf 3375457) (lf 8117504242315940200504) (lf 3375457) (lf 3375457)))) (node (node (node (lf 5033385995) (lf 14631329882) (lf 1062960569982451786) (lf 5033385995)) (node (lf 59927477723173) (lf 13825130574) (lf 59927477723173) (lf 59927477723173)) (node (lf 14161584277) (lf 1062972120894373958) (lf 14161584277) (lf 14161584277)) (node (lf 16980598971) (lf 7305793448880598712356) (lf 16980598971) (lf 16980598971))) (node (node (lf 15944596496403) (lf 92365419511832) (lf 15944596496403) (lf 15944596496403)) (node (lf 33538661720085) (lf 115461539381256) (lf 33538661720085) (lf 33538661720085)) (node (lf 827459) (lf 765703198936973320) (lf 827459) (lf 827459)) (node (lf 3195139) (lf 936839988938145830) (lf 3195139) (lf 3195139))) (node (node (lf 990879889489084564) (lf 810740297675210792) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 94905178124558541550600218) (lf 122606553202724) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315742763) (lf 120953259130888) (lf 7315742763) (lf 7315742763)) (node (lf 3309881) (lf 7748515314347014651954) (lf 3309881) (lf 3309881))) (node (node (lf 88859811084653856798556166) (lf 837768490630152238) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129207314768011) (lf 122607895019576) (lf 129207314768011) (lf 129207314768011)) (node (lf 140753663525072) (lf 8117450179329202356244) (lf 140753663525072) (lf 140753663525072)) (node (lf 3342697) (lf 1098986069003108412) (lf 3342697) (lf 3342697)))))) (node (node (node (node (node (lf 155653) (lf 3309933) (lf 108858631045180) (lf 155653)) (node (lf 127005875298439) (lf 837769590141796398) (lf 127005875298439) (lf 127005875298439)) (node (lf 8634058124478159274122) (lf 909832140437930040) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679219) (lf 8707754996888236507156) (lf 7852679219) (lf 7852679219))) (node (node (lf 1663115) (lf 16107462768) (lf 9002956978249003581520) (lf 1663115)) (node (lf 129753983303844) (lf 14630469718) (lf 129753983303844) (lf 129753983303844)) (node (lf 2007237) (lf 1004418179181199434) (lf 2007237) (lf 2007237)) (node (lf 16846119099) (lf 882795693897973796) (lf 16846119099) (lf 16846119099))) (node (node (lf 10182728842672787832836) (lf 837764092583575576) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 101716973740181) (lf 14966128648) (lf 101716973740181) (lf 101716973740181)) (node (lf 942187) (lf 945847186716147720) (lf 942187) (lf 942187)) (node (lf 3293443) (lf 1098969576328986662) (lf 3293443) (lf 3293443))) (node (node (lf 221199) (lf 100066832859176) (lf 221199) (lf 221199)) (node (lf 138001260044443) (lf 860280998456541222) (lf 138001260044443) (lf 138001260044443)) (node (lf 15906726059) (lf 1099008059235991560) (lf 15906726059) (lf 15906726059)) (node (lf 3522875) (lf 8117459203021131530290) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1204363) (lf 3187075) (lf 1098999263142838332) (lf 1204363)) (node (lf 57727112241161) (lf 1135026961187029038) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644900102929465358) (lf 122609103093820) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727597867109) (lf 6789149506826970382372) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 94568470151306) (lf 92368640737296) (lf 94568470151306) (lf 94568470151306)) (node (lf 7583670289) (lf 981897974907617358) (lf 7583670289) (lf 7583670289)) (node (lf 104576584825608357357895706) (lf 1099000918584492112) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245805) (lf 8707854084876131860516) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12282159251) (lf 6641584557038233780252) (lf 12282159251) (lf 12282159251)) (node (lf 93694038668630720082395158) (lf 1004403881905946644) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1876069) (lf 882803388063301640) (lf 1876069) (lf 1876069)) (node (lf 3424537) (lf 891806189405831210) (lf 3424537) (lf 3424537))) (node (node (lf 8191210140627507527822) (lf 927833890268758056) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 11658617006051033448476) (lf 990896932522786854) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 139104396091627) (lf 6567806583544469602324) (lf 139104396091627) (lf 139104396091627)) (node (lf 3293511) (lf 9003074055346641010738) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221798021) (lf 1335320) (lf 936856481612562500) (lf 13221798021)) (node (lf 12349415590) (lf 8855364995867386429492) (lf 12349415590) (lf 12349415590)) (node (lf 62127843434513) (lf 1004411581708681284) (lf 62127843434513) (lf 62127843434513)) (node (lf 2023543) (lf 9002776810074652622884) (lf 2023543) (lf 2023543))) (node (node (lf 1187857) (lf 7600869285471334072336) (lf 1187857) (lf 1187857)) (node (lf 133603213615283) (lf 122606687084582) (lf 133603213615283) (lf 133603213615283)) (node (lf 8389369947) (lf 134153237332072) (lf 8389369947) (lf 8389369947)) (node (lf 974959) (lf 8707664934791293583398) (lf 974959) (lf 974959))) (node (node (lf 10537361555) (lf 102265050841116) (lf 10537361555) (lf 10537361555)) (node (lf 9076653869361651826838) (lf 1062954525352886292) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15369543845) (lf 107756703416328) (lf 15369543845) (lf 15369543845)) (node (lf 3309861) (lf 909820590197129258) (lf 3309861) (lf 3309861))) (node (node (lf 1400995) (lf 810742497369554988) (lf 1400995) (lf 1400995)) (node (lf 1728707) (lf 1004413778987139114) (lf 1728707) (lf 1728707)) (node (lf 7584211023) (lf 7453286327881157722132) (lf 7584211023) (lf 7584211023)) (node (lf 3424599) (lf 9002893914660080746552) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13745036271621) (lf 1597486) (lf 8707800060372300988486) (lf 13745036271621)) (node (lf 1053944578863022218) (lf 1080963974181027894) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14698569875) (lf 1062972120760156228) (lf 14698569875) (lf 14698569875)) (node (lf 13872528070710259417144) (lf 8707691955289546227748) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10134659219) (lf 1080943082923098128) (lf 10134659219) (lf 10134659219)) (node (lf 33538661834773) (lf 12818284552) (lf 33538661834773) (lf 33538661834773)) (node (lf 778319) (lf 765702099425329160) (lf 778319) (lf 778319)) (node (lf 2105473) (lf 1062940778772791334) (lf 2105473) (lf 2105473))) (node (node (lf 10478020867438799962132) (lf 8855211866882985787432) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 101717040857256) (lf 891817740586237988) (lf 101717040857256) (lf 101717040857256)) (node (lf 66527500754985) (lf 936859778536783880) (lf 66527500754985) (lf 66527500754985)) (node (lf 3244337) (lf 9002839868166017318962) (lf 3244337) (lf 3244337))) (node (node (lf 6641602578041397330052) (lf 11543707692) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1712327) (lf 909832140035276850) (lf 1712327) (lf 1712327)) (node (lf 7584194665) (lf 882786895388966932) (lf 7584194665) (lf 7584194665)) (node (lf 3514795) (lf 8707854095871248138296) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 155659) (lf 3482023) (lf 990902974870536252) (lf 155659)) (node (lf 8486322021408760414342) (lf 1080966172666970158) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6241738821) (lf 1004418177973239864) (lf 6241738821) (lf 6241738821)) (node (lf 16577896691) (lf 8707773011286746021908) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624369291) (lf 16912769148) (lf 1062963868517335120) (lf 13624369291)) (node (lf 3154436111) (lf 16912449622) (lf 3154436111) (lf 3154436111)) (node (lf 14832672917) (lf 1062960575552520266) (lf 14832672917) (lf 14832672917)) (node (lf 68727732084797) (lf 7748524313849688014884) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10182836931263069331460) (lf 113254932529176) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 134702322573461) (lf 134153237331976) (lf 134702322573461) (lf 134702322573461)) (node (lf 1990885) (lf 1098969576328445960) (lf 1990885) (lf 1990885)) (node (lf 3178761) (lf 801734199140040746) (lf 3178761) (lf 3178761))) (node (node (lf 1319063) (lf 837761896110571560) (lf 1319063) (lf 1319063)) (node (lf 1126004372998013082) (lf 860288695038050342) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16846250155) (lf 738671706776043540) (lf 16846250155) (lf 16846250155)) (node (lf 3309885) (lf 7748569357542543196210) (lf 3309885) (lf 3309885)))) (node (node (node (lf 7158066364012550996100) (lf 3506557) (lf 7453376426261984362564) (lf 7158066364012550996100)) (node (lf 31338833158153) (lf 100067638165556) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912858300559) (lf 122609640030268) (lf 114912858300559) (lf 114912858300559)) (node (lf 13724936103172250681396) (lf 747687705076613156) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 5301739535) (lf 9297915697060171284496) (lf 5301739535) (lf 5301739535)) (node (lf 11216124825265393434640) (lf 1135020364117508174) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 138003542139035) (lf 122609640210514) (lf 138003542139035) (lf 138003542139035)) (node (lf 141304224719069) (lf 9003074047650059616292) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 18143619751945) (lf 8855193845887406506012) (lf 18143619751945) (lf 18143619751945)) (node (lf 101717107957927) (lf 1004410478975811604) (lf 101717107957927) (lf 101717107957927)) (node (lf 7047258149) (lf 990889780730806280) (lf 7047258149) (lf 7047258149)) (node (lf 3391773) (lf 93465468174378) (lf 3391773) (lf 3391773))) (node (node (lf 6509830173) (lf 9298140890235679752232) (lf 6509830173) (lf 6509830173)) (node (lf 516155) (lf 1062954526560845862) (lf 516155) (lf 516155)) (node (lf 132507057823917) (lf 7305676346494193844244) (lf 132507057823917) (lf 132507057823917)) (node (lf 3457357) (lf 936849882932019256) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2617319431) (lf 774711505823563816) (lf 945863680867319876) (lf 2617319431)) (node (lf 90067113590792198824411146) (lf 1080962874132398132) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62128917192721) (lf 1004417079266902084) (lf 62128917192721) (lf 62128917192721)) (node (lf 8121147447) (lf 7305712384087305895972) (lf 8121147447) (lf 8121147447))) (node (node (lf 10035389081661512728584) (lf 8855274904083629555728) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 133602945163411) (lf 134153237332063) (lf 133602945163411) (lf 133602945163411)) (node (lf 6510321693) (lf 738671705165299720) (lf 6510321693) (lf 6510321693)) (node (lf 2105583) (lf 7305739406784581795878) (lf 2105583) (lf 2105583))) (node (node (lf 12550627475) (lf 119857237147676) (lf 12550627475) (lf 12550627475)) (node (lf 31339772813337) (lf 860278799299035172) (lf 31339772813337) (lf 31339772813337)) (node (lf 7986815079) (lf 115454224334856) (lf 7986815079) (lf 7986815079)) (node (lf 3227943) (lf 936842187961401386) (lf 3227943) (lf 3227943))) (node (node (lf 88255274414894044227608610) (lf 819749695953223724) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1613957) (lf 105014769811498) (lf 1613957) (lf 1613957)) (node (lf 16175194347) (lf 801722104512135188) (lf 16175194347) (lf 16175194347)) (node (lf 3359067) (lf 8707755016679445807160) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9740061028098481635332) (lf 12215148598) (lf 8117504252211544850506) (lf 9740061028098481635332)) (node (lf 7315234859) (lf 12483231802) (lf 7315234859) (lf 7315234859)) (node (lf 1728709) (lf 1004413780866187334) (lf 1728709) (lf 1728709)) (node (lf 8389615723) (lf 909817289648865316) (lf 8389615723) (lf 8389615723))) (node (node (lf 12013723795) (lf 1134986279257047056) (lf 12013723795) (lf 12013723795)) (node (lf 64324987412501) (lf 122608700391432) (lf 64324987412501) (lf 64324987412501)) (node (lf 12986944728738600452128) (lf 882795691481792520) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 8658034801) (lf 882796793409601574) (lf 8658034801) (lf 8658034801))) (node (node (lf 10478164998020038606868) (lf 11274666024) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12416614568) (lf 936853736860024868) (lf 12416614568) (lf 12416614568)) (node (lf 13282160193960349040680) (lf 945870276460675080) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3277107) (lf 990889780730888242) (lf 3277107) (lf 3277107))) (node (node (lf 8412526040113556504708) (lf 981879283209945132) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6107553867) (lf 1004423675128807474) (lf 6107553867) (lf 6107553867)) (node (lf 111225898279995991999184976) (lf 990873288056471572) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3309923) (lf 9003074058645175894072) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1138821) (lf 3309941) (lf 990906273405468732) (lf 1138821)) (node (lf 31338833174565) (lf 14630469678) (lf 31338833174565) (lf 31338833174565)) (node (lf 7315529797) (lf 1062954527768805432) (lf 7315529797) (lf 7315529797)) (node (lf 16577880275) (lf 8707800032884510294036) (lf 16577880275) (lf 16577880275))) (node (node (lf 11611119755) (lf 810727101253746704) (lf 1062970465587101788) (lf 11611119755)) (node (lf 3154485289) (lf 138553095848026) (lf 3154485289) (lf 3154485289)) (node (lf 12618104422856248672278) (lf 945870283775557712) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727329366077) (lf 909817291662245924) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10537312389) (lf 12482723864) (lf 10537312389) (lf 10537312389)) (node (lf 134702322458773) (lf 1004392886789505044) (lf 134702322458773) (lf 134702322458773)) (node (lf 1892547) (lf 882798990016725000) (lf 1892547) (lf 1892547)) (node (lf 3326217) (lf 7231952432688632627242) (lf 3326217) (lf 3326217))) (node (node (lf 1269911) (lf 11274993704) (lf 1269911) (lf 1269911)) (node (lf 68723570860085) (lf 882810541465698342) (lf 68723570860085) (lf 68723570860085)) (node (lf 7584194667) (lf 738671709728833556) (lf 7584194667) (lf 7584194667)) (node (lf 3195205) (lf 9002947954557074407474) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630585349) (lf 3408255) (lf 8707755023276515573828) (lf 4630585349)) (node (lf 7046897705) (lf 113261777895476) (lf 7046897705) (lf 7046897705)) (node (lf 8781650092566125265038) (lf 12818645052) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980549875) (lf 7231889378995314442276) (lf 16980549875) (lf 16980549875))) (node (node (lf 5301723143) (lf 774698307187736592) (lf 5301723143) (lf 5301723143)) (node (lf 32439284424723) (lf 1080983764853325914) (lf 32439284424723) (lf 32439284424723)) (node (lf 8191345281055680184474) (lf 120959097700444) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153060609606975724) (lf 8117333095634495160358) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10330428900450345582600) (lf 810733698323693596) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 135802102669479) (lf 1004413777510744084) (lf 135802102669479) (lf 135802102669479)) (node (lf 7852564549) (lf 101159096745992) (lf 7852564549) (lf 7852564549)) (node (lf 3440927) (lf 7674728333653995716650) (lf 3440927) (lf 3440927))) (node (node (lf 10805813393) (lf 1080956277599633448) (lf 10805813393) (lf 10805813393)) (node (lf 1564855) (lf 860285396771553322) (lf 1564855) (lf 1564855)) (node (lf 9298240007368016167084) (lf 8117333085738890510356) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3490127) (lf 1098979471933276216) (lf 3490127) (lf 3490127)))) (node (node (node (lf 11208351879) (lf 13087604776) (lf 9003002007648207601732) (lf 11208351879)) (node (lf 90068884532267569981440010) (lf 837769592020877366) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16174948497) (lf 1004423676336767044) (lf 16174948497) (lf 16174948497)) (node (lf 135805928259766) (lf 8707664933691781955620) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1204243) (lf 9664462864) (lf 1204243) (lf 1204243)) (node (lf 8929061900174174208146) (lf 122606552645640) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14832853149) (lf 81367887151112) (lf 14832853149) (lf 14832853149)) (node (lf 2056431) (lf 828753597881057318) (lf 2056431) (lf 2056431))) (node (node (lf 14698373275) (lf 138548935098396) (lf 14698373275) (lf 14698373275)) (node (lf 66524279136281) (lf 860285396368900132) (lf 66524279136281) (lf 66524279136281)) (node (lf 16040911047) (lf 134148203708424) (lf 16040911047) (lf 16040911047)) (node (lf 3195179) (lf 990885383489945642) (lf 3195179) (lf 3195179))) (node (node (lf 99517413531813) (lf 8043618180232095678508) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027736550504384708614) (lf 1099000916034355242) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911055) (lf 7231952420594004721684) (lf 16040911055) (lf 16040911055)) (node (lf 3490139) (lf 8707773031077955321912) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2885804043) (lf 13826023502) (lf 945866979402203210) (lf 2885804043)) (node (lf 4094009381) (lf 102262635233338) (lf 4094009381) (lf 4094009381)) (node (lf 16443482323) (lf 1004423676470984774) (lf 16443482323) (lf 16443482323)) (node (lf 16980599027) (lf 90166933291044) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161436819) (lf 837761893560287256) (lf 14161436819) (lf 14161436819)) (node (lf 31339638464533) (lf 122609103093768) (lf 31339638464533) (lf 31339638464533)) (node (lf 843877) (lf 90166933094408) (lf 843877) (lf 843877)) (node (lf 17249042672) (lf 8117477210822571278374) (lf 17249042672) (lf 17249042672))) (node (node (lf 10805813397) (lf 6862999535715749363752) (lf 10805813397) (lf 10805813397)) (node (lf 33539064422427) (lf 990896932388569124) (lf 33539064422427) (lf 33539064422427)) (node (lf 1925227) (lf 1098992666072973320) (lf 1925227) (lf 1925227)) (node (lf 3424567) (lf 7305793456577180106802) (lf 3424567) (lf 3424567))) (node (node (lf 56628540203047) (lf 1080958476622889004) (lf 56628540203047) (lf 56628540203047)) (node (lf 58829979607051) (lf 1098983324385181746) (lf 58829979607051) (lf 58829979607051)) (node (lf 132507124990160) (lf 7305793440084505690132) (lf 132507124990160) (lf 132507124990160)) (node (lf 3228009) (lf 990899676335603772) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1138823) (lf 3424633) (lf 115455700910140) (lf 1138823)) (node (lf 2751782921) (lf 16912449582) (lf 2751782921) (lf 2751782921)) (node (lf 1495254456089575498) (lf 107764957872188) (lf 1495254456089575498) (lf 1495254456089575498)) (node (lf 16309182643) (lf 1062930883168501780) (lf 16309182643) (lf 16309182643))) (node (node (lf 11611119749) (lf 702640714760290320) (lf 11611119749) (lf 11611119749)) (node (lf 7583686697) (lf 16107110512) (lf 7583686697) (lf 7583686697)) (node (lf 51133398278171) (lf 114362027933776) (lf 51133398278171) (lf 51133398278171)) (node (lf 114852675792889672658419772) (lf 8707800041680603316260) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1237015) (lf 16107044888) (lf 1237015) (lf 1237015)) (node (lf 1098977826827436180) (lf 1004396185324437524) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1925283) (lf 93465468026888) (lf 1925283) (lf 1925283)) (node (lf 3277077) (lf 8117396148228301717546) (lf 3277077) (lf 3277077))) (node (node (lf 1237135) (lf 11275272232) (lf 1237135) (lf 1237135)) (node (lf 33538661785629) (lf 1004413778718703654) (lf 33538661785629) (lf 33538661785629)) (node (lf 68727060930605) (lf 6789149498030877360148) (lf 68727060930605) (lf 68727060930605)) (node (lf 3342661) (lf 8707854092572713254962) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1220741) (lf 10939924496) (lf 8117477227315245695044) (lf 1220741)) (node (lf 101166412513444) (lf 131953475846196) (lf 101166412513444) (lf 101166412513444)) (node (lf 7583965263) (lf 129757338239036) (lf 7583965263) (lf 7583965263)) (node (lf 139104664461493) (lf 7748398213060121411620) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 13892722831) (lf 9664053264) (lf 13892722831) (lf 13892722831)) (node (lf 92487031319405306755432466) (lf 1135026961187274842) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1810525) (lf 1098999268176199772) (lf 1810525) (lf 1810525)) (node (lf 1153060609204256988) (lf 801731997163995174) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 3959644179) (lf 810733701276532764) (lf 3959644179) (lf 3959644179)) (node (lf 135801968320663) (lf 990896931314827284) (lf 135801968320663) (lf 135801968320663)) (node (lf 15906676933) (lf 990893079265738760) (lf 15906676933) (lf 15906676933)) (node (lf 3178789) (lf 8707746001783609655338) (lf 3178789) (lf 3178789))) (node (node (lf 352291) (lf 94564442816556) (lf 352291) (lf 352291)) (node (lf 680003) (lf 882810541734133802) (lf 680003) (lf 680003)) (node (lf 1135039063399366828) (lf 6789203541226405904404) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3277139) (lf 7748515317645549535288) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13356032135) (lf 11543273516) (lf 8117477228414757322822) (lf 13356032135)) (node (lf 129205167022219) (lf 131953610063926) (lf 129205167022219) (lf 129205167022219)) (node (lf 12470512453668972421186) (lf 122608700686404) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 66528306077753) (lf 7453313358275015016484) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5570207763) (lf 927820694518611984) (lf 5570207763) (lf 5570207763)) (node (lf 31339638579237) (lf 105015306240008) (lf 31339638579237) (lf 31339638579237)) (node (lf 1826911) (lf 81370839941128) (lf 1826911) (lf 1826911)) (node (lf 2023647) (lf 909818389160493094) (lf 2023647) (lf 2023647))) (node (node (lf 51129237069845) (lf 1080949679992864796) (lf 51129237069845) (lf 51129237069845)) (node (lf 66524279021593) (lf 105014366797860) (lf 66524279021593) (lf 66524279021593)) (node (lf 15503777959) (lf 990899676335603720) (lf 15503777959) (lf 15503777959)) (node (lf 3326251) (lf 9003074050948594499626) (lf 3326251) (lf 3326251))) (node (node (lf 125906229469349) (lf 11543429164) (lf 125906229469349) (lf 125906229469349)) (node (lf 127007486173319) (lf 882810542271004722) (lf 127007486173319) (lf 127007486173319)) (node (lf 7584211053) (lf 8117396136133673811988) (lf 7584211053) (lf 7584211053)) (node (lf 3408225) (lf 936849884542795832) (lf 3408225) (lf 3408225)))) (node (node (node (lf 5033517067) (lf 786467) (lf 1098989367538286666) (lf 5033517067)) (node (lf 11611234469) (lf 13825212494) (lf 11611234469) (lf 11611234469)) (node (lf 16443400341) (lf 1098987173548294214) (lf 16443400341) (lf 16443400341)) (node (lf 16846315739) (lf 7453367401470543560740) (lf 16846315739) (lf 16846315739))) (node (node (lf 29138736029715) (lf 1080956277062172696) (lf 29138736029715) (lf 29138736029715)) (node (lf 64325524299813) (lf 122609640030216) (lf 64325524299813) (lf 64325524299813)) (node (lf 876647) (lf 828753594659684360) (lf 876647) (lf 876647)) (node (lf 3219847) (lf 8707800042780114944038) (lf 3219847) (lf 3219847))) (node (node (lf 270363) (lf 8043591156435308150824) (lf 270363) (lf 270363)) (node (lf 94905178124557991190806554) (lf 1062954526426628132) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 7181262891) (lf 1062970465587003400) (lf 7181262891) (lf 7181262891)) (node (lf 3359035) (lf 8117450195821876772914) (lf 3359035) (lf 3359035))) (node (node (lf 88859811120682653817520134) (lf 12080021550) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1053962173398212802) (lf 882810542673657912) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1990771) (lf 882786897804951572) (lf 1990771) (lf 1990771)) (node (lf 3178861) (lf 909835981346619452) (lf 3178861) (lf 3178861)))))) (node (node (node (node (node (lf 286725) (lf 3211631) (lf 1062958370958917692) (lf 286725)) (node (lf 819747502366670982) (lf 12214255662) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 5436432453) (lf 1004413779926663224) (lf 5436432453) (lf 5436432453)) (node (lf 7986896947) (lf 9002902902068126203924) (lf 7986896947) (lf 7986896947))) (node (node (lf 11476787339) (lf 16107724912) (lf 990906274210873424) (lf 11476787339)) (node (lf 3154468903) (lf 786518) (lf 3154468903) (lf 3154468903)) (node (lf 1613973) (lf 1004423676739420234) (lf 1613973) (lf 1613973)) (node (lf 9298289549712696230074) (lf 8707745998485074772004) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10182836931263069331474) (lf 11543085080) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 134702591025331) (lf 129755190755336) (lf 134702591025331) (lf 134702591025331)) (node (lf 106994141370981130044981282) (lf 990883183660941320) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3318163) (lf 9003074048749571244070) (lf 3318163) (lf 3318163))) (node (node (lf 188431) (lf 819747496929968168) (lf 188431) (lf 188431)) (node (lf 855786745484361882) (lf 1004396186532397094) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16040943819) (lf 6272631656766815633428) (lf 16040943819) (lf 16040943819)) (node (lf 3178813) (lf 9002902918560800620594) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1335435) (lf 3219847) (lf 129749620686908) (lf 1335435)) (node (lf 3825541157) (lf 8053850158) (lf 3825541157) (lf 3825541157)) (node (lf 100949364644900102929432590) (lf 122609505796156) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727597867061) (lf 747687702123823140) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 94568470102148) (lf 7600815242275805528080) (lf 94568470102148) (lf 94568470102148)) (node (lf 7583637521) (lf 1080977167783559246) (lf 7583637521) (lf 7583637521)) (node (lf 121510733439179) (lf 990907379560972370) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067245789) (lf 9003001990056021557284) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12282159239) (lf 92369446043676) (lf 12282159239) (lf 12282159239)) (node (lf 93696104730989123407855654) (lf 105013293056020) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7315726437) (lf 909824986230177800) (lf 7315726437) (lf 7315726437)) (node (lf 3490073) (lf 909820588183748650) (lf 3490073) (lf 3490073))) (node (node (lf 1318945) (lf 1080956277062549544) (lf 1318945) (lf 1318945)) (node (lf 11658900734477227950124) (lf 1004423674323501094) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 132507057873069) (lf 6789167512429386874900) (lf 132507057873069) (lf 132507057873069)) (node (lf 3342663) (lf 882806686598266936) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1105927) (lf 1597464) (lf 8707800059272789360708) (lf 1105927)) (node (lf 12349415588) (lf 1080962874132316212) (lf 12349415588) (lf 12349415588)) (node (lf 7584096337) (lf 909834889686761540) (lf 7584096337) (lf 7584096337)) (node (lf 8121147507) (lf 6789203550022498926628) (lf 8121147507) (lf 8121147507))) (node (node (lf 1140973577) (lf 810727103535677456) (lf 1140973577) (lf 1140973577)) (node (lf 133602810945683) (lf 105014501302310) (lf 133602810945683) (lf 133602810945683)) (node (lf 6241869853) (lf 134155384815720) (lf 6241869853) (lf 6241869853)) (node (lf 115457138689183988937637950) (lf 9002812839971183280166) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10537361547) (lf 9297996768450533867548) (lf 10537361547) (lf 10537361547)) (node (lf 9076653868811560468630) (lf 1062972117538930708) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1099008066820014244) (lf 108856349261832) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3326245) (lf 8707773023381373927466) (lf 3326245) (lf 3326245))) (node (node (lf 1466531) (lf 9297969755648862617644) (lf 1466531) (lf 1466531)) (node (lf 1613893) (lf 945860936517435434) (lf 1613893) (lf 1613893)) (node (lf 7449960495) (lf 7674647256766074994708) (lf 7449960495) (lf 7449960495)) (node (lf 3473751) (lf 7453376419664914595896) (lf 3473751) (lf 3473751)))) (node (node (node (lf 22541666230281) (lf 119852807602211) (lf 9002947965552190685254) (lf 22541666230281)) (node (lf 1417261) (lf 12482953274) (lf 1417261) (lf 1417261)) (node (lf 16309182611) (lf 1098986074036666436) (lf 16309182611) (lf 16309182611)) (node (lf 13872528070710125199416) (lf 9002839860469435924516) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10403094675) (lf 79172891050000) (lf 10403094675) (lf 10403094675)) (node (lf 64325524299827) (lf 6375833608) (lf 64325524299827) (lf 64325524299827)) (node (lf 1827035) (lf 801730896981164040) (lf 1827035) (lf 1827035)) (node (lf 8658067577) (lf 1098969576328626214) (lf 8658067577) (lf 8658067577))) (node (node (lf 10478164982626875818004) (lf 9297933724652820332584) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12416630964) (lf 1004411579561197604) (lf 12416630964) (lf 12416630964)) (node (lf 66528037642341) (lf 990902974870536200) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326257) (lf 882803388063383602) (lf 3326257) (lf 3326257))) (node (node (lf 8412526040113757855906) (lf 138550008840236) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1712325) (lf 1004413779524010034) (lf 1712325) (lf 1712325)) (node (lf 7584194641) (lf 891794094777925652) (lf 7584194641) (lf 7584194641)) (node (lf 3539297) (lf 9003002001051137835064) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 548875) (lf 3178869) (lf 111057654333500) (lf 548875)) (node (lf 1035927981061849222) (lf 1135009369000722478) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7315480645) (lf 990896933730746424) (lf 7315480645) (lf 7315480645)) (node (lf 16846332147) (lf 9002920916466635718676) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624500363) (lf 16912449603) (lf 1098992666073170000) (lf 13624500363)) (node (lf 7449468967) (lf 14630518874) (lf 7449468967) (lf 7449468967)) (node (lf 16443482261) (lf 1062972121162809418) (lf 16443482261) (lf 16443482261)) (node (lf 70926889558125) (lf 8707755005684329529380) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 99516339626131) (lf 12080021528) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973625493) (lf 134148203995144) (lf 101716973625493) (lf 101716973625493)) (node (lf 1876131) (lf 801734195516096520) (lf 1876131) (lf 1876131)) (node (lf 3211529) (lf 8707664936990316838954) (lf 3211529) (lf 3211529))) (node (node (lf 1319055) (lf 8855274917277769089064) (lf 1319055) (lf 1319055)) (node (lf 9224227823600260169882) (lf 1004403883113906214) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15772246187) (lf 7231862348601457147924) (lf 15772246187) (lf 15772246187)) (node (lf 3350935) (lf 8117504239017405317170) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3539325) (lf 7674737355146901635140) (lf 1089541)) (node (lf 57728185999397) (lf 819754093999734836) (lf 57728185999397) (lf 57728185999397)) (node (lf 8781650092566125297862) (lf 120959097602108) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13724918087124272316468) (lf 8707610890496253411364) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 3154239499) (lf 6715389541134645952528) (lf 3154239499) (lf 3154239499)) (node (lf 1369155862324903952) (lf 119853210615894) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 138003407855819) (lf 1062972121699680338) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224653533) (lf 765703200144965670) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 31337759285257) (lf 9297915703657241051164) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717107957911) (lf 891817739512496148) (lf 101717107957911) (lf 101717107957911)) (node (lf 7852630117) (lf 97863514603528) (lf 7852630117) (lf 7852630117)) (node (lf 3490077) (lf 1062942977796046890) (lf 3490077) (lf 3490077))) (node (node (lf 2214797329) (lf 1080956277062631464) (lf 2214797329) (lf 2214797329)) (node (lf 516151) (lf 1062972118746890278) (lf 516151) (lf 516151)) (node (lf 139104396091565) (lf 7453250299084138692628) (lf 139104396091565) (lf 139104396091565)) (node (lf 3359055) (lf 990893079265771576) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4764803079) (lf 11274616867) (lf 9002956971651933814852) (lf 4764803079)) (node (lf 90068884532267570048622626) (lf 1135006070466150452) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 16174948559) (lf 945863686705791044) (lf 16174948559) (lf 16174948559)) (node (lf 7986667575) (lf 7674647265562168016932) (lf 7986667575) (lf 7986667575))) (node (node (lf 14026940559) (lf 113259361976336) (lf 14026940559) (lf 14026940559)) (node (lf 6863008549520194945170) (lf 105013292728328) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 68725987057693) (lf 747678904554258440) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105567) (lf 7453313359374526644262) (lf 2105567) (lf 2105567))) (node (node (lf 14698111123) (lf 10469769244) (lf 14698111123) (lf 14698111123)) (node (lf 66524279136309) (lf 1004393987374891044) (lf 66524279136309) (lf 66524279136309)) (node (lf 7047274567) (lf 120952453562376) (lf 7047274567) (lf 7047274567)) (node (lf 3309863) (lf 8707800044979138199594) (lf 3309863) (lf 3309863))) (node (node (lf 88255274378863047984037892) (lf 8855256905078282829868) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 1062954526829281322) (lf 1630279) (lf 1630279)) (node (lf 16175194343) (lf 8707664924895688933396) (lf 16175194343) (lf 16175194343)) (node (lf 3391835) (lf 7674755362948341383224) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9740061028098951421958) (lf 12483584058) (lf 936859780147445834) (lf 9740061028098951421958)) (node (lf 33538124898341) (lf 138550948364346) (lf 33538124898341) (lf 33538124898341)) (node (lf 2007251) (lf 936857586962661446) (lf 2007251) (lf 2007251)) (node (lf 8389615707) (lf 936838887815741476) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161207443) (lf 10469212184) (lf 14161207443) (lf 14161207443)) (node (lf 33538930286629) (lf 108864469516296) (lf 33538930286629) (lf 33538930286629)) (node (lf 12987084341976450695200) (lf 909817289648668680) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658034785) (lf 8707745999584586399782) (lf 8658034785) (lf 8658034785))) (node (node (lf 10478164998020239958036) (lf 92365419561000) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1531963) (lf 1004417077119418404) (lf 1531963) (lf 1531963)) (node (lf 13282196222757368004648) (lf 990906273405468680) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3309875) (lf 97863514685490) (lf 3309875) (lf 3309875))) (node (node (lf 1368103) (lf 9298140892434703007788) (lf 1368103) (lf 1368103)) (node (lf 5302214667) (lf 105015306682418) (lf 5302214667) (lf 5302214667)) (node (lf 132507192107217) (lf 81370840268820) (lf 132507192107217) (lf 132507192107217)) (node (lf 3342691) (lf 891820483057057852) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1204357) (lf 3342709) (lf 114356189265980) (lf 1204357)) (node (lf 22542605918217) (lf 786478) (lf 22542605918217) (lf 22542605918217)) (node (lf 7315628113) (lf 1062972119954849848) (lf 7315628113) (lf 7315628113)) (node (lf 16577880243) (lf 9002947938064399990804) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537279621) (lf 9663873040) (lf 1098999263142936668) (lf 10537279621)) (node (lf 3154485265) (lf 16107044960) (lf 3154485265) (lf 3154485265)) (node (lf 12618104422856248573974) (lf 1004418179583852624) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727329235005) (lf 8707773020082839044132) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12147990677) (lf 13825064984) (lf 12147990677) (lf 12147990677)) (node (lf 828761849185206420) (lf 860278798225293332) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1892515) (lf 909820588183601160) (lf 1892515) (lf 1892515)) (node (lf 3457297) (lf 7305739408983605051434) (lf 3457297) (lf 3457297))) (node (node (lf 1269903) (lf 119858042454056) (lf 1269903) (lf 1269903)) (node (lf 33539064438813) (lf 1004410480183771174) (lf 33539064438813) (lf 33539064438813)) (node (lf 62129722712109) (lf 8707601874500905631764) (lf 62129722712109) (lf 62129722712109)) (node (lf 3227973) (lf 945853785262669874) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483200005) (lf 3441023) (lf 9002902928456405270596) (lf 2483200005)) (node (lf 7046766601) (lf 12080300084) (lf 7046766601) (lf 7046766601)) (node (lf 8781650092016033906830) (lf 129749620351036) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104664576181) (lf 7305676355290286866468) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5301985295) (lf 8855211853688846254096) (lf 5301985295) (lf 5301985295)) (node (lf 63225878437907) (lf 119854821277786) (lf 63225878437907) (lf 63225878437907)) (node (lf 9224371956933029675162) (lf 122610311299164) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609606975708) (lf 765703203097755686) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1269787) (lf 10469359644) (lf 1269787) (lf 1269787)) (node (lf 135802102669463) (lf 936853735786283028) (lf 135802102669463) (lf 135802102669463)) (node (lf 7852564517) (lf 882806686598234120) (lf 7852564517) (lf 7852564517)) (node (lf 3473695) (lf 7748515309948968140842) (lf 3473695) (lf 3473695))) (node (node (lf 10805805200) (lf 9298239969427482083368) (lf 10805805200) (lf 10805805200)) (node (lf 565315) (lf 860288695306485802) (lf 565315) (lf 565315)) (node (lf 1080994218402152620) (lf 765693307493105684) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3539279) (lf 7305793459875714990136) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13355835527) (lf 94568939110444) (lf 1062957271447568452) (lf 13355835527)) (node (lf 102815948431499) (lf 113261912113206) (lf 102815948431499) (lf 102815948431499)) (node (lf 131955422773392) (lf 107759119401023) (lf 131955422773392) (lf 131955422773392)) (node (lf 66528440393833) (lf 9002812838871671652388) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1543675923) (lf 131951059927056) (lf 1543675923) (lf 1543675923)) (node (lf 8929061901273685835922) (lf 105014500835336) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 139103053766813) (lf 882786895388639240) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056415) (lf 8707691956389057855526) (lf 2056415) (lf 2056415))) (node (node (lf 8043618171440365453450) (lf 1080949679992782876) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 31339638497305) (lf 1004400584444756004) (lf 31339638497305) (lf 31339638497305)) (node (lf 16040911015) (lf 909834881834975240) (lf 16040911015) (lf 16040911015)) (node (lf 3244331) (lf 8707854088174666743850) (lf 3244331) (lf 3244331))) (node (node (lf 95119098552453) (lf 837764095133827116) (lf 95119098552453) (lf 95119098552453)) (node (lf 15503843527) (lf 860288695843356722) (lf 15503843527) (lf 15503843527)) (node (lf 1080995317913796814) (lf 7305739396888977145876) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 3539291) (lf 9002920936257845018680) (lf 3539291) (lf 3539291)))) (node (node (node (lf 5033287691) (lf 1597526) (lf 990902975675990090) (lf 5033287691)) (node (lf 7315234853) (lf 1135009369001033786) (lf 7315234853) (lf 7315234853)) (node (lf 14832787605) (lf 108864469794886) (lf 14832787605) (lf 14832787605)) (node (lf 16980599019) (lf 1062939679261163556) (lf 16980599019) (lf 16980599019))) (node (node (lf 7748434236364146507923) (lf 11274616856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325255864357) (lf 114362027737096) (lf 64325255864357) (lf 64325255864357)) (node (lf 876645) (lf 1062939679260966920) (lf 876645) (lf 876645)) (node (lf 3162371) (lf 8707773021182350671910) (lf 3162371) (lf 3162371))) (node (node (lf 14832378013) (lf 98967321215016) (lf 14832378013) (lf 14832378013)) (node (lf 67624059232299) (lf 1004423674189283364) (lf 67624059232299) (lf 67624059232299)) (node (lf 7449976939) (lf 990907372917112840) (lf 7449976939) (lf 7449976939)) (node (lf 3506487) (lf 7453367409167124955186) (lf 3506487) (lf 3506487))) (node (node (lf 88858040197222780681601030) (lf 9298239971626505338924) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129207314800843) (lf 1099000916571226162) (lf 129207314800843) (lf 129207314800843)) (node (lf 1153054011731837136) (lf 7453367392674450538516) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 3260777) (lf 107759119401020) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 1062964968028782652) (lf 1204359)) (node (lf 7046766631) (lf 113256140750894) (lf 7046766631) (lf 7046766631)) (node (lf 1495254456089575492) (lf 122608700391484) (lf 1495254456089575492) (lf 1495254456089575492)) (node (lf 9224480056519836713138) (lf 1098959680724336660) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 774704907479498884) (lf 6346436645261274316816) (lf 774704907479498884) (lf 774704907479498884)) (node (lf 7583686673) (lf 138554572243056) (lf 7583686673) (lf 7583686673)) (node (lf 50033349713947) (lf 122609505992784) (lf 50033349713947) (lf 50033349713947)) (node (lf 114852675792889672658288700) (lf 9002947946860493013028) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3691192343) (lf 983064) (lf 3691192343) (lf 3691192343)) (node (lf 1098979476296204436) (lf 860285395295158292) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1990851) (lf 1062942977795899400) (lf 1990851) (lf 1990851)) (node (lf 3293461) (lf 828755796904312874) (lf 3293461) (lf 3293461))) (node (node (lf 1826967) (lf 138549740404776) (lf 1826967) (lf 1826967)) (node (lf 68723570810925) (lf 1004417077253636134) (lf 68723570810925) (lf 68723570810925)) (node (lf 7584194605) (lf 747678906030800916) (lf 7584194605) (lf 7584194605)) (node (lf 3162439) (lf 9003001997752602951730) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1351813) (lf 13087408144) (lf 909834883848290372) (lf 1351813)) (node (lf 101166412513444) (lf 12080578612) (lf 101166412513444) (lf 101166412513444)) (node (lf 5436465169) (lf 134153237332028) (lf 5436465169) (lf 5436465169)) (node (lf 16980549813) (lf 8117333094534983532580) (lf 16980549813) (lf 16980549813))) (node (node (lf 13892706443) (lf 927820693310390288) (lf 13892706443) (lf 13892706443)) (node (lf 102816619602099) (lf 1135039055815114848) (lf 102816619602099) (lf 102816619602099)) (node (lf 6510321755) (lf 1099000919389798492) (lf 6510321755) (lf 6510321755)) (node (lf 1056891) (lf 7231925408891845099558) (lf 1056891) (lf 1056891))) (node (node (lf 6107127819) (lf 8855247889082935050268) (lf 6107127819) (lf 6107127819)) (node (lf 7010591510958326464662) (lf 1004423673115541524) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15906676901) (lf 101162049536008) (lf 15906676901) (lf 15906676901)) (node (lf 3195173) (lf 9002893906963499352106) (lf 3195173) (lf 3195173))) (node (node (lf 417827) (lf 1135001672419229740) (lf 417827) (lf 417827)) (node (lf 1614019) (lf 1004410480452206634) (lf 1614019) (lf 1614019)) (node (lf 1957999) (lf 801722101559345172) (lf 1957999) (lf 1957999)) (node (lf 3293523) (lf 8117450199120411656248) (lf 3293523) (lf 3293523)))) (node (node (node (lf 891803995751956615) (lf 13087637548) (lf 9002920943954426413126) (lf 891803995751956615)) (node (lf 837764100167843978) (lf 12214796342) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12470512451469747699730) (lf 1062957271447273535) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 113643749955258445950943288) (lf 7674674287159932289060) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5570224147) (lf 8855364976076177129488) (lf 5570224147) (lf 5570224147)) (node (lf 31339638579221) (lf 122607492284424) (lf 31339638579221) (lf 31339638579221)) (node (lf 794719) (lf 1062930883167813640) (lf 794719) (lf 794719)) (node (lf 1958111) (lf 936839987327369254) (lf 1958111) (lf 1958111))) (node (node (lf 33537319477269) (lf 9298239962830412316700) (lf 33537319477269) (lf 33537319477269)) (node (lf 11511025036863824265240) (lf 122606552842276) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1108016365720617126) (lf 107759119400968) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3359023) (lf 828760191998033970) (lf 3359023) (lf 3359023))) (node (node (lf 125905424130181) (lf 119858310889516) (lf 125905424130181) (lf 125905424130181)) (node (lf 1035941177349128326) (lf 1004410480989077554) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584211049) (lf 828743702276407316) (lf 7584211049) (lf 7584211049)) (node (lf 3440993) (lf 8707800052675719594040) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1171595) (lf 1335392) (lf 9003074068540780544074) (lf 1171595)) (node (lf 130303739125925) (lf 131955220676686) (lf 130303739125925) (lf 130303739125925)) (node (lf 1810629) (lf 1099000917913403462) (lf 1810629) (lf 1810629)) (node (lf 16846315707) (lf 7674728330355460833316) (lf 16846315707) (lf 16846315707))) (node (node (lf 15944596496389) (lf 92367030124568) (lf 15944596496389) (lf 15944596496389)) (node (lf 64325524299797) (lf 120959097602056) (lf 64325524299797) (lf 64325524299797)) (node (lf 942183) (lf 91263491948552) (lf 942183) (lf 942183)) (node (lf 3227907) (lf 990883184466690086) (lf 3227907) (lf 3227907))) (node (node (lf 270359) (lf 810740298346299432) (lf 270359) (lf 270359)) (node (lf 102816351084699) (lf 1062972118612672548) (lf 102816351084699) (lf 102816351084699)) (node (lf 16040960235) (lf 1098999263142838280) (lf 16040960235) (lf 16040960235)) (node (lf 3391803) (lf 882803390479368242) (lf 3391803) (lf 3391803))) (node (node (lf 100616656707719) (lf 98962489376814) (lf 100616656707719) (lf 100616656707719)) (node (lf 981897982089117834) (lf 1004410481391730744) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7986913395) (lf 8707745989688981749780) (lf 7986913395) (lf 7986913395)) (node (lf 3195245) (lf 936857579513495612) (lf 3195245) (lf 3195245)))))))
set_option maxRecDepth 524288 in
private def p38948 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x137c27651858766461286ec4e721b945ae1d9916aa2a707048a95155838245528adc57d22b544be1e1912ea2630f0c89851398c3a44e288fc3c3223d43be0e390eea24b0f0c892510f8772443a88dc4e722351d8e1d98762a18b135c86250b9808642e20f5c1c103d507960e081e483cf07040f3443789d210da12fc1c504bd098e0e2826284c3071413044b389ce12ca202c3c308090ffe1e183fe87fb0f0c1fe50c1838e4302218c4e9086110be274842e886b13a421a4341876a0d021a2c3b506890d1e1da8346871f0ecc1c7438987660e221c3c3b3070d08360e1820c8413070c104420f8386083a167c1c7059d0b4e0e382d288d30f1423442078386081a19fc3b5067d0d0e1da834285af071c16b42d1838e0b4216ac1c705a909960e2826487bf0f041ef440187861002201c3c3080512ee27384ba896f139c25b44b589ce12d225cc4e7097142de1e190b6a31f0f048c751758a7e45d289fc543227d45660e09158a293036c15d9149021546b68c980d2a35704c48d4c7df0e4b207c39251a780720f228d2c10b22a20f228d1c5130c8546863bb87c98fca1f223bac81f0ee9467e1038209002614240f5519d8c5e466e1e491998f3620528cbc0db22f9465638f8814a327015410551918b4a16ac291518f80ba15741ef518d838e19ec33a82d687930edc1e450b182a242c28c5c2a10546235a8c4c67909ae1ada8c3c50901511cc63c88730a30b19ec1c444f389be13ca8c1c5cf0b9a148a8c0c7df103b207c40e517fa2fe23dc1aa8984a2ff0d741a98912a29f15148a7517d876e00e40849151079145ce8b9891ea2f745b44a951798de616bc35a51778de6445c8b88522a2db45b44f25175807e0a0c054438b87660e2a3aec78f0eb945ce4ce835114bd45c62ad85570dc50aee0df82baa2df0a7c50d516d872e29b28b5c67b0715445e3799116a2d31fe4389c7d90e250e361d9838ca2cf0ecc33d838ca2cb1b9c313869e83db07042a1830b03d9458e295856ea2c314ac1e4515f838208ec1a1820ea17f42fc8af8a2d06aa28fa8afd0bf121d4576021811a9a17342c10f8d80a2b706f403e82528f371f643cd51598a8a01140f551578a86190a38fc7d90e3d455601f81e4a2a700fc0f651518f3a1c863c78720a29f011405450c38aba430a8a6c09b012a1af402a802ca27f070418a913ea20714bc0199102a2971d4c39e51498ed21c628a3c3c109d20f7a8a2c07d04a11da64128768a287167c2cd89f2a2830704187913f808607aa89ec29d117944ee89d85370a66416a89dce870a5e3a2289cc0f508d10ca61d78328a23b0f04274911d173d44de01690c7059a0d0a89ac27d226700fc0545131810a0ffa897c14b028e0ffa3afc8330ebd44b626f84f102ce44ae3ee912990561cb2893c6770cea148a0f4c5870bad02a60e081e8814b029400a80a88417070c1055125810a1002861c1c3218535966ac8d73081e3592891c67909ae1ae2890c13b0949447e0428402a23b01741ef511b8cfa118c25b47e38fca1f8a88cc03d21a200b288bc5cd0dc5445627383b30d0a1b8a889c2ed01b6042a888c52d03a1443e2a9805307a9443604585170a2a1444132814d0059442e10b9109839e441e03591058e7e1c3e413870ea20706e417e827b03a544063e188330e4543fe11881cea1fb08ac13481cea1f71a4c31850f983720bf413781d2a1ef027c0b88175034943d63cb880190322002879c2fd21e31a5431847038e06204c31850ef8c361a1416a50ed81ba042a875c5370602074a874c1ad031213bc39988330fb5439e1de860301ba1182872c10b21c71d0c38ec8090e39438639387e51041437e1d7811f0c9a0cac33287731066206a86ec679096d436e1e190da8bf7434408d45f58bea1b342fd50db8b1e023c20047079f6608ec77246fd8a521c3c38986fd0e0e20443fc862f09fe15ba3b1c68307111c062f2852704f21a5415687630eca1bf438087ff0fea168c86bc4fd0ad9434607380e5034942e60e0830f0476079284ec769104a203a3a4d0d70e911e961398e3e8d7b05c40ba8095034a03943d246bb8d761b2435e47a583860284016817102ea42723a8c1c7061a42e2219c4e908651c2e38587508f3f1f643d246f98df21e7a003c007000a0b9c86850d98f3e435e41287f08f5b20343d64753904a1d4a799c57b0af23cca3dec7030f7943562a783d2a1a715bc3f9c6fd0fe543461b8860505791db6381876c8f431bf43d0474b904e1d2a3aac74b104e1d52867c6ed0cc143364128748a1971dac3abc8190ead43260e081ec8e2f1f842dec80d0e2d16e62de850b0b71431e09381250059431633c814b096d430e02e820ca1830c1407482d28697430452f834b133943061a78359130942fe85f835b069e244a85fca5f069a247a85ec5eb0bce3fa285dc4191add42e6074861305a542de0a3814b080542d60e180230a2a083a859cfe705fa3982856c32d06cd073e0dc81cea14b070c28982cb041d391e72390a5215a39e416e8f72a1631b4436482570719391e72382f305b60bbc72b50af8da21b240a4838aa15b0b8417b8e48a157221c854c83f053e2192852ce472149429e074802d0a3e0b52723d0a705ce0bf472350a79cce0b8c7b250a59cb23d7c1758fb4a147179c2f59026a143179c2f58fa0a13f015484ec0590349) (ReplayFast.packedGroup 6 0x2e12950c3b3076a0b44167850d002e07aa94fc6050c5d46868d08496a53b25dc1a8890ea537150c0f5511388a6444a1d6c3ad0ce21fa28f9c61b23e54a66461844914751a8633886a0a52f00dc0e551f7816e47da94ac6cb0db617ca949c64b0242125a91ec1b3015a48f4279510580da44140e852918c96048437781b102621c8c39287c30fbe125c27983cf08720fa234fc6eb0d3d4a3e05c80bb00594a3609c867106f14a2e3298346a51312fc1f6843b20d94a1e327812306554a161d1824b23cd4a0e267816aa50304843258494a4ff1dd43c0527d89a246fa93dc7470e7149e61588621063949de6c082291d5149d629c83c8a37f0e6c8df5273846a089c7545271a4e208dc1148e62a4e334fc1158ce88d8b1f7c3f0881d1016199436285eca4df13cc93487798ef21f9a936d0c7005a0b041a1526b8026029a88cc083038a4462933c083014d450e933914313e145de0d6813b098645dc8d7525f86aa497a934c355023e19341955267a286168455f417f8c96498441087e30f9213cc0bf8494a4cb16743515263836204ca930c64b0cc1273608f81211399497e08f925c81df03cc07781a492b7132c26684bf12b5497637791df8362477a92dc013003a029a92cc3b302920692907c0c10ba2483a92bc1490719495636485f8a40723642218a80a14b4294901522d824648b2929c30923e1494616c92391c8d493e041924d8b0a098a925c08304c546ee33991baa49305248b552478246193c0c487770651491629d8642a48701340fe524187ca10da91fc66f0d41488e9118168a47b109491dc7b30fc148e607482ce8d3f46bc8a2869ea46f1de43634a21815a02ac5105235a28a13c2919c6d3096d48c61e283c3096948be0a4817aa45b193c194522b803e046a914d22102651ede39987b6a44f43542915225829e0692538c6710cde29c28ded1bd02d5488e3978782a37f04e433891bf02d548863928728813f00f404f472d899e1cb290fc7f30a0d48763f98794a4371b6435c52198d0609641c651f5876647d290bd145235d48560cb80d2a42716bc2fa520984ae4822908c7c50fbd483e1ec8434a41b1f3c3ee51d3a3a60f22905c7c30fb613ca904c2c900594796124813923c9481e0a28147005948160f78244a3cb0e6c8f2520386720b4a900c7cf0f6147fe0a49166a3530514088817a826b13cc8d48134a3fb1b2c36986b8a3f71bcc2d785f2a3f30fb48fbc5c9084947d633f838b23e7185c37151f1808643228f7c7f30e7d47b62c68264a3d71a0c1c651c5873647128f4c4cf0dd613c28f3c13923cb19c41bd51e38b0a09828f0c7eb0f8a125a8efc4f3235204ca8eec7f30ffd476e0f78240a3b304e48ebc16b22521f7427651d583a2474e3a3879ca3a319cc1f684a4a39f431c1a251cd816e109a8e5c685097547262d68522a38f0264049802ca38b04e426781ad22ed470e01e80a0a38302ec06951bf8d4246f6398882ea377050425241e78a7e079a8dcc14b097146de2e28424a36b19bc25251b382aa1a1425c51b1835a13c28bbd12b02d51d863f18760a2e704e40b55161810a029a8afc679097145363de8798a28b20243ee513d8f361cda89bc75d0e7144b61ef83e8a2431c1439b511783121fb2889c5d10869444629a919ca21719bc40c50fd8dd643ee26791aea1f311542fa50f781ea187416a50f3838645da875c03d229943a601e90f6a1bf457c10550d5876a44da853c4df21d120ee0d6912c907300cc88544ef8dde13ba41bc52f21f520d629b90f290670d5486f4831838e429a415c03522c120a633b9116904f45fc8b94825854e44f240fc57d22892066270912090270ee486a480d806e43aa3f2c53721f11f660dc91108fab00e488947918a5a43f20e5c1b90395093e0de824e84a706f41294255837a0952128c1bd04a113c626f84f087ab0ee41ea432b875e0caa0fec1bb03f907e60dd81f883f706ec0fd41f7837607da193c3af064d0c961d7832485270ec414941d1837207420e6c1b9039909360de824c83a706e40e942bd837e0af215cc1bf0571117e1de845e87a70ee41e9445d877a1172252c4e10949109627284248e671e4439947858f221e123bcc7910ef106263f281888e5f1f9439747b58fca1ed23c7c7e50fa91c9e3f2872680231e3c00847678f1e1d9a3a3c78f0e8d1c563c787148ee31e3c3b847058fb21c123dfc7d90f7d202e406880a8f6720343d947c5903e1f12404c82b10511f3e41587ce8f5720ac3d5477f90561dfa3f4c8330fd11c2641987088f9b20cc3e647c390661f0a3d7c8330f5d1df6419877c8ee720cc3b948079012204a3c5c8090f15050e40c81428f1320643c4476590321d922e5c8270b951cee412873a8def209437b47b9904a1ee2363c83b0d8d1fbe41a86c68fdb20e436347eb906e1b1a3f4c8310d8d172e40385ca8a0f1fac283473b8fd2141a39cc7ef0a0d1cde3f6850683131ce40c447358e6e0622399c73b03111ca639a81888e131ccc0c441438e52050a008c70900211c1638280108dff1bfc00846fb8df6004237bc6f700211cb60d684df09e21f74415872d027205a441486710d3e1f6c419877d05da0de21bec3ad06f90de61d6837886f70eb41bd44a389c2128a24ac4e30929125e2718496884f13942134461877a11828d7c4df09dd13ae26f84ea89db)) (q (ReplayFast.packedGroup 6 0x31f2970cb6118c209ec60e43a587660ed462c8b79198a33045f7803b0c260b4416c8c3504f60e921d5c3ab18b231be6378b02a58b020c1324c6f971a31dc0278b79007633041da822904ee073c39e87450df21c4c03580c5081e32240428c8115f6083c009828501452bee2888549224a2b3621083d287570eac5668aeb160e103c5798c8115f615ec56d4afb881e2bcc95c860b076a31bc1088207041200742888afb0806129c20c8afe98df00ec923827718dd4ae6207803b076e491c0df85070e721e843a392af04224ad613b81cea55f2e341da82070412011c00e851115de2bcc20084211025491e5c6854f15dd2b3656983ab837e2e341d983b507560844118820704122d845b28b8116fa011c00e85110a920edc1328b510af6103c5b484010842204c3d092470a0d0eae5c68acd0756310c5b28c79254b4a942078c6aa54b00ec5c68c81178209c4951d1d3039d0eae1d58b6116fa103c5b4854f077206fc6408b510af62b2439b92478c162dc420c847516e93276288820e959300d4303c79b07910eae2a7804f07722e3437081a1075600cc64e8ac918c2491c303873d0e8a1cfc5de86f90e261fcc640881300d615b421b8c4b818a176422284571895491e3ec8ca385c6307264ec0331933153c02783b910561e743ca87150e8e1fcc64ac06b039e0a942b64c8d8a9e3022640c3b3175131be0e78c098e7e2ec63f98bad8bca15b2566c3b30756319c63e8acd170233241db803b0c0e2f4c2078c911753021495a46078a9e013c0df857b04e2073c39e87450e7e1be439d87130fe6204c1ea860b0c12181c036856d0ade171494086ed0f921fb25d2c03305d61f625c8c54f07721be439d88130afa15ec210840119192cde8f7856c95ef15ec39d4ad7841e144420048678a260b5a3ddc0af15ae0f9c3dd47a38f7a1e8a3ddc3b50f76209c1b58c088f772e346378af7009e0ee40d086e1086a0844236848708fe12145c88c9d192a2cdc64c8ca32262153c06e8603006214a4640849b08c21f043dd87150f421fcc03588130ada0fbc008829f10cd2e865bc823b18252e6e27280b703112e5612f8bb4970b09845da4b4d81b60ba49574ad788722b5c5c28b4d17231b640cc846d08fe12da5c2c43915ae11fc5c2840915e6322421c86e103421b440c885f901a6032c2f588e591ca10ec46f4b8d876a2e262ae805d041d2e1621c81a10322034c21c8ad715fe32d40cc86d909721b4421c86e10bf2032c2f588df11ca4a244704b4d876a0ff41ff8b178a2200741074ad78dc206841da843507ae0f641074ac78b06447a447c01d01411e2e14280a6874b474c0e940af815e2e42059c54f0e7502be0578b89158e2ec405983b325460e941b88b850502020c1328bad0b1e2e6c208840f17290e9656b888f254a02bc5c48ac717622d345d4852d05b202cc01b81d30e861e2c39e876925d20af41d2860b02c62e8423a8ba4815f2b1c5d88ba915ae2d3495283b3060e2e341178b1715ae2d345d4852d254a0b64059888f006e074c3a2871f25d202bc0854b95972a122c5d240af958e2ec456b8b4d175214b495282d90166223c01b81d30e8a0e6c0574b17847e2622563cad7169a2ea429692a505b202cc447803703a61d0c40387450e3e1cf43dc92e901f22b1c1d983ab076a1884970831f063a0d2415892e7174243b422f815b02be18c441a839b175a274c5298a0b0502491c1448b84911f02cc56b8b4d175214b495282d9162e223c1a48313060a2e445c492ed042207343a1878b25de4bc41b88b8525724b12978c3b3076a294c48a83a524d2047c0d487770e4e04c295cd2a5162e223c1898bb117522b5c5a682d9016614b49768211039a1d044008b9105022eb495c86950bca168a977cad7169a4a9416c80b3175214b49768211039a1d0c4038b17111e0c4c5d892e10c5d4bb644792eb876a0daa447c3b5171a223c41352df876a281c1aa890a911f2b5c11f40b395ae2d3496f826725a102be38f92a505b22b5c5a6803725d2042c08481a903722b1c1d983ab076a18fc550888f14de298450e92690272047c3bb8189016602bc38252e18c0a4b845c452e981ba036c5d08b8925cf0ecc1da92e581ea187416b52e38b0616ca970c3b3076a17f430182d701ea2e8296fc26917094ae62bd92b917094b7640085a2a5b3000c002825321960af2966c45301a54a8e1d989d325a24a8a56bcad725a22e1496992d915ae4b345c683b525b7272c1aa89e4a5b32b5c9688b8504d62e4296bc8d925ab0a5c50d52d387662454485824b120d4b461d992b0a59f19744f252cda54a0c0c5c48b9106222b5c962c3b3258a4b1c5c292cb84d64b261b889d2a58f0ecc8f152c597522ec45c886d90dc21b442f98bad0d6a1794961c69504f227da56bd2a50db20ecc36881d503c644d48ba8b85175a2e4456b8b8d06220c0c5d886b517121a541b88a6e95af2e4495281e303aa44d45c2917507664b0c1858b8906e22b5c4c452c397222eb436c86d117621ad434a899f15af08cc56b52c18212465431752bf8c260b4295ec53f0506454a95dc45122494ae61d985750af209940478b9aa56f0dc415e52b58b1e0992959c3b506cd4ac6041825ea55f042487187d8a55b153c02783d4a557153c8b152a98c16038c22f52a7876a42fa952c3b506ce42fc5c652a386e2) (q (ReplayFast.packedGroup 6 0x2c0c02786d90da20ed4035806d018a04bc05280a316824b4c00e8315041e1adc97dc5110b754bd6581803519554b4e5818179168204bc96952f3876a081c00980a885b70b6c1418cc0a5d301ac655c7150f3a0f2216dcca318b24abc5e681bd171a31dc581804f076e0ed42bd82db25d20844103820910ce0074288854917de103c6448401080610841e987a10a0e182c20c8cab094e32d216dcc59255e2f345c68c771606013c0e483b50e1a1be42078c8915f630d41048ba103aa4bc416d8beea5d32c0c01a83c904ce2e3463b8b03009e00d40358c35018a01b49578bcd0af61e4c3cb875310024ba414f824f12da0dc40ea92f117dd4ba601f92af179a15ec58185a30d2a1a642078cc5196a322495c808518260284097817916814abe6408c8925c2103c6604b1787660ed41308b1704bd328e6518c590a6a14c46628cc125724abc5e692e184fe4b1a95cc1c3076a08ec188919ea55f328c62c8535198a304c95792f117de0b6c61a52af98262c0c1d9830b062a2fbc61a8b4106e204bc48a4ca38a4e14ac2948c6122ea2d965758c6704762ff465192c7177a4af418a8b64994709fc0ea8c1d177a4afc16dc2db19452d9660e8b2b159309ac097890684e31eec13882dd85ba14b42958b6085bb316429c8b7884e31eec057827105ba2d945648c5900760e941148b02989714442d94ac9815e1eec5b2827105ba2b249578c4a8f8f1ecc3e352af84e20b745b283ab00760edc0dc83b3076a084411882070412219c923801d0a222b74132860515b64ae439e86f90e7615f495752b98766099456d87e515c9312e05787bb171a310c2a78aeb0066013c11881d10e7a1d1439f86f90e261fcc1e9806b0ada108462552b58bb216da564c0af0f762d94564827105ba0ed495a803b07921e743a381d103a608441188267041214242888b0d0c7e16ea95ac7bb18ce14ec31f92b504622baa95ac0af171a1eec621854f03720ed4955873d0e8a1cfc3a987130fe615b42ec85b30b7214442c1858504ce083c6238bbd008e207c5758033053e01aa955c1d100662baa952c3b3076a4a8e07482d6a53b048493090e102612d965b08b6516f130262ec856c96db160c8924b65971a2d94604821115a6153c02783b710561e4c37c83d308421e543f9879d0e2a00d4035856d018a11142ec845716d930261da882706d62d62564cac9181131be94e897298130ed485f836716b12b2613882dd171a2b246048c7718fa2e341da8a3f0cba0d9c6004c09981231bc882c3b5217e0d9c6094c6fa56631ba638c03b18e2074263cc04f00d931be01d83b9147e31e45cacb0d0cba2b82564cc09159200dc13882dd171a0edc5ca8c7718de31e611881d10e8a1e6c4154c6f971a2bba5cac3b5172a2c0c1d58211045e0d945704b95809e2e5463792b3182531be01b812f045a4412564c27105ba31bc5648c7925462e549528c9917994a966518c34a5472b2416e8b8d19322f045c68c2119470ecc1b88a3299330a049634c7998f212245a04c7998de0eac11792b315c131be2448b2a98130ed485f836717f92e4628c864285bb0b6497882dd16c2328c5ee42dd85ba0b649788b55170a4acc5ac4b8585b62d7216ec2d915920b8c16e92b317f12b269788bef159208c456e4ac995922bce01d92a29593099c9638bb504de2f62138c27115e60b649788b8515922de41758bee95930b649788b8d17222d945be8b550c0a2b225c8c2d925e22e341da82eb00762f845f892f3040e084497a92b4970b2d841758bdc95e72e345798c4318b22d84630854f15d608c40198c0903a12bce1388b8d170a18146378b9116ca31e4579823125492bce5c68c79081e4ae4579857b19022f025c8cc6f17222df45ca8b0698e31cfc3f992aa972b00ec1188c98972331bc3028b9115932b245694acd8f3e2b342004ac98a9e06fc1db840f16d232045a8857b15921cda5c8c60507660ed41d582110462081c10492b9003a14442bd826515b52e161388b8516f22fbc01d886704220e925c2c3b7171a2e145b28be118f206e401d92e710ce31c4108860303a21cf43a287430f36201c4158631248e166439d4b85970a219c1088b9107562df25c8c86704224b9c2a783b707660ed41d58b710c062e4410785110a260b5c01280e904ca2c4c5a88039037a15ec89e83c897230edc1d983b5008e007400f82d715a6146441582650f262d440de8b9090cf0ecc1da82070412007c43343ab80760e968e981d084e32e341d983b507560e9413882d9170a4b8400f82d70a26184c1048c6718fa2c345c08cc9042200d45ca52e184e20b645c283b5040e083c108854925d22d8463092e11812073297cc04f025e01b2974c3b5040e084416c8b8d25f64ba497c8b64a5f72df497cc03b25ef474c3ec52e987660ed4107851305ae03a42a4820704220b649748b13176300e41e48bb10f294ba601d8b95991a1f625c2cb8d076a2f745f08b5517e200ec979820704224bd43ec4271971a0ecc1da92e9257e4bc45aa8bf100762e5428892f3040e084497a81cf04ce09c45c252f584223232979cb950a2200ec1d9801d04ca2b745da8231191a09c40e74b9580760ecc1da8209041e084400e8c8d039e099c1388b94a5e30ecc1da92ef85a20b3c28992ed803e083a95fc3b3076a319c95f8bdca5d30ecc1da8be1257e) (ReplayFast.packedGroup 6 0xb443098c1898430ed41b5821100760ed46108366a26f06440cc848102f5441618083a4a1e3084c0574cb1848631623a8c60321e10f5626a80a08557090c0e480af07660ed43a892a52472146428682d9060a0f545fe8c1d007a322410a8bbd04de073439e87410ea61d946448bbd015e0aac0628cab850e0aa2155cc89177a32ac6448bbd015e06ec3688287050a207c1558c470bb22b1c04285b323120282655c0af19470a1c4dd43d5876a0ecc91c82d9015e00ec1ea88170e8e1f9610981d087ab0ed41d99239060a0b6495285190bfa0ac464483d50c621f945dc869709062f223f2cc350076474c3f24c91815e0a1c96f43d5807602bc1ea821507490aae14382aa99130ecc9624c2185b20e92121c0af07660ed410c82430076308491c82d925ed31f60358c0503f531ae32e862e9843090c610803b07660ed463582d9059e0b44012851904ca2c6c1e4879d0e8e1e42610c243184231ae01d80af04324bda621c28712d93086121803b015e154497383b3076a0b6418082cf05a2035401285fd0a32184c1328bd319621e441db80af03761cf43dc873b08c215ec2be849919922b1c648424385620ecc1da824305b248e495f83011655090e9738c4f077a02bc2a8821903760ecc1da8243059e48e416880d5004a2cac2fe8519006e09943ec8bbd0e7a1ee439d84610af615f424c8c61158e311a121c0af04324aac575873d219a02bc2a88219009a07ec1218c611932219e1438bbc848702bc10c85510e7e1fcc3a1880710ce072405781ef076a30846338307048645fc5fe4c21a5ce313c30188351839301614f856c97cb153c027856d00d611141e94b958a9e2d925c6c06b22d215b25b2c5eb0ad92c0e1b892d8959b1fc42b64ac9852e2862433c5e50ad5204e2a7856c8f770a7c48543d5876a30643a88bd685b7146413242b781b603745aa92e716e109c601a92e8815f1eec0578b8d04e2328c16d8ac904ce2d941ea8211047607545fe8c0125e20edc2a78bd7037e219c15b85750e7618143058c1908de302a15bcb8d18022b8402781bf17fa00d41db881318320adc03986f701c6302c23e80db16450ade60086f907a610843a981bf076609946108401176e1cec602807d22b60adc37b4813971a3004570804f0df206fc5fe8035076e18144098b230e7630840df8ae1171a30040278bfd006a0edc03986f701c611c460548678fe20a0c58148138c0a06fc1db80db07921e4c37c873b0dee01cc61043d596ca2b2416d8ca3171a070c1da82070412467c4338047003a1424288854907aa2bac5708add22824ae45678b0d00722f921eac3b3076a08242888207003a09940e1919f05b21524284804710ce2d94564826719462e341ea8c4317fa2f745de83b922824ae40df8b2b18ce307406d860506e22f0415e8c47159a1dba1eac3b504121444103801d0a92144c00f804710ce070c8cf8b651592099c16d8ca3171a00d41ea881317ca31ac3058c7d18022e546054c7d876a08242888207003a1524289801f008e2e3495c8c7d19622e565f086d903320f4c2108401172931ae0df83b707660ed41048511040e007413281c3233e0b642a48047171a0f243c986f90ed21cec61092b916922f4c61f80db256d30861d9826518022edc1e9857d084210046024be584ce204c1da836b0c420c6a409c1bf076e0ecc132830f227e30045db8c1917f218141b88bc1180a1004210881317c31be43c983c8978315f489b915a87ab00d45c683b707660ed41048511040e007413285490a26007c023886719461b640cc8be1176a06f41e487930df20f4c1ea842108022f942be807d0e761bdc22d8be9172b11a423584b896cb0ed44138ac903aa4a9a597c3b5104d2b2616d8ca3171a2c5c655821104762b245fe8c4315d6013c59787f10ff21da43898b65005e010c036812f16552d965de8bfd0dc21b44882803116562bbc633865d16ca14fc63085f30bca09b44fa4b6595de319c9298bdd000e3072597cb8d1886153c11d8bfd0422328c2b7856d0cba17945b28c60959332ac11d8211162e2e341d983b519122e5401a803f159230045db854f009e01ac06280a300e600740128085041e301428485110a2615f416b8bd7081e30542db85d917f215b413583710fe21d4c1294ac9971a3224655823b172a00fc01a83b704222c5c1d983b5220a2f040de8b2f00da01c402380c5041e1424289854922a6028c5648025010a31f416b8c6b0cba2f842be91630c0a487a597c12f165e2bbc63e865d13ca09ac6105105809e31e403583b5220a4b6a8c3c3551395441614b92df143532ae1da8207002632aa5cacb1715b60ecc5ca803f03da2b749658ae4972b2b841da8b0d172a4414009820703b642fa882d105248e32ac10891630c0f181c3fc5105962e2b6c923802f00722b3c655821122c61fc43b4910524a62b740038ae4a20b14340ee92a5147e0b8456e4cab876a461c1044c898e2a1fec655802f006a00e49238acf21722b845778b95046a458a577c543062a4322564caef062a30845648b2e974315d42db4b03982a30042a78bac85b7328c62c82db25ea0ed45818509041207748824b03974233045c68c771606013c01a92f3042201ac01f80c5014602142078c8897434abc5e68b03006a14fc97992f5042214fc97981c9174200fc8648b8d18ee)))) (q (q (ReplayFast.packedGroup 6 0x1da41db80db0216058c240846f194e182c15e82bb06e20e6c5e481f314392f1e29c803b163e2f6417d87e50e8a1c7c5e3816317d12cae29c803b1656474c3f243a58f7a0e9458d4c0f857a1f54605c39b0c612fa62408bea978f042c06e846f17d12dd623784811816303c59ec4c716d12cae5ba8b1f06022fd2539cb3d08322d1227bc2ab04862f740578b2b14e60c8c5fe80db05d200dc60e8bc70fca13dc27c853318c232645de826f06e24a5c15e81f10ed61d5c1274bc7983a2f7459580db05d200dc1da87450e3e042c0b18c5309020c741b34a73815e084c06d82e9006e2e046338c1d178e29cc0e54bc781b61cf43a287690e3e0aec085860b02c6313c23a8c52973700940514b818a6e18140e882bb0ed21cf25bac2eb05d22d225b8c32318292da6071860b08c12d56143881e96272e6c3f641f3815e06ec1d981f503e61ce437b857500e60992539c26704de4b445de4947801a0af23f2c7e5015d1ef66408c991666103c5a243a586e20e9216eca7314ee130c4a342ab84862d841558b5905ba4aca1d2c28713f50b765aa82dd16260e943de4b07900e200a1d2cb5906262e0429a82d916ba0e941b88605057a1dbc3b587690f7e1d5c40786310d121a5434b8b7d16ea05e4583915b16d22b1c24c84a708c22dc216ecb5501f20b7418e4b858c164ada5bcc2bd0ee21ce25a8c7690f0d2c1e1d9894507660e8c53742dd96ba02bc1d982dd16fa32645a88ad386e2322216ec41905b9294e0ac91a480a306ec03a80510021250e3b482ba856f0ed451642ab96aa0aac29882b716f923ce24d8460856f32645a880af06460ecc1da8a5306e22d72155cb5505562c4c5c2848917020adc30280af06460ed407182bb0ede1da43df880f08c218c485f81170906250c2648b74874b038c15bc47116e10aae5aa80af06460d240f783b515a608f410d812f11e5090e12182ab16c22c1c15b8b81061a2d741d28b51226e02bc1d98287141624dc1cd863f14390ade12182ab16c20adc3decb51074b320464c8b69081e2df215bc24325ce0aac5b88603074a2c1c16c8b61056e4a9458983b3076a0b5c06a8b790c6218bc3738039015e1b640cc87bd178e2df45638499096e118425e87c10e42042c08481a9237e32261438a0a978f090c97382ab16e20e9458382d916c20adc9528b1316f21d445ae47bd96e2180c5bc863100721b640cc84bb0f7a1e641e447bd8d1200e438e87bd021611840ac84c909b62dd25bcc03923350ade9738b710c060b6428c8c8916a22de45be82b7194618c440787b908c2126488f8b6900fa15f45e3826b16b9328e28c8c8916a20b1c28f850d015e1a242dd828716ba1a5c5ba8ca300fa2da456383b314160e6c26a8936994702bc14382d9076e071c0dd83b314160e6c49b8179012a0274589802d0072042c0238c918dee1c6215bcb7916fa4b9c00682b716260c145ac8b5d0a3232245a88b710c060b641358ca3192218ba651c8170ece203c01e8c8916a202bc36c8199178e15f45b48085158e12dc0bc80a1018a086c6554bc78ea632245a88bc7015d2de628c8c8916a24b9c5b8860305b202bc2bd8b79001a2d7434a82730c62203c3a98bc7850e09425bcc51919122d442bd92e716e2180c5bc87bf178e1182583c3b3076a0b3c91c82d1004a184c5834b79876e02bc0dd87370aa22de25e3c499081e447c5b44b07876614641328b5117022c4c0578b5d05fe3302155c3a5048602bc0dd83b3076a2f1c5838ca3059e0b4401285fd0a3209948b682ab17a60edc2bd8b0d220a33128cfc2f113f945b61d983b519460b3c1688519004a09945838593178e467c05786d90dc21b448b68b1b0d6a2c9c5a085f30d2a0a1c2f28a2aa2db0ecc1da8ca3059e0b4428c802504ca17f45838593178e0e9405786d90da245b45de86b5183a0a1c17f8695140545b61db8593015e06ec36c86d10d6a32c45dc857b15ca30d4882c82b0aa244f2658c2ff0d2a2902651cb07233e0e9497382d90606328c6588bfd1646302c5fc803923361d42658cca3160e2f1c36885930db21ad405792a719622ee434a821b04f2279c0ea899e996302bc10d826d050e45b44dd4ca386062f1c61f8c19254e32c45e94b07978e090c5838ca2978f0ecc1da861306160b42583d19f220a2f1c5a28b07182a0be49508c39254e32c45e752a784fa4b42658c0af04360a1c8b68cb0a54302bc1d983b505a214646448bcf19830a1c4fe4b07876e02bc1d983b506060b449508519042232245838cc1254e2f3a5e3c3a5178d4a9e026882b0aa20a1c3c99247a19a07ea8cfc3b3076a0c2491c516d83aa25b2610c65d22f52f1e970853f25ce0ecc14192bd24a60b641818c2116362f1c5db8bb90072467c8768bcd0cba45b28cfc6030e3e2054317865d1799308614180af233e30845fc519fa33e02bc1438c350cba286a8cfc283196145fe097917ca20b3184970828321e32ef460e8cb1984202ba1d2c243015e0e9429a852f16c231849708283183a30845de43a584860aac29883a5194702bc5c08cc925c20a0c61f8bd3184309ac65143a58a560ecc1da861305a20c2c5bc42dd89022dd2155c2b116c24afc1858c668487072416e8cb10556090c5a0803b184243c488283a4a283007405143a5a1e200ec8a083a4a2c7005c01280a0a2830ecc1da82d905ea) (ReplayFast.packedGroup 6 0x150c58c92bd22ea0a0c358830b042216e42dd8b210bb215d40df860b14f3487c2b64491862a07b452986d70336124453c8b47257a0a0c181838b15a22ab423f8b2c955b2c840df84e909ce44c459a83bb16961fdc2948b1910561e4c8f1873b0afa2c7253cc315155a29e45964aad88fe07b253cc315145713a42739131081e2cd23fbc4e70c06181459d92df16411246529831503da2d2c592865d09ce13a48988b3509222d1c5a586d70d9e139c2748b290d6a1a5455683ed157912465a58b250cba14a458c803f257a45d414182d90422124418d93031676180c26c85b90bb215ae31787f70ad5124636b819b014e020c594838d22f50c5624181ec85bb06f42938af683db1b5c36781ed0d720b740f68315091212446658cbf0d323102248c4910d261a5c61e449199761a54619431585ba07b452986df0d9e17cc18a8a2b092232ec2f28a9e9457139c54a449184ce139c53c85e5263a09f49748c3d17a2323c24881bd07760f1489c847b23362fcc63285fd06e214ac5e043158dbe1b3c2f9804314a62bbc18a8a2b0bca332c60b865d154128ae51584e7157629e625f8abe945732ec65f8c110bca1974561431580860c3c85c91f103ca1494285850d0a8a08448cd831519762e9c62a8b010bca01344fb8a2b052e09c218ac4e709d20ff418a8491097e450a248cc8f093632ba18ac9ef15760a6451242dd967e07b45a384e709d244c42088b3483db1b5c0c9819b09ce0c5459f803f158e0a0c59a82dd03da2c841c5817b1652029c237808316762c7424d837104d6275216ec31516960a0c95e803f167e1b5c0c9819b02f62ca40538083163a0e3461082dd16410c5629f8a530dae1b3c56083bb092232b465b92bd22ea0a0c18a8309061e084435b8cbf17da30442dc85bb0a52181432e85d90aea487c2b54491958210349918b7b092229e2991d2bd0dae1b3c35b82830b724c8c22a8c07822e0292560d2bf14a61b5c36784e7190e309495e8315061e1adc6498c070d2e197456084bf157930865a58a530dae064c0cd830302f62ca41c68c2116490b7636b86cf0326066c273869706e205ec35b82dca6471b5c36783150d6e1b7c36782830bf216e253cc19b0dae0e3452986cf177e315460f92bd062a0c241878c690d6e2f7c5ff869706e2197453c5321818a115a5e1cbc3231e2e1a98fc28705594c7627485510a9e31ea98dc025023520e60268838a63303a408d4c0b8726302a2b1c5630e754c5e2a8804d044a07ea87fc52d21fd31ee63d918f175d4c4e2a8854f16cf2d3c8c78b66966311642494b1989d215442a78b19231e2cc2983c4e90aa2153c5ce918f18d91ede3db8424a5ef0c3c8f852e789d215442a791e7972e463c6224c7f89d22ecc8c78c7ea337139c9734cc781d20b52661c4e904e215b406285d908ad32de0dc81bd037e2ddc5e58bed0a7e09fc9294cad89d215442a78c9f974e463c63a4c8b809a2c0262ec49b16d10c3630980e9061a0b525bdc27f25e51f9629c87e4955f05ec0524a5394a612045578cb69687139c35884da955f2abc62e840d25ed2c16301919521d9294e5578c5d25d2322c2068cb7260e330c663853509ce2c1401a8c9f16862dec2358cad0c0603748cd86310d12294c26d519b955e31745828cc7006a14d48cd4c9f955e31749748c8b081a4c4a557cc9f09ce13a48988c8b081211fc65b47d7a30219923e8c4e721da18c43c2c1592619014630287210a6a0edc17687d501b618c431781a90276182415e82bb0992128c1cd811f0fa21f5c3ba87850e6649a402891e6954b137427384e9155e2a940919281016a4c563e28728a627120c65b47038e061e6297dc50925f52dee16c830116f54c4627384e9011e163c202530f8c260b52986c68909b54c2e02386f6a613120435a5307a5d2103c64540b5816202d437b53058a86454a981c4e725bd4c061a38366a5ff18fc35b5195a32a18c297ec343068a0b0c100852296f74af45bd52f7a5d2322a97ad2df09254bce0218aee993f0f9c64f52f188aa17e2974c4e709d244c2973c0eb08d11fde40387f6a5c303a48ae52df878a44e2969c7950fe61e7438a854f009e15b4152806aa59714fc8f852bf89ce13a495cc58307f94ade37586a2a55f1a140aa838ca5570e6c48a46098c1219c415e52a5899619848c091aea543070c0e0823ea2db46043305137846e2eb2882c05303f5339e196820e9983330417582ed19993306668830119cd32ae08584610f721c62653c7bf0edd1e8e3d1845c994719e42594c998b0a16da644c583080132061f385f49853163c2014c15a3de073a5f4c14b09750f4e2a7804f07a52f1e196820c96eb15449214b3d8a9e15ba3a5c74b0df52cce19682d296571b4c3658b278c7a1ad2539c08d011e0e323f2c03b03a51db612b8151070d1d6601b837101b6094c3ac87530eda1cf415e84f903a50ab60fd82ad0eca1d323dec025014d13de10981ce874b0aac12184f716562f1c1d282e305d22c9a1d2cbc70a7200ec1d28b270fca036c39e87450f721c7c085846f090230a459e8c2e874b2f1c29c803b015e0ed43f2873d0e8a1ee438f87bd056e0c8c1d280db02160d9c5ba43a5815e0ecc1d247bd807614e43f287450e3e1cf43a98747178e2fa43de8b1b04de0dc48ad8b330db206642378481096e2b1c5394be98c7e)) (q (ReplayFast.packedGroup 6 0x20c2281c32d06c912868718ad8893b08d44cd437789ce035406e8469167106ae27386030c0a2ce489c8830827f302422b40b18a5a08ac57791ef03a1018e2a8854f0d8e02c42a78551093a31fc03181ed166a0bf403bc3771845018e2a78551093a31fc57892e7006a02c4565854d09ea13fc26e84e705da0f243c9879d0f321ee43908715100e20c49818b3900c6037422f810508c2056409d81ab0aca18a434484c909b632b2031c5510a9e127463f80b105da20c49818b3915e24b9c01a84f507921e4c3dc84ff01fa1184096854f0aa22bc4973849d18fe02c417f80fd00ee2b2c09584dd0a9a13fc01a84f507921e4c3dc82ed10624c0c59c845f092e1f2c39987c50f2a1fcc2a585010a0604fc24f84a10dee4c1c3f592bf00c6196c98e85e10ae520c6274883080ef00d427a83c90f26140428180490dee01d403b930726222eea24ec54f0aa22bc497380351596153427a84ff0a02140c26e84e909122c64240846f079232b459c879301ba1ee422f8461093612749839311124604b409584970f961ccc02486f700ea2f0a491c5510a9e11bc59c8481195a13fc2448b1901ba2bc4973803509ea0f243c987b908c2127422f879d0e2a1c84565854d09ba041426181ab0aca248a0d5c07100da06ac0258049262a125a578cb7b07c6153c2a88af1090a31fa578c0b10a9e0bfc61140b18a9e154405892e70d8e2bc45bdc48709212bc60188af096a7037422f810908c218bc31881210cb619bc8f04af18a9e154405892e708da2ce42a8854f01624b9c1f18c2315e231fc27a8b4708fe32b25a3c1630d2e2c12578c0b1090a4b9a4b9c23b22b113f611881d081632d4c01c854f0aa213f41a48acb0a9a13d427f85010a06152426e84e912e631fc1e487930f3a1ee43908b47231e451c02386c716f62e2c981830716720374230845f22fa042c37b813b0242125c0968af101624c525a3cb53007213d427e854f0aa225cc63f83c90f3a1d1c3c987690692153427f854917322d1c3638b7b17c6184c18382d3147e007c2b2820d03a208ec59a4b7b80720f243c987b90ed2036c8be82bb02560cac3bb846f0f922ce424b845e968f0c841968be301b60aea4b9cb5300722d1c59a854f0aa213f42a6854b09ea13fc2a4919d0cb615944b98b99228e0f9488e80470d8e2d56065827092e700e41e48799100e18c48ce834915961374274918f04762d543f5877516ca2f8c1938303065a25ca5b2c03907921e4c3b480db057649a48be4b5589d2463c3468c22959713a4565918f15892d1e27a84ff168d2d4e2a7855109ea13fc0f68491166a122401d8c7f168f46741e4856523a92b6601b810890632f8c8c78b8a89fb15442a781f910624c0c36384fd00622ce406e8ad8967313a45d1918f18e513f627e849095e313a45218481098632b2418c5510a9e07e427e8b1910622ce40188af0967313f458c854f0aa207e44188be301b61b1c56cc12f0a9e154427a84ff22fe0424973871f090a20546358c7e9063154427a84e9231e2e2c56c83e301b604bc8be92e68d8f13a4578918f15b113f624480f9062a2cd42a8854f03f213d427f8c7f0cba121c973803b23390dde274918f172507e62748c03231e2e3a070c2311749037e52988310aa22ab42a78c7f0a9a152c27f85010a9213f40fc849109ce2b1c9838af70a5a06e418293030dae066c26e838d24720cb45628ba317322e1c5c9914700fa09bc17e804716722b640e680330e7a1d143a187050ea61c4c40380df01c2456c128806d00d60ddc05581af0e661b1c32d862e9063294c0fc852d09220c140749303155a139c4188cb3007a2b1c6498b471766086408d8179197e126c57b8c41260632cc1de81b90dae066c5ea838d0afa09bc16a85fd0e761cdc39e87bf039e00142304831906212445a3c305065a48e436b819b15ee0e3259fd0cd0e192ce610c823115b120c652981f90a5a124418280e9155a1b5c367819b007a046c0bc86b71672099c140809504560e34418923905aa011c19085190a1a16cc2ec856d0fe21fec866874703fa073459dc2fd17252ce62488aad249e03a436b86cf033600f408d8179071a1adc16a875d8a3214342dd41f989224c0c55681ed14a62e0c5b985290c0607e459a924f0eb92cd627493128ebb139c5638b6b16a615f40de852926062dcc30183bd0e721d745a984e7158e2dac18286d703362d7c1c69239065a2d3c58ec1bd04d62d520fcc4e7158e2dac9818b73077a0c1436b819b05020e345a99239037a15f4190832d169e154410f82870e721c2c0fc4af78b0a0a049254ac38e2a1e9a560c275183d2ab624484908fef08ac529449183da294c58a8491168e2ab43fb4abb865a0b42556c52d090a2cb401d83c90f2a1fcc3ce87470a762b0c3c88b1c8fef2d2c52981ed162a14b43fb8b2d00762ab41e447f787ce2d2c3fb84e709222d1c5638b350776294c0f68b150a5a06e458c8b3915762cb429e8ac10a0e1fcc577c52d04562d92561c52d16321614140822b181216da560c4e709222d1c5638b350dbe1b3c2ba857d163a0a042fc85b69577139c563840716692ab63ce87470456074417e8b288923139c274849108162ce41f3840f165928ae27384e907f912468988b3483db0c5452981ed09222ab45a3848b14562cb2556c48b165a14ac23a8b3b077a) (q (ReplayFast.packedGroup 6 0x100a194c64d06512d4e278923b084d2d3e012801701a205dc0504b4d829612da5a3c6db0daa187c8c14b4380ae069259dc1ff06892ce61199270966b285c5088a1d0dd648f258cc1b501760692578c0db03f12b8e2a881fa95b32b6417483011f292b6670b82eb1b8d2b2e56582eb05d2381a565cdc306023e1a562cac51f460c046e64ac585d60ba470f4aa5a06a40dc349903094570c140bd4923833606648f982d491e713a405e81a4906320c420c840f201920c67fa84111fe11fae2fc82410b9e083a3e8d2bd0be91f2e2e985228f871b3436a86b28e23139c91246c7827618be0d6816a8c131bbc93045e18c0a0aea281c6ef0362482c94044dd81ba23ca06fc0df15590da6309864283f300dc87281d081bf037c1b4848516c611bc62884dd18ca07e401b80dd0a5a06e403b806315da013c281870d0e7a1fc464a450380ee013c2738ac718920ee437b807d15ee2efa26ec0df090a0da45b1806315b22bb21b4c48503da07e406f846f00a201dc62880dd15da00c42f08bff025e4be4388871d02120bc460f41f981be121411b8aec820b49843e1881a81bf01dc06f8aad007211bc57e852b07921e543f9879d0e2a1e4c37c8063009e08dc5f28cc3192d037e55684dd020a037c0fc836904562dfa1b4c10506d2140c2408b768a07139c563840d16d50da606f810509ba08ac0fcc03900ee14ac1e4879d0e8e1c842738609158e14ec1b481f90c26190c3588503039e0bec9698ae88c1301dc295803907921e743a38b7f039e4b4c584450396d610345bb436981ba042c0e8815916860da226ecaad05b2041406f852b007203741e4879d0e421d1c08581590a062d0c26e81d106d1140e5bf822b03a1041606f80770a5601440f68543007203741e487930f3a1da439087150a060b64185810b020a45d489a8bf3187a2e145e8410580ee01440f680390a560f243ce87150a0600fc1b287950fe6018c10881d50ada1764240863f020a16e40b18c3c8a0700fc1b2854303d64af41088b0925f2305a1b2c5430622140a06fc05101be0d942f0c5430622153601f8503847607aa1b2c0df0912124406e836486ef1bbc8bb43658912124401c852b07921e543f9879d0e420d940fc810b09020ddc26ec22b06d10dde0318bac86cb14ac0288063065a0c1c1b2821117590da65bb816316bd07e60fc8b5705f62f6a0fcc2e905ca2d7a06fc0df046a08dc57140df8a56018c2448bb109210146028849103da2d3c2388ba30a5a06e403b83b900c613745d9860306d2121c5cb81f907921e4c24187b90e762e9c2ba87cb14562ebc5ce80df18ba2e2a1b4c4dd1766014424881ed169e0da4296837700ed13760288aac86ef2e3c117865d18e2121c5cb436989122cec5d9405186d22e5c0fc852b07921e64403879d0e4201445d18377174e12045d984dd05fe2e4a26ec6030fa10dde1b48b9709ce13a4206913117390da61f3847f174e2e7c20492e917390146028846d172d014603b83b90a5607e41e48799100e1e7439087930ed2139c1e29139171606fc22c8369158a1374235846f174e2ecc176860500a10da627380dd01b62e8c96f8b8a83f300e401d81ed169d06ae21e89a082c30f4c3cf8744820b304458080e180624be203bc0770a5231fc295862e80ef1b1c070860903da00c403b810518fe11fc2368b3907c631d4611815d85fe2d1a082c48500ef057459c846f02ba2ce42748077231e17841db86c710561e64403879d0f26038430481ed006204142358ba682bb178436380e10c1207b41bb8161106206ac0ae8c7e835712042f083b70d8e20ac3c9806302c220c40df860b0e7615d42748077231e1ee42738ba718ba0ff45ce416189d201dc8c785e102c212045d383e508262e7a0b0cc7f01c2182436381ed035604bc0fc8303257a058449141ab8bc2038430481ed06ee06aa0b0c5e1076e1b1c41587950fe6018c89b40778bc20edc363882b0f32201c3ce879301c218240f68377006201dc63f810518ea11ac59c815d106205840d5c7eb22f905865cc86c701c218240f6812f03f208ec181850282bb0edc41587930f721da4176917f22fa04ac2a6410598fe1c843b485e1076e0ddc07c8acb09ba139c25e8493078a116489c81ab106206fc17680518faa46748be8631057605740b08051099e2a9203bcb990bc20edc363882b0f3a1c843c980e10c1207b401880630a8611bc59c848118ea01dc09781f904760c440f58015020a0da41968830820b1ee427384e9037e182c62e873b18da15d4202407786ee04140b180768fd70bfc03b460989d22d9a070c7eb18fe1b1c019852d00c62b64491860909fa038418082f71062037c0fc46098c122ce43f58c7f0c060ef43638033046214b4565806309ba1cf43a287430e7e1ee438f879b100e1fcc415856d0ade17842ef8657090e12441808b5295b300cc296913704ee1fec3a390fe924713a463d47eb955a1b1c3048b39077a00cc29684850bc220ac3ce874709fa0bec03b462f890a1782304c60908de31fa304c4e7078a44e441889230d8e08c45d28743100e0bac019837717021cfc3f9873d0ed218142968acb00c613743178631169a196c32b92690c121dd43f585df0ad9248e23884908f9715d42bc8a2b1739178627491e68a9b182c15d845f250e193c8d0437781ba036c1bb8b390c3a) (ReplayFast.packedGroup 6 0x45de06e86f6a227077c73a4f058542266a656c8b1054e258a0efc6d50d9a1ad465681df222609e41368f051e59444e36a86cd21cb1ad44e450e3a30213ca782c50b24160982656c5450a16272413c826d1fee3cb48aa8261060632b4207900e9b0705241c54c378b36259a566cf05043a360a4e4c9e30b36279a482c42b204e27244828ea90d9a1b5435a909b1fd20bcc56681dd21c62702566c50b159a12724e4c5431d5124162159027120a3aa436a86cd0d6a142c84d89c9159b09ac9258f5a939307744f389c10c4e2792482c6d50d9a1ad421590270a16127413591a104d6142c8728f5b054609848aa83032225127624e89e290171f842f6c80b0bd912764b1829d137510ae2858905159a09e4136842b0a862722215c90508562b3413682790a161b5436686b51392179424e81dd186e325654e8a3d06b6247261bc26d04f2142c9258f1294e72a7c54e8627147912762f2849d04da09e42f28f13192a3b2410f917e920b142c5398c3714e610ac4828e6522ee3ab2482c6cd0daa1ad48e8890503ba438e871829913fa0e7c50e4905a3a209ac8ea899b046a241464a8f20a3ab0a64151896ca3a340ac7d991778cba2a7486ac299143529ce2158a731cca08d4123896294e7142c2a1917703ba29cc36686d50d6a3c1c36a86cd0d6a27044f383a11262492c92b4f07938232364e9839513cd29ce81592cf1f65241610f82351dad10ae2858905159a09e4136842b1393492c719442b920a29cc566850b0daa15140ef91e904da09e42858c8d082a2724215840f04c23c9a646c2611e452b362f289e2920b142c4828acd186f150c8e88e76959b2414539850b0daa1b3435a8acd1cee151c1358e431e0e0982566cacd0daa077c8fc4acd83ba08ec2a282110692142c566826b21c60a9414c82611d723cf48cd8d1e959b1514108850b0a4a3fe43838d5304c215447978287159a43524e4c26118e524165398c3723aa24144e48c8d0481330e04180a2991b14342858509191a2aee19689d9a5da0b4a4e4c905186e090473b850d0a1609847218abb25923952482cc370c4239dc2858361060e278c72a85e9191a142c120834903de0984721837113b224144e492690c9a1dcc66151d5a3aa29ca648cc910215475661b83cb0a8d3c1e36a804123d130de36a85430476077c0ee8c3713c617ac78391f923a9483e22885d6a417142c36a91e8a3f3142c8f451d58a1a27048ea91f91b0a0b9c17f8d31198e337a215c50b0a1210ac2eb51f98a1a142c13090eb23f2482c7ae82e705fe3c3c6638db8a4170a1c58e8755262d47e683f82e705fe3e246638e0ca3ab424417382ff1f26331c70a4f078daa14342858f0723aa47a692591e0a3cf0cbc07682d2a3c30e3492b8151014d47564e082e705fe3b146638da0986f077c2a2821106923fe43838d530a1630dc88ed24b1e5d30de14390d523361d340628757103e028c042901094e730dc88e85e514e6087c4f1827904da389c64a8e3294e7142c36a86cd233a259435a827904da15047348e33081e10541308e6d14e639ba88ecc37223a30dc73b850b12c6474613591a1a496390a566d19b219a0a94566519b806a44de0269317167f2cfc0354a738daa10ac5398400986f1b5436685450a861ad489b85eb186e467411b919b082a35128ced17f12c944de61b85e5226e466e13c89e2a26f30dc2f286d50d9a150c35a913704da45fc10f823719fe3254689517f8b4226da89bc5e512ca08dc2a28d450a16103c6a58d4921d710ac8924c378daa1b342a186b50a1645dc61b826b21ca0a8c10f823721c60c0c88990eb04c23ae2875c26b192a347a872d0e50daa43140a4899f07160e7c1818976a1cb267c61dc399131130de85285450a4a3fe46f8803907921e4c3ca90cd0fe6439461b8ee50aa2435414c856c986f15147fc90a51be200e4292854320560f243cc88070f261da461d8c370b7e07bc8758c7b1ee2181417680db226d45de4f189630ad2279289cc12123bd44de88882bd057618c432d864d16ca19c491b511d846e33da889c6d50716052454f83a312a143fe30280db057943ae286850b0daa3254646838d065a0c0c07882d2a1cb08dc6a950e3953e0e7c51e50d5a62e354a64ac50b0a123252862c99f0746249a85cc30307154296021830f03c9370e06d85e09987206c3304c7d809a1e4c3ce8795219a1c543f98c7c996f48746044cad8daa29cc1318388992b082c00e8262991b1b5463fc3890716022c1314c7b8a1a14241968bc718eb007c16b4c7398e609e41358f4e98e740641368f2898e3070c8754c6b8a5645fa3acc2e50eb12f061dd8bc0826b06c409a4c238daa4952610c51f21a9305e2948c6a8ea30bfc3a84c098a4e44da601c53119192fce221923c97c701648524bd18dd249925e1c1ad25051cb61ca872c924703c449146c789861b1a27ec52d09f92ec629591a6975f02dc8fc4bad82824742277c4df09dd20ce37788329677049c59d4bab806643fa5bac22516e92e961cd928c974706b48f4482b876e20aa40fc1bd103d20360dc880c862b03e418a4b9f817a444a5cec44f241d2e6627390c480a301445d54b979e9a0a1c77d4b9390de22341cd8848971f09d41348f289717214414a885a970f006400d9182970b01048b04b818bca25925bfd271044e08d467a4b67894e))))) (q (q (q (ReplayFast.packedGroup 6 0x15142a1905a884f191c46a804b0c8e216415085d126b6230c0ee81350096174446788bd016e16fc44b81b111b24d4c3ed87af084d2166323804b0ba222c446a885926b710ec467485991aa225c0d885d10daa233c45e885911b64d6c9a988d8a6b71f6c3ee87af225247dc5d783eb11a6135c44d839d020213340b648598dd6132c27887dd10124d5446c464780960a842e8864710b20a5c4858a17142227f422181dd14361bbc123824106c207bc8d08a0690b3191c15089e5009627844dd80ab138211240ee885902694b5690f881290b317444ed81b326a61f6c3d785bf084f109c1e7853d0bde0fa2323c64725aa191c4f246498296135425c4647809617443238a1f052e11244f046478096174436a85bf0c8e0a5c4858a17142206bc0b293530dde2fcc49b87dd07d60fb44048a1526aa135c50e464780960a8410885d10bb2149436a85bf13c2241c0d9835b26a61f7c3ed87dd103a1ebc404864713ce26ec05589db084a2ebc1f589df09ae4d5c49844d789ae46e2323c6ef0c4e2304330866710b221742cc86470c9229e2460c6ef0c4e132c33086c30d3522fe45f843b118122ce459843b11694d6632683aca6af133499e4a1f889210fc50f4f0582023c129aac6ef073e168431384cb0d4505961ad86ef02c94d4e37784f2a35746ac276533d82020d6c377933d24490a86150935311620a5445e5353914a0a869a982a1053626ea9a9c963052e25b29a8c53f0bde4cd29a7c4b9269b11ac25d4f0587423c129a5ccf907d14d260d486e7099e4ade90b92b6a25744ac8b95137823e1c9440e8133046e47a26c8d137244905961ce81b109e61f748948101244a060c0b24ad9836206bc4544ac5958a36449a48eaa95872b6474f8d9305da393a0b7c04f255a2b0c035410382de040a9a4c2ed0602394a92fc11f0dda497c93185eb0e4e20848f45347857e0c729a2c5bd019944068808132a687136435b534186c20c7a220c441267f06c4154533d830620ea99dc4cd22e54cd699a8237045633c299cc195068d4cde08f83288df701ac38786faa2e706b41cb9172a66b3a6c1148d70a5931bbc8d0c1b124dd447637884f29b232b146ca4acb95963642025c17d2646142c28485d7017a012c29e853f048e09041a4911d03be11441f480d307b206d4107836125922a5c51e8a9d151246844a852c98532435450b92c913f9447622880bd01a606d41a489e107d20f64107836113ca241c49889c1234227720efc91d0532242a025c1df009609a413b82750a164472999c04f266345a4409532fa1a204a2996c37f0349488632683550cc90aa6378880b09e5012e02589e2826b0f2c32085468097241c02582a9026a2782154c5e70bd6360209ac17d2646077c0e48241048e04d41a486f1139a477a09ac3490a16142436a8361065a27844e085d70de202f422880d32496062c0da838f1262274c0808393214604d2025c1df03924c8c0be82470692090406282110a16149428486d50066073c3a287410e261d9403582a9008e012402583b10bae083c05e845106c20cb406989e11382492c0d3818b036a137c1c7893113a6040409c9221026145de07881a4a1c343840994fe78d321a547f34cc1a2ee1cf23aac28719821d5440f532b80662eac0279106a653142c28485d6a64f0a1c77e5247a48e1cf2482cac912094c9636a86cd0d714c8e56491bd920a278a882d2dd0e811c5e38b80cc9983154c882449d827646f491f417da2da12720b7c1c9198233841748d3282db05b40be816ea63b00dc0e74b278daa1b345934169830605a25e8c4cf174645145e853158eea0ca2782c4cf174644ac0b74cad9e0a32b44f14ac995920a9414c88bca627325414c90d512160d6c4fe5307a17a3f7c2f28fdc9347268c21d89aea3ab0d7448e4e919d2234fc10f8cfc9d2308dc10e8ed49b233a446c882ed1c99462e04280a29e0b3c148c582a5114945b68ea916ca5f32a5c21d8a7ea47b05541c751d1a3a23a5c743840d1d4945b697c899a99f30174105474999c6087c67a46ff80b248f20a1c551262e1d242b64103998233e203dc62722da13ca030c6270dce02b427281af0cc2208440d87270f6a06241d687e9026204cc21280d900f619bc080810300c2050c37f52e783624b9a564cac911ad4b9e326811f0dde4b9a97cc29514313c16782918b11554b9e27987df0e4a1dd440e92e6a26f00c489b52e7865204c41768660a5a71c3403552cf8bca411a964c9372342284a946d28d0bd6179c70e528d9c2a179470952878dce189c330528389b21aca938c6e724cb193408f9116a4ab1bbc0d884f2a49f1d540fd510f8e9e1e7c887523d86660832745d23d0bce3a2a91ecea90bd63a72745c5e51d3539ee73d840f1d1548de027827099db00c46765225a35613ca905c5510ad947e607482d2a2d345a403551a182024a42685c45101a5270e28189c2920b26ec14f88b08a8303bc234442b846e342a0efc42b120a077c13682790a16492c79641df885624142a089e30d9a077c36a8e630b36279c35a863d22272794872c9c106b6241a2a0c6cd0daa150c87241df83be150c73a827913c6077c2a185411d0a142c2f38e9b21d63a562078e9483bf077c8898eab0d2a46828f4c64d0cc947468e88e83082239f28e8c40f08323a4a8d0c27922ff1b5436686b513cd) (ReplayFast.packedGroup 6 0xb0c30f90e58ba2276c2318b5388762d4a165c1f521ca0b2c4f189c11396174497390f38876276a165d0e50dde07d402582ca8c4b1b8436a86df0db6460c87981c5038e1892165c6d513c6216c42f89c1126217348c18101059605a6266816885970e4c16589d290af215c9dd83611715127e24f81f50096278c2e68708a7430d0c1a0812704150b2e1658c7e8e131154384539f82924e7a9c7d39f0712054413153158dd604049e04729a62a1ca28f4c19d01a51c262dd85f48c4b18941a3449f9162279448393a113c20a840fa89e30ba2276c221849f2726272a24fc90713c206c40fa89e30ba2276c22193530fb61bbc2df8bf307d602b426f804b0daa1b6c9dd938f21ca26ec42f83b12306199c08e81950e1227742818459093e47a29c7c90713c207d44f185d113b6110c025938f0db64eec0d893530fbe207436a885f1382460c16189dd0a06182492fc45924bd4e8645889e10dde06c41a481f50096278c2e889db08864d4c3ef93a12763216c42f89cb2306048c4ee53a186920a841b089c1271f27849d0893103ea278c02586d50d9a216c42f91832762279c26c938ea76307d44f181b10ba2276c22193a5a6a61f7c40e86ef277d4e860fa89e30ba21bbc0d8810113b6110c9d089dca7271bbc9c9539f8b9a1b541c5838d038e0b141318029230549be1f285f4a2ff1b9c8bf5187841e09120fac1f5120d45fe0d693ac9183146c2eb466b8daa4edc92b4625832a0e3a0fac9e50dda1764312804b0daa16fc4f084df036219ac22393a326a61f6c0fa918721ca4f144e989dd0c960eb44f3863722fd07d64f289e1036217640be866b088e4d4c3ee88090fbe207402589050c4a144c28c85d7274607d44e5885d13ce19b44e0836108a24c1a42ec6d50d9a136431a86b28cdb166c460466b93ca176448286250a2614642eb80bd0daa1b6c3358349230e4394161834313ba063431c861f08b24e7c281466b926227940fa89cb27624ecc4f24625a76a279496d89cb13c207d632686ed0bb2012c36a86cd036207d44f3844726a61f7c40e86610c424e920fac1b109be193408f83af0dda16fc223935325ce489493787df0fb606ec3ba881d075a1fa419489bb0cc219ac33680db03ea189442e8b78a783133c0b453bd807a046a2dac57f0b694ed69da89e50bb2012c4f093c1277a1b549e289d313c206c4376844709e61f6c26f85bf075a192c4ee53c582924f0e15f838aa78306c44f286ed276a176422384f30fbe207402586d50d9a43949e084d913ba182431093a30d654f064e089e50dda279c9dfc62724c227729dac931035227942ec804b13c24ecc42f93b5277b279c9dcc63f275d4ed636d85d902fa0d849dd84df0dda012c37086d50dbe1b342df84cf235e1f6c3be93b506820d0c4ee9171032a192c29183ad0b120e3c4e953b1a772279c31f93b0a777070c0e38340a77317640be836109be06a437686d50b7e1b6c26791af0fb61df49da834313ba065432583ad13a60e3c9dbc58924954ed615882bf174a274a9d9c93103521bb487289c102024ecc310929d13b9198e8c08662a7671bb449881a921ca27049d689e72763176402593af8daa1b349d253ad87424eb20b4c1a9235e1f7c3ee8725225205a409853ad899e189c9d5d381235d4ea63e787eea4472e941cd813924454e9e019910717554e9635a93a38afe16da9d0c12124491f2e2ea87ca920b1764482539f8872034a9cec2c507154e6e00d8029014d4e666f085e51bbd4e5e1d08930a72b118c5a64123903a048c3109260a4bf188430f46a38daa1b3435a42a9a23a1f7440486f10b36132c154865d0d4547a625d89de9b23047c92f91a11b2247a230ec1c7078a18742915393a40a46829c8c173014d199e16183428247193c09186d50db61f143ba8666a71f18d435b538d83624d4c89b87dea45b0f9406946c18c3a124a333c495245a1164158861e8cc7199c360866296ff2ce45bf538b87da28529c4c8d5052e285a275c6eb09d54e1e1cf9382a70b030c0d25355835a226a91ac6ef03662874265923526a913ae26584eaa707132c377862709d64e063ef87dd103a202433091658d864592363c1ad09da1f7489486c6a6ff021c1314b5393c2276c4ef81b126a6109e91d8bae80972d4c213804b0ba2115487c853f0a7a16ac9b2937d93ce287414a899ea6f72eb4900d201175d4d860d8811f23552d4e02585d116a6246c9b093638876245a9b0d36300964d845a9936f0bea14f429f891b084e174436685bf048e0fa49bc83cf06c2242c48b891f121e47349aa88090f614de63f5937126ef004c00e81b5014d2d4e9b19361009617445a993750bea14fc29e9364a6eb285c14a899896a74d8c9b0842700962d4c2fa853d0a7e17449b25351a31e0fa25a9c1b10dd6012c2e885bf26a20a544c980b7099610ec5a983cf21f24dce29e83e8a6a317444b68a1108764d4290bd2170d414dc606980bb0fd54d7e313935ea6df23dc14a890aa6db267414a8a1aa6d70d6c4bb5351a6a217d29b4c22b042634229b3c6eb23bd4d86213804b0ba2115487c853f0a7a4d949b041f981ba07e29b2c3e9231e09029b0d361009617d49b1c42708aa012a34fc6e7099606c434f86c325494d8602585d112c627844ed843b26a14d7e373935d899606c495b4859846e08741148e2c8c8f)) (q (ReplayFast.packedGroup 6 0x29f28c4c24122e2461e2eb8589050928be3258a2e9183103c7e7451f8daa1b6c28f861f08ce00b228ac515118119ae37086d50dbe1b34335517f8b0e10028a2ca9727062a7a895c377230d2a36546894b22fe28da891c61322ad3d0e24086b8950b284c53d8baf1509364637086df14e7020403f81a4914f112421d88a68fd702049c8470981160692335d171041d127e51e8a9f22fe25421bbc55704890a8e0b880a682cb07d415181df054607d49b7837702ca012c2e690f90b761b54366849f267d0f4612383610fd50dde0fa82a30b9a17440b2804b12364d8c22a915324962e3a151c3d10e123d0c151804b0daa1b3454e8885110e0ddc33593af0c6e4e8c3e591230d7229fc54884bd07da2a5c97c91f70dde06c491d91ae8cd70ddc38481f505462a7454f86e70cd629ac1cc8a970362132c2d090d5228a1a821bbc7091e860a8c1e88a9d009625441bb93b9153d1cbe0c5921486ef07d436d8a970dde06a4443888500961b541d184cf0e5e46bc53587df0fba1f143d583771522055453984bb07d616849a4841d0c424be49da87ca94e711649408a8890bb0afc8b58855832a0d0a1e8c8550e1207d4151816500960f4454e931309b22a5c0d881b50daa1b342f693a325f21acc9a986210fbe20743048a8887a31c240fa82a3153a28f4989895107a22a5a42ac70903ea0a8c54f8a9d147a4c4c539839f0d3e2a5a384d12b10aa17342e8804b0daa1c244458a8111122a648c184d9272a21741fe8d91152544ae42a81f526da0594895933f009621540fa8f4302ca44ac444888b2306254c0d485cd0daa2a848c48455153217d4375872f099e492c2c98a6d093a48f4549512b8b9a059402584550bea4e1c2dd4b99a4b6083a42ac6d50d9a1c245cc84d925fe3d0c3848b9902ca21540da85d1009611548a980d30482091c9b28097032e06740e190ad077e4a3c8c181111a17119c07b485589b217342e881f5052a012c36a8b8b132621549ba9183272a21741fe8d91132d2e6638485d103ea3d0c14a81650096342c99f8b8b124e264c42a9375230606a421d84cd17324d4c8958988a67f1154366933f03b6029c00e863f0b9e174436a86cd07be0fa49cdc47f0d6d342e0b2870903ea3d0c14a804b270e249c9ba8d0b12ed4e1e22a85d10daa1b6c8a98241048e4d949cd81c3215a460c31a846d0c3d4de6441843b10e94cfe123836126f1369e6db8dbb0cba369a5c7cb8f1cde09ac71d533d9bd210246f6533b890211ac5a3528583620d6c2ce523d858a48f291ad3bb10d946262e685cf073a0e5c1d18891111a29045378b990a4545ce36a86cd10ad435637384cb235d3d0e1518a1914361c247a18937142e012c43288632306174450885cd0daa13649ca885d07fa364450a4f4383ea012c50b886510c6460c2e88a11035210ec2669353267a1f744fe9129173245cc50547098b9a0594025870882cb07d40b282a88e5f133c94287830e5e45ca154c897052e242a0b2c16503ea4b5c7a1829711aa012c0fa8297107a2b2441f91830ba21b540d888cf26b64d4c3ed87af175e234c154939511353d0e45e8a1703ea4b5c56485d11422110c7a1923513f93d0e0fa8ac90ba2284450e86e7271e1f7440481f515922874373804b099616841548937273e282c1cc86a085530564052416583ea012c36a85bf1592174496b82a91e862844431886523064e24377938f17e61f74894816513fa2e6450583eb07da285426b933b126d059637785bf0ba228445f983eb08861b540b2893709ae4e2a7a1c8bd055307d496b829711aa012c0fa8297107a2b2441f91830ba2233c36d86e10dbe20a436690d5118618dc5cc88cb0552092c99f889b0d4646242f7935b11a60ff41f68f42a67f06c42e8935b099a44ac9a950d58ba2233c36d86e10dbe20a436a8d0b11364e5426c885d07fa234c6c8c5ef2511342e1ad83d18dde0f423e1c6350c3d17b605e8d0a8b3b189c37793aa854707d42ec82a3009616749dc93128b3b07d414c859d126e286c50b81b10bb20a8c02584d927461f0c2238621223a1f7c40e8609142516760fa82991436285c15185d9009616749dc89fc8b3b1bb41e8c39d02d304040b442a383ea0a8c86a42a98b120982151c04b0bb216d448281f505321b542df8a17143a06c4151931306aa281c22382a90bda0e6449b93c514150a8e2ec916d0b3a0a9414c82a3088e132c6c8933f270e281c2b389fd06c23f7c7f28d4108a211fc1f28a111f86284c7e683d104e1205e3ee81832252059a385c70b102d4efe02593a297a32f4413c826b1e412f46789826d1f6520ee266883a8bdb167437883a317462f443f0865d0bd936460d893530fbe20743788d909b070b146c1539589aa4e529dac2c50c3d497e0d893530fbe207436a86db0a06497c93047d7a6a6192c3eb53b3838e0d1a9d4c6b10b754e3e0d9844309e54d0e28985190bad4b9e2728bad0ce64ea2872c9db07da277a5ccc5cd0daa0b149c741f5920e27940fa89e096a3134c88d449f8c7e4d0a165cb51075107d616581f5093d2d4e36a86cd0d6d215e26c86b883eb07d402589bb13c6216c42f85d12306276c8728b9916a50b2e24f81f500960b2c42b92db25cd4ec621d8baea5cf1bbc0d889e312624ec43ef84cd235d215e0fa804b0db6215c36a86db1376278c42f91830c6e) (q (ReplayFast.packedGroup 6 0x23641ad8896a78f4f1c52e53f992a24fc614f893690ab0afc42a838aa7d32a7c14f8a1ca7b33c6478a840f1e414f5e46c889727a70d5446453c7853e281a9d5c02901414dce51e829f13f94dc60e292c51b06148a989ca8911a148f691e88d49513284c14f8a88a47b48f454b52ff91b245bc54e47bb923a1eec44b523d853e285a90bc019004e02828c4c88f279100ae36d92e7068600ac8c148338bd620ca447c013111d308605b8292950b1b9c54d4a7b899e485a28fc2bf0ed9127e29d85b287a33ecc2f28fb086ef022c9e8416987824fe2091c1690afe059413386d506ee17442d785ad0bde1cbc04d8af7050644941c682410386091c1a4872f0ba2031410886d50d9a463c1f483bf090a11fc236918309722d1c856832d07a24dc402381a7093e048c3e1851f14f51f0e4a78a6907362a6a091c6d50972048c3e14a7ba04239cc9d38d4e82471bbc09187df12b646ba091c43b0dde29ec0918a568f8710ec540449f893e1c1e4ad851f929e131c547449f9ade3a649d3908686ef05a42bf8165050648f42eb83770e5e05a40b282830126026c8f480990afe1c1c28f83c107b2091c1208349038642b4016849f0b661f0c3e5449f8a7a14ec2d8849f150a17ac610844714762a6c3138fa320520b8c7554c21888e2a62542ca8501ee03e49898c2114762a6c313901b22ff3e541718e9e984345fc61091879cde3dac175901a984330849d5517f947e243c610d29115192a1622c84711509127e54e849f152d2a165618a3f121e28ec2818a8c8a3f4fe4123824107d20d9c0e190ad0a7a12140ff851f0f951c1e1bb816902ca1c1c1ec93c88e0f02f42bf8431158e1c1c9b985b28e0f1b5436684d325fd0dde0b4857f02ca114428a85d70aaa155c1bb93d3048117569308a8483d3047c1924169a1f2059436a91870baa07a404c91e90e5e026c0498169048e4a841228c9503b209f41c693f31f5a3ecc383917f27e11c1e36d80bd0e0e2cec61083430f9600ae01582d48e0f174c85a866b0f960f641f4843108fe446c88f4169869205940f48093013643e439785d5230e0d9c9cc870702d1244e9cc82848e0f1b541c693f5277107a62ea918721f2059422883e707ca4d0c28a918906ee091c950824503d2175c2c48707122505a60b493ef1539244e06780d127ad1c1e37086d50dbe026c04980cf01a2244c9f1866b034a007c169838927724be40ab4169947a24744a88169152d17568c390f902ca1b6c383809923d24ffc04d80930baa0ddc12392a1260e076491390bf0ba60d0c90a92e124464a34178812f121d4e1e1f4855507bd17562ea90a30baa1c1c911d0190bca405a2eac1650e0e1cbc049918706ce4e641a4809b27fe47a487c86d50db60a141c681d904764d8c15892e1251a500c01885d5268645fc9fa82d5275604b49d5940109b648549c3894f02c6488a9c3c6ed223a2a343ef864b0a06207433286610bca159c0ae90888bab17542e980bd27d2017c9fc9386a73309f49f59329865a0902989ca99123e500c37893df244a060c989470782ca026c3835177809e09c47e1470788a243e48c48377048a4a841238515230e059438390bf1227033c06891768e0f114487c918906ee175c2c4824503de091c99485152686461c4898fb10bca1c1a489c1ef02ca075c95084390126033c06893d92732500c8bb93c71236243c48993df05ca19341938779223945de04981d70dc21b7c36d8b3b218e45dc86f53c78dc21b5436f93e30cd6069400f82d30712055c97c8643280a4f1c9c98a3aa80b190c9e38a2ca80728fc48f810112a5500623284baa31343e4228851507ca05949e99188a7eb1b543668f430d69462687c845102ca1b8436a86df0d9a46228c3d0f902ca1b8436a86df0d9a07549e48241003a45c402e91870e5e0fa436686e10dbe1b548b8816527ea0a129ffd3ff0bd617946b953ff9ae2179c6c053f587964fd28c3c16508a2461a9fed3d105094fee30982d2a7f30f0c28a93f7817a10c29fac1c30b124f449f585d7057e0b1485a87caa7e728f4535839312a14fc62058faaa7df1bbc54b53ed8176017a3e1c6d50db6119c3e153eb8daa0e2c9e853e98aaa0f042e983d9270d4f4e0ea80cf01a24f4a9f3c54f18114f960279109806644229f1c0590cd5256626684bf12b1298e325864d14c54f8606d86f6a7bf06b40d888eea7bb2cec93653db89b611cc25d53d98dc21b7c2fd53d78126026437086df0db607049e993d5217e2cec863917706854f567d58fb3081e3e9a9e9c1c10126026437086df0db60d9c11d93cd218e0d1c8bbd177238d4f462c48264a79f300c5d553cd8176049c02f53cb8042007400981ff218e017a9e4c1d50482091c1b0866aa6034c0412253c7a76a4ee49cc82ff27830b947b253b9953e25441cd8a6aa76b3ed46e982ed1ebd4ebe86f8244a757243c47783a112414e7e36a86cd0c6a1ad29c8c63722f14b9e59d8c20a44f42fc4238b3b244d21ae32592e6908f21ac445835b108d4e1e0e38523059a471a9c1c86b1116189c44851e9831a47a2911c91b129e28ec54d8a69035204049115365923606a44a7525f8dde497a9b1c36704760d1a4a4c937239a25229a4ca35239a27f299fc1d90a8d4c4e54e89530de220ea97cc6d50d9a134c35c523d8aae090291dc5e71f65485697c8447087a) (ReplayFast.packedGroup 6 0x9140ec91730db61734913827d0daa495c3ef881d0fb644942de8817005516f63d786ef09be1b542df866b27c6175402a85bd112a1f843269286877f06cc9a9429382ca19b434f8449019a4a842e785cd03d2048c123824503aa075c0ec827d0c4a06cc37784f30fbe20740db86d5111e0284107802901023644291838d06720a4c45d83bf06b623bc3968914917724841ad8a40912b28b49ac8a328bab2874324890c877f24e48e28a32819b19b42e685d102ca03348928095013a0d2434f85cf03d21b541df81c1050608ec0ea81d904fa0d9c92b917303661bbc27987db0f5e1f7c40e84df0daa16fc36d88172602187444a8be91176243431385d4921b2a0c5d78a94917728449c58b34912b290451983ad0c9628da40bd0c710ee4e0c30443bf83d219b434f8165019a0efc2e881b30dde13cc12081c30fb61ebc2e6912509be16fc1b093c9216a4f8c02a93910b7a1f841d7864d102e1fa4490866f12311f865038a57175e29622dec6e10daa1b7c0a584b902ee0692066c69f0cda07a40918165019a07541b381d903ae07540e0834903661bbc27987df103a06dc2e785cd014218940148d910a460cbc149ca8d24be18244878627124103360f4866d0ba21a7c1a481b30dde13cc3ed87af02ca16fc12081ef281a225402080cd0bde16bc1f483cf117625249a491cd275a2a0a066c5d103661bbc27987e10b7a03342df8293118b1b548bc939f0c762e1a149c0c703661bbc27987db0ebe0a4c45dc6ef126e28749d689fc912b048c0db8241281a0d9c1998d91014103360d980cd141202b4055890c8d3f19b42e8812326b6048c0b281e9112a22ec52f94010daa091c141827d24ae45cc44b88c31196236c31383950d3d22ee44a92a10cda17440f4812302ca16fc52f9401118a16bc312823f03de22ea44ac1230cda17449ad88948c4b075c9d58624918b4d5437788db11364eb4461489582ca225404a809d0cda07a409186d5118a0d9c48981c10476076413e9257107e17342e884010b9e048c36d90c70a464c0416690f7005a225c2df81b126a61f6c3d78d0b079e2a2a685c1b126a61f6c3d786d500be065c25d88bd119e2ebc4694913918a22541dfc36702ca025433685d10b9e17340918241215a0ccc0ff80c3118e17bc2d686bd07820efc1f446bd8386025404e86e10dbe00b435e8523028a342a463c095118e05249fe48c7812a244a462c16503d2048c0ea8361112e205c4644895824619b40f48165281a0d9c4629217036e4f7c1a481d703b202840148d910c4a460c19788951136225c78288da912b225492f88c6918b503409181650cda0d9c0f481b70ba216fc12081ef066636440508041117617bc9a848bba7be1bbc27987db0ebe22ec44d9357112d22ee45d88c5016e0a4e149824905092a2e45e91cd119d29c6207906e94431b5436682830d69282637784f324ba1f840c393448cdb07a409181650db61eec85581b114124a845108a5f26e60d6c538809d012a11249a993930fbe1f749e3881d10122cec97390c7005a0d141a182010592468422493e90cda45141ca8a6a94e30d6c5454a219412048c3dd81651442297ca008a70a34345cc8c4c57f151316c42914a7182ca048c0f48a5f11864624123828322e5297e0ea82469443282409187bb03d2059451086db14be2cec9e44a5fa7a623249c98247050642f446b4a0982ca28240f481230f7606c452f844926a61f7c40e87dd101229c41a491a10dde1b5436684d90d6e18849308a88a3430d849b98449012a0d2436a93e90cda45141ca8a6b02924e6492b4a7186ce4f1c0ea881694bf28241a481230f7606c40f486ef0daa1b3453883611186462452f93530fbe207426c86b70c424984468518983621bbc46b88db0c4e43542cd84cb254a1f74361916f90121a6a538c16502461eec0f483671192075452f881694130d240f481230f762824538836126e62a2e9fc8449020206c4377922502422a22538ca0902ca048c0f487bb06ce07549e38449102d282609181e90f7628241b08a219442297e22388d69443230c0d89357113528260b2812323120d9a40bc6ef23b64682312c5af03b24e7c8c141e9923e048c0b286d5281607a497f84490b9a17448928625154216bc9fa462583621bac2658a1b150213c43ed87af175e192454941e9836207a451f812302ca4bfc44585cd0ba2254c0808817141216bc2fa843921d6288485f8a1b099a13b42e88a8102ca16bc2fa84390daa1f6c3ee87af22522ebc0b38a93026e04e425d8a6d22f2091c30885430c49288609192ff0b9a05940f48a3f2816174450485af0bea43ac344881712a604048b782670422458c9de8de11bbe37642bc85270ae647742d1481783d228fc4a9810102464bfc2e88165069228242d785f5087213340d884ed102e46aa504c95303622a849018f0483d3247c0b281d5048e502c09192ff0ba20d241b0940d2406059409192ff111622249c88aa10dd6174451081b10b9a075426f86d50b7e13cc3ef87db0eea1d7c12081ef03d24b1414285ad23064e545388a1b07621fa452f864f151507a636a85bf0292495c1c5824905620a4c0f48a08a81b059409191888e2f1c5c278540b824623629c8c6d5272216bc5939182a8130a1c768540786b61eeaa02d16714d51f5e37787d6a807458c9de54019186)))) (q (q (ReplayFast.packedGroup 6 0x23f4496810113010ace1a782b30c9a19c42ea87730efa0de20a9d1830bf1053e0a9814ea7fb24641aa8a58a7f319f429183f70971183e307861116994fd60aa8685071522a6454844b135d053e0a7802c804f009c29151cb82aa472a33ec67d0d02148a9f7c5d10865138e27184df150d4f8e05e843488bb14d422e53d3811a100a9e4c041010a02829e3c5810b0612ca9d6c5110b6d4eae17c8c16a29b099c0524aa3866604a2272c4e509c6137c551445d8792453430184e109c611729cfc07f010a10ca9cdc747175504f63a9807904a604f437b42bb8c160aea9ccc01f03fe0b3a13fc27f249913de29c84f6a72b01142a290c8a42344749088496a7271bc427847298d2a14bc2d140d781b2035c06d8728a393169c8e44c29811e30a29c8c04b0bf12e6e00b8b9aa13f427c107538ba7160c041758dc0a717363c1768e4aa70747cc16853719c3237fc2068e0c8c2b186430a86e2a6d3436440953658c1e18343715363a23e1a0c2c7838c951316a454441e580860792013c027080501c62e8845300df1bcc2fc400180e200040375355a6aa266a9acc5590dc54d5e9b988c2a6ab25b414f88a4a6a7162c1fe534b89b21aea086c6d50d9217ca06fc0df14a5041e0868005020d4cc602785e50a4e08dc9984185830a10929a4c0dd01b63dea9a2c927133e0e6c4c453378de21bac54f5301956a2afc264895ca5fb45944cc47518a5e1d425f1c0ed17c505a62c48168a40714e49014d918b263642542c6ef1509448e1859122a5c31bb49f752db86124b82333c6510ccd4b161aa93368c8f14fc32351cd8b92473227ec03309f94a9633e93949b0719fc6c144d78cf2135a67cc55d19f143ae2c390ea8f6f13943db4b79837e2de2943c6e725494a06358831ea4bf102c7dc5227811a12c40ab49a38a7e02a20d5c9a3088e06aa909c96d23ee264a907c2bf2309202e378880b09e1474e2bc857b1e3146ae2969189809e438a890c1b123553aae0d689269c5b014c8904d39838a0704142412382ca048c67ec455242533d669b8859881e34e23a4c2872335048e31f81228aaf21649b487488247048c35141698aae175a091c63f277e05a409185570afe483a671c7e50a7200ec8e94217842e0daa510c5351d55048e091863f0daa1b349cd41238246489c31f8169277d088e14e886282d305a436a86cd0d6e288435a80930132048c241831f063a0dac0e382c1218e0b0c8e3928f2312155402f4221863e085e196831c842b085c10a8cf519c6088c6744215844208bc10a8d08844333f469f4217842e08e4110822d1c59489e2ab934a842f085c71282251cc5085e11882171da935a66b28407082a35a2901c5310a563aa28f2c52d0a6614e482b51dd8aae082a67ec21919f9466e112919aa3b7180c3028d2aa1f7085c87d51d98c0a18c23dec0170f79475e3018630a34306b48eb5173853a242a8b2ca97053a285a8a2c081014d44ae1a3836a964f1b5436686b5164e18dc8c151078ba6447c9fb50fb809a438e019910703a13bc6027804d1de1438601c9110a16b04bc6dc500d806e335a782c53303a13646298913a970f2e1c4a7463d83ba18f42a34515a5b6241a0b4c51508a205a2685c1ad23b12e1e534839713c12cd60e081db00592a9e2238958951b4f7c9b24a8b8c96299a00cc019004e029a51bc1d503ba16da193c64d064d2826241831e92930d849dd92fc9227244c20984091fe1244e80684071fe9128e337813b0992128a463cbad1525225629d836880f71bbc03d486b899613c242bc6ef21c618222e6c5cd11b51f269f483a127f10dde37086df0b1209941bb808703490de6194818306f11c9e46d83a1118501861ad864b024201820fec05303f91276268849c8d7b048487092608d4314340f4466d8dce43ea312c77d23c9173644d839b119516fe2cd86a08b7b18dc18e40cda78e2322015c393072a2552011c0cd1236008c2df81650c4a027404a8123019a220c336887f0b7a16b486386d50502495c01582830ba2173c2e6824103fe0cb406186bc8b7f189436686d510ae03340b286251106008c04a809d0daa16f42e885cd224a2a64336887f218e16fc36d872703b209f48c1925725ce4d8c87b8be9150a29f450b8a9b151e2a1c53483b1098a21aa393c8c7048d19b61b08a5e8047048c06681650c4a2a642de81590bb2084444a81ef00460a0c2d7866d048e2a1416c834911aa06bc52d864d023e49a43bb87730f921c9c40d8133026219943308a8700ca14a424b9281118b204c87687210ff5008e312917300452256120824503aa0d9a011c5bd02ca18940668a990b9a173c36a8a5b06aa23141b3866d112a4a8412281d904fa008c00f81ef24ae0b3c93487770ee61f2440d8a85150e4a0493084590c422d1a462c6d503aa4f241428023026a4dc240bc083050918960b285bd102e16bca068123242e189433681b71176364446280a0902f033448d80cd129e0334a068a99102e0d6c51d490d89a22a6a40bc0cd102e503454c81af153628ec373862702024a7454348bb848e0ccc120489586ce44aa40bc0cd024623523f0c43f154d1cb62f585e721351a7e8b292868cdb0d9c12345d590364a1a2dec123019a48f2149c081071907a62bf85b2819b059433685cf0ba21a7c22480cd25420a4c0f4809d012a0efc12381d50506) (q (ReplayFast.packedGroup 6 0x224441f80290036028405185af09b21aec310863f1106110c4458877078a22441e184d710f606cc25f86ef09e21f7c40e88470cc10f16226842711060f1442584bd0982505a226c88307820f0c21c8443107e4fdc9bc4443887211342218887285a21d2213d0a9078a212c43283c310be135443d859b110e48c441f845310ea109ca15523191060f14425885f09aa21ec43286eb036613c43ed87af175e21d4854859b110e17441e183c12841217e44186eb078a212c432923110f6217c41f81b3053e13c444387db0f5e509ca12485fa1520f14425809b0b42217a854d0a9110e508c21c942d26f1508e44190a9110e0f144258865284648c443d9425285250aaa12c3c3285a4a2443a54239106132c854888710ca5094a11942d10ea2ebc1f687b10f561072a16c3c10786503aa15c4eb1105508ea1290a9110e508c44184cb2152221c3758865036613c4a14c7db0f5e509e5d7844f10e950961e2884b09aa21eaa11c455107d42a61e2884b10ca42a404d829910bd5086227842e878b0f04a1083c518cf319c5cf8886878b220c0d686eb09a221941e183c510ea4de427887db0fba1ebc8948baf10f6472c0b58870a8430564014801b0141319e43283c107860a7c41f845127ed31866338c60a83f056426d541d881e41b2a0dc3c3078a328a43bc64b10ed506608b8492a82f48c443d5415857e0c620c0c4bf0301504e0ca818d02f51e96a0987a51d49504e137827b1ead503e2e8842ea463052c918540da61e43dc07890dca7870514087817a8ef306c4336877925894e761ae8920a7173f8474f82ef203536266c482fd18c136269c58d9905ce36229c5c2e505fe395a9c2c6af0d521b8a997c2bf06d94cb67258b691d014cae2578492a62325b48e6899292474e2c49152cf8afe160437152c794e64e12625c50918952bce29c8af2a583265c4c48bad13254afe19c932ca407480c74384071d2d480e20a840b1cf92e462858b90869b297448e834d14790fe605f83f8a3cb47949018e870a4e3a12938d2710bd64b3a938d0450bce415a911c921072a245290ec3a114dd48368519222a22f098c12f858d0715002613682870af62b8c00482509ca710547294e2d9c5a1eea880c5e51df943c647983de9ca7102c81f4d959b2a0b947294ca7994e0af265fc43f14f920964128a190536235a65dc0bd01721002655c5f502ca01bc2dd4ca984fa492a06cc15b01b2042a64fc6cb0db617e264dc289222d251e1b8894704a50fe61fc8432945b089c1d5c539075517863b485e08f8f1ac424f44c3824244049494453817a17442298432892b06b426184f086a70d4c51644458c96048422285c5015a10943e384949247248c7444c8b84b21a0c1c7445b809e0ef437c86f708b64ab23d1c7a32559321e2c584a908050226044842d07fd0aee14382ba98cf0bac17e83011b7d318663082e905f63dca630cdf305c63742395c6852785189626891bf02d6164c3958625050905ae09c839b02d53166118932a854f0a9c46d4c55927200ac4a24c53850e4c5a627d2a70749311e0d492708fa747cc16b47b38a1a16ca339c6b7094b14ec2db418187da19cc0a08bad094a1f4c0c087b30849307629f82469823180c06e92c097fb06d40bd4bed89f232aa5eec3af023e1cca5e5c19507152ef63288345068e0b0c1b644a589e248342524ba7a43a20aa5bbc67f273916fe37485be96c311542fb4b01809a2bae295827085670e54159470984be021c3844a218b06100a506d32f0349281628e850f0b75248e0e4938b1f060ba470048e18a7214b47e048df8a6214ac29a909a90cf14ac51048418a3a143c2d947f785820cfa3a5d1830be50aee3a581fa83e7090c5ee81f30fee2ef415d8c6107661b843688c590be617945068371183907ce15d8c6107662ea462383bb1082099c057827d048630745b083a517ba084c29982e3039a1cf43a3876910ce10446298aeb006611dc627860b03e5219e057884104fa2d8410981ef048225b2420d2d121e10aee60e82bb258e2ef43fb826b13750aee141884105021fda0f9c0e303e60aea420cc1d10820a045de484387660ed418282ce908302bc5b0821304ce0ecc1da8243074a2f741b882e3140a27ec1918bfd0626319c29b8605039a1cf43a98769128e09323fbc867015d0fce1c1892283472c043fb8b7703da00c464f8bed14a6018c5d384390dbe068c367819309ce13a42fc80d30bd608dc06588df1082210c03588e10e1a1c5437b87fb07e63024a068c86974f326c1f38c550fee2ddc0f6803914a6018c29583b707921e4c3cc880719162e9c06f8cbf19524eac608823b281e321c98892bf17960b7465d540f8fee2ddc20791751975322e1f38c5509ce13a4645807307fe321c207807d19762bdc5e54c8b87ce31543fb8b7703da00e45f683b70376322c37b4e2d869a0332619c1bb1c591fde529852d0fee503c61985eb1935504622389e898671fdc5299411186613a422b8b01018a327c9d35411a82214b452954118bb21fdc529940f9866018c2b687fb0e8e2eac580540da57e32ea64fc4e9009a013c64f4c3384ea30ca5f6c0dd01b62fb2654c6050c062fb65f6930319514e4e2239392a56f1bac95b540b8c061182927c53d25c5491e02080a08ee7493c12845d58a5a08c45d591ef16790de692381ce869f) (ReplayFast.packedGroup 6 0x251a608c2f9025e304222fc0dd08bd35a695782d69a73174422785f898f713542014c71a40211325a1c05b1685311e37891b08e570554395426389964e4a047c08f0b1e098a610c14917f92f0e56384030b161ae25e0c45104452e4e9188e78971703040164b2b80360964595852296f308ac2968033168f013c065916917292cd689291310d0202140208b85014644bc26a8bfd08f62d32038c0850082028c29e85830b7601c42db4b2781ba1182544c67d070a055a53dc3610bf515ce2e48c20854702041514571860608ec63d81ea83fb443c0fe44f58ae613d42b845558aaa4d6200dc01b1511281600d93f88cfb006c33e474b80361d2a0a7c01b029d054e00d81529293006c903488d8036473a444c01b2391221600d8b2690ff006c4a4487980362cd2439c01b241121be00d93ca90db006c9ee47cb80361f2a434c01b2675219e00d8b4690c7006c9474851803649b2424c01b2231211e00d91c6908b006c8c848438036460a416c01b18e11a6e00d91268cdf006c863402d803600b2291c01b0a45061626285c50b361ba43378185105a1a6a41ec22307bd20be06d860516f11fde05780510349110e0cc84428cdb06b433645178dde145a226c4c5089913de01d84f68a43020c9f5447d8a4211f23bbc14d23690f0e01d83c28ab315641ef47598a72219a398c1250fed0fe62e983f88e2f03a442146c7875e49921a8c351226d1a7637393808d0b06cc38b466d8dd629ea321c4bf0d8d1896375935c8a2f0d549c644e183624a1a26fc3c71ad1127688393e288fb1944973444187424c521b9c231274d0cae2e28440865306f45e0417f8dde05fa159c23123550a3e0d4866c844702f42194141824248a2055d25506aa45bc3ef4027898e4dea00cd2cd10c62e2c96680190382071414285af10a2088c442401990c6009c00c824b0156099c0e28a0502823cba00cc01910dd07362098ff8828307140e080270156218c12582771c6500660e381c5070e05240138267003102ae446802704ce071c0e283a3244a109c4244027804e223442d81cd015621bc342927910f22124422888903521b9c24e40ab911a02ac3738888815722341478879098a0acc436814109c207040e282850b2648fc41780ab109212740d488448157218c04d883d0156211c42242b3838e07041948361062e122418c428f851e0acc194c869111a218c290850f0386071444486430c4e3b9c1438f308567071c0e1886d03820d8491a833f062e0c64369819508fa123c25b428f9112211414781af035220f404d8848851f223437381c1051e20f404d862510910a3e44680c50e620acc43486e70ce207040e282850b26071c416869d0c420c7408b9216839b07040e2885b050a22340138863076207344378b930ce20e5404d8869107a145c055834906c22114444886d023e06bc373864d0e621ddc1958329051e0dcc93284df10fd1cc60d787e321aa21fa0e6c88d004e084443183b1038e07141b7868507120e1c99c9279158e21e4334813710da212427084c90742136c0e6828f051a21146238888839b071c0e081c3038a3bd47158eb50afa456c3a9873d039a072c27c92d91d81145e0e381c124f507c62088d5c804f218c5c5802710c62144424829b013620f2013c02703e204e443741f1804e05645c9888d10fe1cc45e1887e804f22340e381c5070e05244248863038e07141c3814926aa214499c886d03e21a141d088790992145c342887910c6070c0138ac709b63bd414d829d107a221422983ed10e5009e342836f038e07040e181c51c5e3b1475c8f01004e3bdc2be807d22b61d643a98da10e7a12343f28eee8a2f34e442d402780361484287851d0a2e009a9aac86326f24d540f88850a6f34ce44365355838e07141c381491092070c0e281c7070e052434284d109b63b8299cc1c7038607141c483870da64ce298fc63f0d754b360e081c30481489642d888d073221ba24ec1c1038a0a142c9849c8e631cc4912527fa04a39cc1758f6ca4f7045c18b5279838e07142134ba5a58a49fc5d24d398b2634e2918c2ed1c9148960d684cf0fce217a342c1550d09476e0e381c5230946d6164838ea35f006c04b9206a2df193408f87250eea207409892c50cc203e493c513d87160e1c2c6924aa21702f496650cb82f242ae04291c2a153013c2a9821d263d319e136931e986717bc2f893649627063c0cb817a9123476c699860b1af1222e842860b1f29221e2a98c3291070e6c5204685838e0714342838e90f706b426684490e2d21de412935490eb14d41e44871809e2baa432c27d048d217e37591ae90971b4c35b4831906240447fc840d2045211e0d78bdc805310ec014483f8a52050a40cc1b124491f3e2958bb10a9e44f23d8c4d909250d5e1ab835d147d1e3e0d890d4830b1ed43c7843d07da06148da46bf8b922c4a28dd16f0fb9038e30580e2892b02f421b444d87da442a221c19b0dc5038e0718371057a432c8ad442782920e1a0e9c1b90a6615e493d81d2878b0afc1a0833f0da62f2a1e1c539039d07f62a981fc87831b4c35a4029897e4dea00dc01b00520f046334029878a2244014887b09a6506a014d37910ea220c00d83c511222194014851b097e0fb45d7937b0f621ebc43887cf0fb60f0c42591ff0136098a1e1c8190d7e125200dd0ab078a))) (q (ReplayFast.packedGroup 6 0x14a403181ed0dba014415d81dd03aa084406f819f03de06ec1a28515080a122c1de8603275615ac407873b0aea165c95a8b08880b18141918dc3213a4eaa15dc193034611ac23f8b7b01be28fc52981ed0cba066e5888c691966037463540518326068c240871d03da08ec028819b14a614ac01c80630f222c440cd871d14a614ac11d8051042207b401c80630f220d240c981a308d62bf430180dd0a5600e4031879101be0f24202917d21c21e4c3ce87b90e42117c87681a90985066e5ab871d14a6018c11d805103da084418a86d70336139c2748ad115da1efc5008311060607545ef838b01b62b0495c8c490576478c5df42bb877606ec03e82ba9583307c6348a530dbe1b5c36785f318ca2b0435a92c294031c7436f823b00a2294c06f86cf257a17cc5608a01050e2efc471c27d2496142c8a9471d8e3a45d40f68a53062a064c0d186d70d9e00fc23f8b2915a2319460f86b518d2149c34a80df0326068c27384db02b211ac5828c508e3b45d40f68a5301be064c0d186d70d9e139c2748039007e2ca435a846b2262136c0ac88e302161c743cc882b1612103c57a48e381b60374471840f195d2d7e13e915496b703743ce8721283e042a5a5c7f318112cb630182dc96530c4494d4b218a6a2cb258ac0df15da44445884aad8bca319a3c8c21f177515c611b8b468917139c56f92df15f9101602981bb01ba018c1dc84e709d22ec43e7879318fa15d43dc86f7164e01cc1fa840515e9037e5bd80df09162e0c62082fb178a2d2a245c48b01be2d7c1808bc51651122e06f82fd05fe2f1458a40df955a064c0d1879101be11d49818bf681bf1e445568193034615c45fb8adf14a6037c590848b17bd2c861128063062a2ab4590803117b515c636b819b16b60e343c8857116af064c23f81a28ae3294c0318b5705b22dec6598bd5162231a41de803f257a20ac2b88ccb0f262ecc86682dd044a490c2fe832105a12f6e2958bbb98fa20aa3c8c1ed05fe2d6c5dd81bd0f212d6e01f82d904fa43242858ca88f23139c18a8b5b25be07b417f8c2d01ba180c1de8a530a52018c3c8873915d200c43df801100fa4ba4612479189ce13a42bd857d0f2230f25adcaad17b60bfc5904b5796ae2dec60d8bfb05fa0bfc0f68b5a955b2ab417282e305ce2dec5a5831517052ab655682ed16f63102556c2b115592f96009922a978b064c24181a2955b2f1455681ed16bd2f162448b2896af2d5c0f682f916f60bc46204b5796ae2dee0c9848103452d5e5ab8b8305e62d7a5abc2f705de31025aaca39147613045204b2d85da465a3a5c239006201b4070874a95a32cb401c803515a12cb6596803115d92be610e8b54955b2ab462082e317ed2b062f28c64955b0bac17e8bda94474bfc3dd923d25224c4a4f7c53705d64762422c6030c0a21145b948e389ce2f9c96f8c84908b4c0c5ab47a187ca157a3c8d2b918491d2e02680768ce7048440c450783620d6c42b449b8a3214342db4193a5d2064c25e86d70d9e13a424d8409081a141c3a58c4d08ae031457683e5188a013c3c88bbf0b0a0a0433985b88f23294c11b83bb09ce06f403e879116c607b4141853f006216dc03585190e1a1bdc06a80dd08d231423a5d2e909361d2c1f3840915f11d2e2428b7b14a64ba424d840908da0f9c0188ca5192e14a40ae8c268a0f4ba424d840d082232841f38c648937064c274849b1d8a312464784131906115c0628af50a0e2bdc5e2450794a608dc2958749246e01da24dc49b07ce320c3a58585178a06f42ba8a5300c62bd41f18485090e11b46368c93092232141dc85290c0600c428387a10fe61c3c11b8be48e97294c0c984e90e96211422b83e118da238c2f28c8e91c72bd4062853d0b6e099c62c828316d521162f58c828e972bd4529806303261d2c5b5852d046215b43fd87471756099c24d853d0b6d1d2e0c9854509360a0c2db449b87ce32820c9c6df0d9e17cc36f86cf0bf21d2c27484e709360ff4511874b0936064a3dfc04d009e01da0c9ca530a5613a427383fd00c6176425e845503262dac115803b0c0e15b23c8c03304d21e4462c873d0e6e01da3a5c6df0d9e1efc978874a8f7f1b7c36785f28e9712f43a5819314a6018c20685d907ce2bb45b182290a5a15b43fd874715822eaa0c9c19303360c541418aae8937126c3a5c6df0d9e17e224dc74b0b0a160c28885190a3a2224422849b178a238c3df80f9062a2ab45b58c25192609a434b89f291c7139c26584bf144a27bc14b845511c5330600991408f7f12f40c9819b02f61efa511c3e718911efe288851d0a321d2c44484550149126e1f3849a8e6f4334629449b881a0eec3a58a530b0a144428c851d1112139c5df81bd00fa115424d8b9b002600bc01e803f08d2451c2488aed16c63144622804f19821e4226ec6030c0a31449818bde893710343a58585177e06f428885190a3a222442285d909ce11545cd80a308d20074628849b09ba31a406f82871446132c51244dd8776294c03185110aea14a4301873b0e6e1fc43df856d09ba0844115821f03da082c714474b8d9e1d2a762c41908223122650cca1082e10446414ca1991e1024650474b8a16147428c874a895312a49954ec1a55623ba75acbad08761f343ed84ea9c5f46b49bb820a9c57181429786950af618c440787530ed2) (q (ReplayFast.packedGroup 6 0x9045b580c504d2023c57b924b2022354c8138575077600cc29683e5200e013c2a782b302de01ac38687150df21cec3fd83d30ade204c3118299142e05fc1f7845a84d32dac0628b43042209a413a8f2d1a2600cc1f28f25009e01ac38a879d10560f9c7914b6b84ce4c8c0528b6b15ee4edc9258083198617cc288825f16f3004c67390ae96d7099c99185d91686084413482751e5a14b41f28f2510261fe43cd83e71a2600cc796852d07923c8a5a1c26716860a82058c27704d209d404f826716d609045c180c50e5e02c47978d532032409c0418b7904be401c89e8943865a2e22058c241042209a413a809f15ee2e3c7968d130a5a00cc5bc8f2517120c841968f0916f61f6405890e30e7a13fc005894297072dac120821104d209d404f8267264617d457b8b8f1e5a344c5bc8f2517120cb47848b8307c63c8a5c1c3ab16f70bac1748f31091236a25b5c26904ea099c150916d018a17642fa8af7171e3cb4689822b0a5a00cc5bc8f2519f23abc3bdc04d0aa22e3204fc247013e2dac3bd4b73880e3fe25b5d16d08aa2bdc2fa4b2585f239e212ed24b0106144412e825e96332e7c2038b6d1cd9027e1238b25013e2c647194b5b98460e3258cc09f1cea09b458c4b2584d2027c796827716332dac8b6845516d645b404f8b251632099c0b2936d16b617e432e89270de64df49ba84cf1d564ada04fc24704d609d404f8e410ef64db413a826b04f2027c7218b19046a19745ad8e45124e43143588e3f099a4dd25b0c1ed041d1dee1238b6a86bf139c051431583da148a04fcaf704ce4edc5b082670106097c9258511276e2c6413a827924e6023c04f80c5047a33dc18a8013007a083c6cb832105e204bc000c35f0ef61c4c000431584f209d474b826704ba02ec0ff805d00b210dc747831508be029a18ac0d11d3a108c5408a5706aa245a12ec019005a083c0a682c92279027e133808304be492c288827904ea2df458c8019047a33dc18a82a9025e365c04f803d02e244f4422825d09210c56133808304f209d45be818d031e0c546cb8b6f825e0aa25b0cb1904f249cc5b08b6b84ce0a825b0cb1916b645b486286f316c12c6658c827504d609e47188af71cc92d6e8b6882716b6115400c936d036a025c048866f067e034c43182c126d64dba5b1c0e900592d6e0da826722da2d0c8d68b578a1214446554b4388aa45b2592cb19044f089c11a8e749633396413482771e262bdc7d94b15a10e1794844425d8592097401644a189424a5a588c5c917e52c260a784b695fb09642c84a7394e64b9257ac1630d322502576c0ed02512ba614d89fc852b0a545084adf853a287256ac46105a52b4633e84b895830e141324a7ba1ee29ce8d992de94a705440164a0d82a228060a6802c89eb197460b823510221fcc27a48ff8916496a468c1dd03aa16ea436c12501ed21266308b931b19197e37386c30d1a197a422c05900aa064a2e9c197225e42dc2e98434905b09f498240e19be2354c80380e10e2a1e744168bb11ff120b66a98845105a0be4242902a908b1c6c38783e3204e401c070c23901c120b6018812f08da042406e901e90530dfc0c947e5887a50423eac535234d1f4e11b855118f91efe1768dc28f231f548a888748f0b30fc1758bd88e97022c0c947398602338a38ec36110d91c2620083ff0b1612da202c0d108091b8e1a58c6e80a301445a146df80a229ea2aac0510aa91b760288c328daf01449c145fb80a217ea367c051258d185602892ce8b2f01449c2456b80a24afa2a0c051141913f6028870889d301443e944e780a229ca26ec0510c29130e02893648923014484f448b80a22c62230c05123e5117e0289258880b014442440ef80a203ba1fac05123e90c5602890e88577014441441ed80a245c20d2c0511059068e02890d0833f0144371419380a2069209fc29b11a1037e02886150a8101c604280711911018e02881710bf501460318193034611fc576805115aa037c574813f0e8a09d43f2413f80761e6c93a4063833e064c0d1847f00a2037c5298063189a01dc5b7406380a2067c0f68a530f7e018c0c981a308fe037c5e28ad109220aec0dc852d09fa04fc39e87450e8e1ee41dd8193034612042358c6918a2137406e84610e720fd438242bb81be064c0d184e716c614ac240846b10562e0c5b9879d0f32211406e8721100e18c43c2810a83db4ba40c981a308fe014457a8c4916d6320c529813f8a72037c3df823121c6031409f419f8872064c0d1847f00a21b7c36784e90bf20fa48c78557048206aa09fc53901be13a4031823109fa1cfc3f9813e83371cfc3f9881280ef08c41d5405180a2064c23581a280a3014403b8c0d0326068c27380df16f6014403b8c1b0c0611fc5ff853509062b4443a8799100e18c43448b5b164901de0cf8193034611fc0cd807716f6294c0f682390e9623fc38a865d0f3a20ac634419f833604bc0f6419b96f62c4452983150cba2dec5888193034611fc2358ad115fa180c58a407796f6037c0c981a314a607b403b865d08fe11ac0cd407783da01dc097891e80ef294c03181ed16f60aec0ee81d50422037c5888529033e01dc1dc840515be06fc30293ab0ad6203c2ec85e50e762e84584440594a62dec588852900c607b410882b10916180c9d590d31021067e5298b7b1622) (ReplayFast.packedGroup 6 0x13d60ee871d0a461b4c36d85908003099c5c1807104ce07bc05791e90e5e004495e88ff170608ec0b282d9042228941118bb30bb22d5c2fc820f0d96437c185830917be00046a88d4b1aaa352427a84090c06353c2398d4c80030c841088a25018a2f6c0004bdf9f5a34d47d88fb51ba614a40188b4707c63ea25d9c1df17662f6c90a8d4a97b704bc23f848717ab4cf46f54bb3a42a3eb25c1c01900224af429f823b23d20fa45c4855d0cce148c2bf8b8284ef244c13b8ff2971b00d43c84aa7971a0a645ea4a25954e2d0c55380d1019e114422a827904d607bc057801104ce08ec5d98a2501222f7c0ca8171029213f45ed81de97bf004401f827904d607bc057801904ce064c422866f04ba077c2a08bdb9a3e42d45e84a25802200fc13c826b04ce496c053825d010202147a38b8d0532284449b8bd507da0e8c957916714492e365c6895097ab282c1cb893697672a9c22a801104760344067803f08a20064133853f093616e42db92bd15ee2db4288858123c22ecc0488bbb02e225240a281ff178b0b5c31f831a977f3c7478a840d1e312eee0f780af032619bc2484bb384ce2bdc008803f0a7e16dc2c091e10a224af49d185b9087209ac0f780af24b6029c5c3820f09ce047419c833d03be18542cb86e50d5645ec18d80f907ce20645d8865d1e763d142068f5497633cfc7a4840d1eb12e866a091771f992a9e55385f504f209ac3978ba118e63d6c2f58b8d12a206d42f6921497430044133803f0e5e47a40f780af0106097424580a6972706d45c7c5ed231d2e361d18397280a2a7a553c26b03de02bc008801904ce14fc899823b23d21cbc01f92bd15ee2a9c0b285f90d961b24379838d171a2d5c2dd8583171e02440da871d09212e3e0f780af24b62e1c8bd90df06164f6c25c895b1eaa3d6432e8f1c971b4af401f83e917121c749cf918e954f099c008853f22664af457b823b0e5e47a413581ef015e4efc5c685b90b6e18fc8b3858303be088c5538091036a122c26c93c310f12a9e29f85b70b02160c5c3917b08fe121c25c8da7154e04bc90a8d18954f3c6c5538f1c971b099c008853f22664efc95e823b23d200641f48b890aba199c2918b838b062df6111918e96f3063c0bd4b6b82ee05cc0c94b19867a04a23d3c21706d9188e0aa911a854b05bc152919a8bc314ec9d443158a760c542dd456f86020eaa22dcfb50602374a13bc91304ed0c562d586f30dba1a9418a440587ca3fba13bd015081a402a0bfc22b04523542058c52d04d1027e02080a2811f39cc2068e6c802302c40088267011e09ac13c8e4324961444041825f16fa05fc04f8b43048209dc22a80cf01a20a541b081ff065a116c2028e550532365c17289fc88b7033c13c8b7d04d6390c1b081ff065a28f42028e5505ca365a14ac20f0922052492d408f816200441338e7704da38cc0478e6d1cea33ac0bf809f1686090413b80c507ca39ac2078411266239a47398031091a363213bd24b0a22020c12f93b7264617cc0528b79198505fe0588011013e099c2fa82770e5e05fc13582791c86492c041825f0a2244f414a824122d90a565be832d0922083c0da926a84ef00442fa8ac882ff004405882671cee39bc1368e33081615ba008c01107ce2bdc058827704d633940bf801116860f9471b804f1c8208440628aeb08b509de0088b43042205fc06280b11cea33ac1f28e6b10e209da008caf7016200441358e4119ca0a54242846d090e11fc7228e3d1b0e38fc29484238062057214ac42304820a54008817f0e5e027c13383e917120d841968165227a17e4379918f0bda06d462a83a3073a2902211c29515ee02c4008826b1c82339411b8b8f0bd605fc397826716ae38bc711816f1c6a14f465585810b4a0e3461d937c852b2bdc5c780b1002209ac0bf82670b720a545c18e34852b2bdc20384131c72188c71f401195ee2e3c0bf80b1013e099c73a8ceb1c6606f45b582950bc239a429e8cab0b0639b41dd807d07c639ac211846d090e013c1e98e711b1a1e9c06e8031002117861208e7519d608dc062852b16322e24190832d1c922e345b685830bda32ac0da853b22c239e401e882b04e236343c9800b05da17825c6c453231d0a565b580b11cea33ac57b8b8f02fe099c5c68e690a7a32ac2c1845326ea10ec14a4b8d95ee38cc0628749163233e47134b6b95ee2e3c058817f04ce16e45b58e69170714f42db93a30b062dee111921496d7101c2098e6d1ce6188e2698ac6884739b42118e6a8adf023c7364295852a264a22dce6904d638d20b7c04d0aa208dc01a852b02dd05fe0bf826b0162116c57b8e4119ca0f9471b827507ce38d213ac26726461764150821104e9116e13382a102fe09ac058824103de02bc57b8e3b08b638d4020918b0146029471c8081081238fc26c817725f6139c45d849088b709ac57b8e3b04ce101c20980a51c7238fc26a8ac682ff02c473a826705424c8c10885d902fe33ac1f28e6b04ea09de1f38e6884eb14ac134cba7102505fe13382a101622d7404f8e6f19d6090406582691cd201048c580a5014639b403f840902fe39cc5c481770666139a134c0b11cde099c2038e6d158e029420984d51ce505fe0588e6f1cda39ac2188423119d05be0a1856d052e45a2058c0b11686084421c827704ea06e404f834904ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x95604182b50292097a0efc00104ba114c12a81df02de3cb4136902684bb09ac13c8eb91eb6347c0b78f3c84ab354c1368d1283bf3c8c1368ff88097453412a8001048a0cac87c804a82df0a9414c816e809703141338011272a000401f914522a6142c92580a70f7a021402580d103be097422941df84ce00448a9850b24961434135827903be2f3c169832f09cd012e1338011007e4e548a980a724b6012c284850187d24e7c1ef432b80224af412ac001048a0954133832b21f20292195cac904ce00441818311061e09540ed8211000203148a2832b03be114c2808c73014e02141f3825d84ba409c6a98ff90e923cba280c00108a6428c2808f2f1a2636a47968f310a5e00c40b78b471e460f8c792450184da0a1c8138d53107e40aa229ceaf04da3b92195c267056b020c88b42558002091400881db04ce451412a428da30a1d8c468425584ce0294133801100020774195830302ca1f3c188830f069217640ed82d90422031422a85f922c21bcc2298a8d051a138c053925b11a24bec0398575225a13ec0dd81fb1aaa348c6a888871a9107ee0dd804d0e2a00c4035870d0ea6433437e828715c609540fd81f71ede0ad428086f68dfb0134018806b1e623cb406b86fc8e2b37bc6d48df3050e20fa27dccff1dbe3b8c6cf8ee7006214a45a383e31db50a36195826702ca11542fc8a8d0022076c8b084530de6031400081dd06061f3c1c38311061e0d242ec821104d645ec27180a724b6234497d80730aea44b444281bb142a035c6878d1d1a2e221c69040d783760134018806b0e1a1c543fd80d71e8a3c341dd93e081af4334018804d037615445718b750ada0ec414684fb01ae1bda50ac1bb1b6e36946dd8daf110f15443028529077629e2442ceb719f6366c75d80310a520f8c9998eb08f9f161413f91e3011645ac2dd432b8002091456482670022076c8b0830306220c3c0ee82110002031457b914503be0cac2db80a70aea01cc1f383e5142a28940dd88851a8a355466a8d231aa21f3c6a34885910e22146f787491bc928967578ed91dc6367c7738ebd1db606f43e7c6050f9d0cae008830304ce000457b81db228a077c062916106220c3c108832b014e28dc03985750bbf11fc1f185df17aa28544438d4b1a9210246a74887809a00c444392d2942b0ee41dd8ffc910f4334018804d0376221437b828701b64c5c7b748859b523c247928f311e5a00c406d86050a52221a2efcedf1dba1024770432b84ce059400881db22c2088c1f4925b146e0aa628883de8497195430a41df870e2a9a0c0c6f302ca17ca070c0190de622142f940018002099c1508181002208ec01f800104ce077c99185f5089e028c661808507ce2f44125883102f209748c780e084bb09b4791840f1e4d092e13582791e7a347c7a3840d1eae05e45b78db883bf00048a6418183020f9c008823b0a7e099c0008181257a029499185f10bde00fc0518081003a2bdc8c585930032077c12e820109ae44f408b82a906361884240863f17060cac9c4862514de092c50e425d84ce4c8c2f781ef015e083c2ad92fb0b2e4b5c5c182a927ae0d5414b8a0683bf004411d853f04ce00040c092bd014a4c8c2f883e50bde00fc051801d15ee462c00c826b03be080412e84d7022e0aa418d84810bbe04bc321cd171a36103468a45df9b5636d42068dae89af07bc0578461067609d630a852284bb3c7c78b8d1104ea3c520efc26b04ce4c8c2f78011047607bc0578019041e14442ad92fb062a165c26b8bb125ae2efc32e93fd1eaa12fc9c4418184ce004400092bd014a00fc57b918b0476084496b81df022e0aa40c0826b090a2f7c5ed8d510cba35520c0c23b08fe12146d381811e363c642048f1c83bf099c008803f0002028c29f932319560fe49a84181825e347432e8d20800300045a18267003200042288011007e033c06881df07ce06020efc0850802029c288912f177506060008455002208ec06880cf007e114451281ef015e0064133818127aa20c43f58193108a0974321866f024a0ce410081df0122463c50a915d0bbd285600c81dd142a18fc241831a942b136c33e934c8c87099c0008011007e289411d818110621fac9ea80d103de02bc24886430a12454a321cb890022000406880cf007e115451281ef015e099c0c9884504ba190c33bc0250251190e008803f0032099c053802d021e077c2efc32b04da038607090268657344c0978da88303000422a801104760344067803f08a210e4512801904ce14fc95e8af70b724efc2db867723c22cd40ff8b7b030202044a480a68303144433b859303de02bc0c98bbb09720cf404881df0c2a1b942ef82990302285c1958a108bbf2a5c4a886431521060614c85df142e282c50a818114212e0e7d38fab081a3eba5bdc1ef015e1ac42cb833b067a0c6c1518192966b099c008803f00022bdc29f84550b6e16e433b91e10a22126c95e823b01a207bc057820f0922007c92d81711789000600882670002453c43fccf907d10006008803f03de02bc13391e90e5e00042fa887f11fe09740b28c7316f62e1459a81b50bd921fe008803f04ce0fa443f80851726029a43fc01104ce0fa45c491e91706463c9cf83f90db6012c43f915297070fa45c48011047600fc23e800104ce017412e855d003213d48a9804b16f9) (ReplayFast.packedGroup 6 0x1be037800106c2258a3e8c24108aa1f42195c32b17e62d1c1b14bf3848211542fa8bf325790cae22a832a991f4e5c4f3432b80de000439785f518462bdc19581a7036a00641c68963048214fc4ebc5f50b2600043ae81530dca323c4f9893324fa275a647c9e71262274c336c39b0cd90cae2fa826d23d21cbc88580d309ce02ec1b58241257a0c0c43c830f01ee17d4397803f25f6029c1958bfc981b01bc308c00112c50f0e8f783c286a3184407b406f991e084422a806f0b9e38bc1a88c8f08aa47a403786db0422307c2ab49c588d6120c43649c38122025c0164903938a28fc4e1890289bf30346b284df0816355a641cc8313cd323e1a883b50422115487c872f23d245d42ab92fb11fe082a642c4cb13cd0d460b28211000211542fc89e1120e272c1b589e50dca1bcc0d88c8f13ce0d4464287df051e24c2647c21121f20854644c53f2265321622a81b52382081a0fac1f50bf1320e498839b13a51afe09c86be98fb06d408b8c4c844f089c7d88e59046234d2639c487090a0882637c9e506ba241a636c1ef041207b605781ec83a70eec0e94c6b9a8a3e9c0978de498d335141128ed898cb11ac07b4c61829e12d262ece731a9e08c48104c51955224e2494c4bf099a24a2626c019235e05ea624c3971271311615f913c98830afc1c349ab899626aa61ec38301e20b5a61dcfa91a6a39641598fb0895312a45634ad5871a053456a838898670ed4337802d032603c41a34c2d829e4f4a613cd3d1fc608c47304c25932610ec4cc492b9352131c49549ab89a224aa48fc97512f225fc4b4802912f90d5e1ab89ab06b2247a4d5cc25147d26964d29289135530961ae890e86a70ecc0c9434b86960d4a60fc345068e0c0c1b64c1b868a4cbc1a34c178cde0daa3bdc2250ef530460188c10981b137c6b044ab810a12ac1ff4bff882a102c7f84bfb97f625141cc89548dc7006401644fd876a148c3fb84612741097e12f867709f90d4e3718353147d2fee1d1839714dd29d61008a7497ef0e8c5204ab78986118418e4aa9873a0e7c4aa4a758b4a16ac34d8a78944f2adc5548a7526f6289a5f9c6f3024617e25f3d3af048d2f7e3fb834297b71fdc1a344dd898613725eac5910a452f4623184da8ccb1bb43324bcf8a6a14e46c88eac978b18542db42a3807a0a8a5dcce212132424c83f8bb91f492efe089802c971b1b4c5c64bb981b631743058ca697673eec32e9048972703bc2344b8d8b221fda5c1d2e509252dee37985f296eb139c0534b6f8986491233bc01d0ced2b6e56d8ad4968f1bcc09192f09687189c2834b358986455a58bc95b26012b96422820695c72a9c273815695b70cec1988244959307b42484a53962e063c5294aa781a2033c0c94a53a6fe144424847778eee294a53cc7f7033d287e50f84da94631ef49de4a25a366287e23591ca942b2a6c5419289152924460db836b0666064a476c0f70059239e2c0867f0a45232622a81b6917f1dd451f891124d228c244ec8d5119223649648896910f06c444b488589963ad226ec4dd092520fe2a792d4906700fc66147f78ca6194429147a1829e12e22efc4470bbd19d62c5819e8bbf112447245b58a1609822c2cd61056640d2280c5850a4513ee0778492888323b447384411139114e41992c8853332a42859132852f048c2da426d83220684069426b810e030a12ec951072e29aa0fdc6d10dc217ca0efc8df04e105be5728bb90e9230d20a3d1950215035e01a852b266500462dd86750a450006008800104ce45b45a191330a7e17d2025c4d90b71000602580010489012e133801100964e548a992bd0a16492c0ef404b84ce097400881db00960a64564816f01ae051c051416f9902077a06bc00104ce097414c8ac900220c0c188830f03b6077416c8349009608448c5816f013e01cc06b826b07ce11fc655817b0aea069c2ef829700e62b242ec826702ca4e7c2fc8cab09c61bcc2ba826d03f622fc6a5426d943e285c50e84cb202909ae1f384fa81af099c0b78011060644f4187804b01ae11fc0bd40d784ce0a6404f800104ba00440ed918b15924b5c1818311061e07741a4804b0422069c0bb83e704d601cc2ec826702ca4e7c2fc8cab09c61bcc2ba826d142a114c06b8d1b1a2e102468c426d910a3acc14b8a1e82df0004133829900220c0c188830f06c2076c025815904da14040518b9b003a1e840b7812909cd1e8602580110622099c0ed829923162b241b081dd032205dc13b85f104ee099c0b2800100320f943d087cf8d6e1b4c2af869a8f43099c97d85bb0a32092a280ccff1db23af46cf8b8d1dcd09b6000826704ba004414c836103b609ac0518b9b003a01fc280812904d91c5630a85970b751406000826702ca0a6400883111592076c051836103ba012c00c819102ee14042d286f319561adc36986fd8f421a6a280c26725f616ec28c85010be2092a280c01d04ce05942804453852e282c1cc8a1c85330044181830f03b6012c00c8267036a17b414c845523d21cbc0698b5717fa02ec43180f7065711cc896429980960974008830f0532077c1f3847f054b1cbc5fe42998002099c0258011061e076c00c85b9053206544a4872f07ca4fb214cc4d917f905be0f98ae502de30d213cc6550b2d09b60c987f703e62f340b78ada84bb099c00883030096)) (q (ReplayFast.packedGroup 6 0x342c73a45bd858616f272ac6ab0d4a29e2727c49f18371bd430a4bcb857e2f2c60d4e498a1a35a2722c4470f8512ee0a784ba971b1b6c5c64e438a12468a720c113108d38f601c91a493d723dc8b9891c934b4d144d2443b887627aa633c06f02f903b60768c669c7701bc2dc425d84ba278a71ccbc50b7138de037837f0b7125d634b90948cdb25d4336897e9307260c4bb4675800219d20a8c34702a24c3a388c3b50cde1c440c9814509b538ce9fd861306a703c4076835305a1260e51e829d13f919d61158af28b0f161c33a49259722127a336c9830cda2492454c8a90892111c4554e2f85ce0bf47274c158a5a3052715ca4d087629121abc35711ee4dac4ce4e29886210bc0c7819d06ed389e30a85b294f30ed453c4e23a64e3d3a6e1d3f51851361e2d487f706fd165e6c3895086ff048c2cb42db86fe0b6c16b4da79336475454e4d9b86162f7a6cbcc2927ea2ea24d7c6db0daa187c3e540f5838a03d4972825700590a9e1538a9e925b24b44db89af0cda263a6c8c7cb0869361e493829d126d353615f838b0da6306a5e2c53b0d562f1268bc5092759343e3fb8ce68f6714643d94d0b9a160bec1718dcc9a173dbc1748dee99fb0cb42308c6e998f006467386510ca6222494a4c8f857e0e2258cc05916312be60268af895a30b9c7154aa99552323a14bc06f052d1e4601c8790855f0004157467f80862b42162c67f058920ce13e8832987b06b487e429984fa0a6227bc00109ed156630d8c3c80b7016c2ac46c58032148a0f6c1ef03d91a7637686c4827b06f409e456b8c4e1a72156c001055908961da856a828708940a14873838e21ca428d3bb10a1327e03782a0992f00044b148a7914e2662637c5ad00322224421855e984b0d7446c4bd585f60bf46f14bbd8186064a4b1cc6f12c523065de841511812ef67ea84071fbd29de08b91c286970d2c64b488da55e4b7a22ac01917a90d46309835087bb29dc54d432785fa0b9c728417f82fe33ac11b8e7480df1154446806f21f20c9c04c8093003219bc1ee85a70b5a1fdc1a38cf9177a0db48ba8c7307d11afe54d8a990dce1afa509ca130fae286a5efc343277619ba55ccab9133126964d2899e977b2f7c0e1833e973f12ec23984b88d7f2a3448d8a87142e2a645348a7d129e2a6c325812107621afa583cb070b452b461848cc70a1a07aa52dc75f0f5e15cc8fb824907d616424d2c9ab133230944c48d0b124d0fce12c828486970d2c20984171f850f7622a85f500de16b419381c70b4e1fdc04980990cde22341f98b9f19f20d145de836d11120b041ee884687e701bc19381c70b5a169c3fb83f305820b0c4238889108608141ed855e87e701bc1938093038e026433785ad0b4e1fdc1da89a50be217bc55383f3033d2696037888d06da1cbc140809b0b5e2db48ba85931846296c5bf90f70976136c9a2899f12ee266447b935f13492ae648d835d153129de51d83a1129d2236193806f0132024c00c866f111a115487c872f1846327c53b8347040207fc444884708ce21b4244861e95574f344234a7780de0a0c9944a2995722aac514937b14ed11de25d847715a12236193806f21f2169c2d68099012611f400c88890fee08044464ce7a7762232672c4bb08e62b4248cc919122a246c4858029122d332e4fe8a33147228ec0148a34996728d48fb89fc995f43d42d1434b9fbe3eec20c8fda864f43e4037834b064e32ae1418246994f39841d58fbe869701bc67e834a994b103c7e84ca19f663eb420a8fa6992f3f947df84151fb5319e0788192858b0b141c4434ba1f20d2c037828108aa296a61dc14d154d296e6118a5a8e6f34f411b8fe286970c9c0378001018a026c39b834b22ea43e21a5c34b16fe4d1472c8fb11a6a14b462c8fa9218620e476447378e6e43e25d2cfb1046e34d239bc2d900de026c1938001018a0a0c1408b7f268a209c72c8fb11e2630ec69a8bab17121cf439b8ec8970701342a88c66864f01bc67e832696b7253c51d839314d10c9e87c8455064d296e397838c864f308c1b5806f05020a0c04d832704821cbc5c4838d07d2121c2428367063a0ac448d8a991536296c4a78ba514d129665f38a1f23d91afe33886be94af19f430f432780de33f487c845500de0a043978b5b00de026c9ef836706d60d24193495b97060c72193c72f00de0a0c04d8241184607bc5c48b9f07d22db4243848517ce0c7425c82b112b60c9c42f8a14864f256c3ed87cd0f5e1f7c3ba88c7064e281c52b93b114b112b625684da9107220c519402b8056487227dc14f005a136c27d4bd590862f52463ca6d118e2a02606c08b04c92fce8018d4f1dc242a47954be7a69a136a5a3c2291d45275e26584cd12a907d6375851b09e101be0378455000207d2037c45517e617d464f8b4703de02bc0e1806f181a08040ff91e9048e2f9c29f92bd007e0b0415f871d1386139c0d389d6992735bc0978e1098fb43cc4f04bf3968e17d40f780af23d21cbc97d88ff041d2d1e0378245181901be22a806e94eb1bcc0f780af038629d23e8cc8f138101be000806f03eb1bcc0fa406f80de1f4487c8c230b2642b457b83890002241c4f089e51382279c646935e8fa3303403791e90e5e43e41b081ef015e2e241f4847f25f623fc63e8b9886574dec4e9406f865601bc3e8832b06da) (q (ReplayFast.packedGroup 6 0x18ec2338eb49e3b16a42d8828328063c7400c83e926ae21dc1208943171221240118e549e3b4d5c43b824100320d9c495832d109105860b08baa9e33267428189949b0f361c1b54f179b5237946f78cd50e92367a78ad03118b23572770c33506cd0306218842f0182477276ed23d0f764bfc96480cc9b8f2e241f44bbd908a0ccc5de45df8bbe371c17f8f948bbf0b941738e16887b177c21e4eb580361a6c30f4ea186c22e22749c76d1d99396692084569ca34fa446d4e4595662d6a511c0f90692288a713d2db22ba03941a34895912a2f6e5c88bdb06cd31560f780ae957f0cd471348fb9dc2353c7fa8f2b0e92408247cd2af0eda100a472c32f06620e0c2218192910739d46718ff68057220c0158c5491bb38bc75a4883910631523f0c0bf086d10f63f088dd087a2392474ce452771112e474844b157d130648088f9098223ea71fce931c7e39440718ea097173b740cf40bf817e2e2a559c44727e529968218af31d3124ae31a863f08ae39641b34929925224aa531d2f506391b36366855e90971b2c425464f94c629943278ab296bb07b400d47858f0a2d72717ce2f230d3b760f685d69b0f0ed42d88d869dab1a6c35b42eb9cd23d9c1758ffa9da748e48608ed18c36495a767cff315e639ba1c1c193070639f2766c66f068d3aee3ac85370a5a416275ace6f19c63fca757cc5d1aef39cc5798ff49acf35dc6968d4f1a36038c6b34ea39efa3ce482580e3207939768778b4c94d329a451d4ad5829612d2047c08f1cd10c9e193927e81e703cc91346d795aa0b449a186d695ab0e3456a819726863ad272cc7cb1ca9155631a86a50aaa006a446c31d092622344ad4e2f9c5e45fa193c3271d4e0b8c7cf435386a60b4a647c683191d2a060f780af02ee05cc42286ce93fb132c25f8a94921727f450d835b1215245e540835d122d38c60ba835e8d9f05dc0b986ce845b08b411c8ea299eb09148ba4c25937647344ed4c11a55e436c512496b93c22a6c1d1894e90bf3b747d742e187ee1fda16fc2df05f20b846df42df9be60b7c7b945a18b4218c23a5c039006a3352043c0870e950fd61fa8eae8cff19742948c108ba33094452451b8002241a1e1cfe71fda1a5c7f243738dd6146c42f434587023aea1a0cff32016103c80c40b1803202c41b9824506ae209c1a285a70b5a16bc3fb8341058631bc44483e507ae0d0415f8f2d22ea3bdc8928969268a09da1a2c0b106e609144138357252a3bdc1a2819d06820afc161818d032a091408683b501c20f0c14281e10cfe448c6638b93010a4d3a1e1c08304fa2ea452c8b7f268a20c21b9c245192e02c67488245016217648ba896b06e6113c5b685d104ce0f941e18ecb1cb63c5447082871e2d0f0e67a852b078615442b687f10ff61d4c3a384f71cba38c458e8e58878714ac7668e250786204a67aced51cc63f4c78f8fb109ee452c58e45d1848a327a1b9c96b048a02c48ba85d9193e099c67a8ecf0ba234dc7938e5b1e620dca767cf1b28123b422e8c245016245d4748896b193e099c2ec8cf50a5601bc45384130ba24e7c7678f450c662bcc1e48ce90fa6389267acd3f1daa3f7473180cb11c220e24b5caf7016309142fa844f252a3a4403785d9016200fc4198cf5010a44c467380a1255e44bc26a870925ca3b3c7698f631dae3ecc7908371050e25aa769c4191f823c6469b4ecf9e4a3b4c1438f1c99eb33d47f48fc31dae35047908e97162133d667a8ecf1f823c667658f150a4e2c42767ce97081e3f4c7678f1916230a1c0a140b1848a17d41f2844f1d2201bc00080b1050a0a82058d1e50bb2436c5888cf501623f0472d8fb71e133c244094f4582f2470a058c40f1fa63f1c0588e5c9e633eec0658d368e4f1c9c44d41f5899607d2797c2ed1ec13cb6108917504293c9e69b804d1d953c967df8fe31a7a3c947694ed19fba3eec7688d3b1e4b14ac0a14a999476246c1ad8a989e2f3f0469b81431d953c4e4ed89bb2762277a773d257255e4d4a414caed105136f617382ff1b793b1617f8ec4994b3c4c773841919490146088817100a200b2789cfc31fca10347ea4f0d88ca2d32588cfcd1fd23f0c6a080b11cc925a62418481063d228651f897912d225fc45086ef162118ee31a863b0a453c269cd87fa9def027404a8ce69dcf3efc2088fb89dcb06dc27380a0984b309444b4edd9f4e10647d94edb86324a8c18f410f821e0692764c66f04b7021412d8590995f14c465783c89d8b1a545824ec1a20a073a460c8c11f86497c7dd49219d82248275ec01f02ad30de61b89649d7716343434eb982f2029275ac0ed05a53ace3fb83449d6301bc0524eafa3d6148a756c19f0aaa19520abc01d02ae2112755c42126413a6e2a191329d2f14ac2988fe88c6700d401c8cd28c5b03b416b44f98c6613e43164bbf82322efa17ec2fd1f593a063e58bc088b7116c72c4e7d81da0b522cfc59f233939e63e5842e9cef127c625863904951a8627486a105ad2e4e26d8b9309252a864a98a6d07362a82500c51f14020e1a738c69925b90ba61748f669cdb3e441748e9a9c93288472492e294d329a41ca8a9a8fc3112c3f04cbf997e11249ad4cbf997e2352725c2dd1ea12a4e5408a1b15264dec5364a43888e10f45214151804a05440c94e359c963a0471a80e31cf921266c488489cd7) (ReplayFast.packedGroup 6 0x2d8e0e38b628a03071428044f5838213d256dc6cb15b50d561aa916e88ef19f423b4ae381a22b8a18ac1c306290a561d98294989b19f46724b838bca2e0a5e1c1b518992eee0e18bba89af071c26b40638316018a36fc3b50dbd2cae0428bc29513022c544482fa3b62caa2e1c2ed105d17062e085c30e750b1e73c8431058e02fa6e3c45b2632391a6a6c3e90aba0902628cdc704812fde1ec8d4c873b46cc9724391873a0e444a247d18fa22fdc6284ea1802a4c6a1cfc391073e29ba08ac115022200b2739c17b028a052c2344bf797ee1f424c5c67313150b3e07491f91da20b3a733c0010a2924ce263893285a7083c12042d185a60b440789166989300048894bd5946631244e0424b84964c8a289c5130ca24e82592c29f119506960f780af03490836422820c85ef39cc17b902488b7116c17ac2f517aa2c946c64bd585e60bc46cc445b88b62f5473382ff1b150bf617e938b05e60bdc7374e5f90fe0852125c24b10ed26ae9a2899f13563eba17ed38b05fa397a744d0b31f5d092e141824b048d0bd617a82ef05ee37ca73bc88f15da3b9216fc2df2769393ea008e4f1cab501c97f4e4f947a0a7c4854e499bb63f8472f87391f75390607682ce927712fc266893a9c6b0a0c1204c2d858a28041028522818333e40604c1b817e1f2c2194777885e10c402a866a8c3b0f9c047424b90ee0a0c1254497a16200b2082c64b0242041424b424b8496090221ac7771915092e0f780af0032023c29e824b065a0cd4100843508da3ad221acc1b0b65092e04783cd03de02bc29e847f07ce11b421a85b318961ecc37a824a886b2e240f780190b522d4c30e842f086a0154616461d887a3b7207ac0f504061872714c3e30abd361e0f780af16c11f8600c83e10fc2115a6b4d3c70b6529460f780af14a2500a5e3c84b1d692cce5998513178d356e75d87591d1214a4742444b8896111c22488ea9a9b02fc21a4c2d958e30b486e45558d56155261dc3b3187528be254802a92e3193451742a7854e25c44db829f1159343646e8cef83aa0902651cd7b043a3bfa55dc86f186501460ba805081872ea4714405780ae030a551c1f315e60aaa44cc4350ba62de2220c4411131177e2ef8deb20360bb47b54a4d843e08dc686493f835a13ca496c95b2366298a495c237045633ca055c1b101551f4e26d8a628f9335746718cf28c6f1bbc33046178fa620aa292d3570f921c9a27dc37104990bae011819e82af00d401c8ccc811f0a0404740e39e2a4142047c2eb05b2006414182670b26055c30b80930132026c04782410aae14941d2836b01c6305c3978d4d268a24b476785eb1105038e22883e500320dac0718c17279a13ea292c09b0506155c1208019060a120c292872f07d20e1c9a2827716da0f64720452587ca2aea071c307093e1d8c4d2408f82ae185c04d809901260bac141808f1d4207bc05787b31896006406780d117761bd431b8e77041e0c7400f8d69127d023e1758ea10c2e026c00c847102ae120c175830501f207bc05787b31896031416c828304ce10e422880cf01a22db40d18847008e211409b86f5149a08441b086550c2a16cc292808f01c638d41388cf3081a33ba071d0e319c6190c6ab8d5b01c63492047c08f21c6338c6a246a1812a027401646179256055c17582830c2e3a840f780af18961bd431b8e77041e0c7400e801f00aa223c72486a11cb21b5492b463783de02bc19a8e4f0441185e175810f1545055e1758019050616c42d481570482185c0918ca3074a361c1f48f270d4a1aac31b8e551d593c9e17581570506090430b8ca31b0e0fa418e836b00320a0c2de82c100360f6c4234d8785060e9400c83e5019e03446c3863f0639361e04c809301da211c60b93ec99470bac30b828302ae090400c8313060a328c1f291e91b0e212c8954ca380322aee0898aab06d524ae141892a8c2f0a0c495815785d6006414181ef015e3cc455d88dd07d2114406780d116da055c18e80ed108e00647988221063a07bc057836b111a080c1bf86170035055e04d81ef015e006418284710346461442381570906328a55dc2eb157647fc00c8f271e631a94355863716b93c9e0878283063a088497287b0821f07bc057810e95770bac447916315462aec750c8dd07d12aee31f8283063a0884107866b0a260b5c6b49167158e065c72c4aa3a2c6223c0f780af007a2a8c77248dd9d4233e2175c2eb11ba0a0c120809b10ed24ae120887691bb0bac04d828312563c7462587b3124a2aec46e492b85d6027404a80191e4e24ac1f4855d00ba2e244a1801b1e5b2524016846710d924ae8ff85a90b62026c00c8f2d1256026c14188dc9e5b0cb49774f2785d63c760f780af14a304440d242eb85060bac7924a4da5fa165c99b883a85d73c740f780af124a1ecc175802b255e12a41b3893f065a0e1a49fc19703162e4a254c03d277a4c64073838685d7099c1418f1d0f662494175893f0132024c00c81ef015e24941b38333066a1bd41b681ff0046067c25484fb16fa0fa227dc0cf01a213ec553493fa2c62ccc46ec84926ad0bae0f780af007a120c78f931911ba3abc17588830bd6293452884cf127d0bae20982ea9e3f4ef4a0180e501ce2a9a78ecf1d05063c7c792c24106d93c7e2d485b100320d9c3fb832d06da08040ff88470036)))) (q (q (ReplayFast.packedGroup 6 0x2bc0cf88c9095a1242488c53f0606234438a85810b06066405781f317ce05644888cc5070a2c32488c0af12220e1456e8791159d24465f787911681225638484b49113356c5628acb124609a40814843800225823e9c001138109d655b865504e91b7e08b922f12b51b762c08eac8d9b04642dc46bf82320a82334c3b7077240b2311c19b039d169e14d8a1a8a3f2d1c6bd417f87ce0f8c21841198b4e006408c817f0a3e2d74122451f823205fc2d7851e8b4f05fc2d7887682ff169c08c817f1249185e4fe8a8e8b4f169c52f817f10ed183e36586cc8b4f04640bf851f890a023a220c1ef015e1afa0bfc119090a05fa102c20510a105fe0bf844089832524476417f82fe32aa220c119088249140bf80b103de02bc36e8a66888305fc52f8019023218e4444853b10860b64240848908de05fc2d38621016207bc2ae855b07d210e42f8844f22ea449418b8b7f08820afc88a8827194e130456c8999133a4b2442b8986888302c413386df15aa26aa1c2c52b0c2d05fe08c8489070a046429d8369248a05fc28f8c230032121424083670c46110444a81952826446c383444184220d241338019047607fc55e84410e0e183c76780cb1a8a2bcc67546238a760da4922821104ce00643118895032a504c1c5802b050635da311c2110692099c00c823b03fe3abc5328abd07ba1124220460f8c1e188c015451f870a04642f885ef25662dba1c2c17f0232006431c8889070a33bc2ae8292870b05fc1c28cee805329bc50e8a8300522a521c2c5a702320c44227912500320c1c1c2846f09022b5414084270dbd0e1600c81190c7222240bf85f103da19a40f785a70622113c892843906c20c1c16c82110c42099c2c9848508de1204272838527ea1c1c3e98eae870b0e142d68eae870b2a3455087c312424b240fa8a6082ff0464244817f06d90bde6a8821d1dc505fe08c830702fe0bdc140842685ef0bdc0bf8119060e006431c829311121574240836b28264a2a17bc17f0232169c00c844f224a18e44448307062211bc240836b28262b5436f928a82ff0464183817f05ee308c140838885ef05fc08c830727ea1c1c26d81b706d600642f881190a76169c2f78a790fee0c1c1d986dd089e1db49fa8a2106220b64133848508de0f947578c6f177a0e147518ce31c7d05fe0bf81190622046413380190c722224149855d07ae155c1f1851e852712141f4417f82320c1c188836b0b4e046431c80190bde14ec2f88a790d0e113c89282d904ce11bc24084b5181a269417b829302fd1f4e1408ea315e638fa08cc1190b5e092a35fce7706723b92274c1ef015e17c42f78cf309d105fe2e6817e85270a6c4eb8a16830f061c92e41198526092c08c85a711a245d2046c4b7161212cc0468b9d080116b64eb86be879b22944cc81b309da1f6c117c7cd258104661498119063e0f34117934706d508be3e983cd0526046418e831f0496169c2d6826700320dac3fb822105862f442ab8c6f11124d141f183d7045d1f4e1e6829302320c7418f824b0b4e16b400c836b0fee088416182c118de22241ed86a0879b0a4c08c831d049633bc9a081ef015e1f4c23f83cd07c60f9c2368e77184633bc9a082d90b4e05645a6911f0eee28541088cbf122128565518a15151f13145474aa389962852488d0871c22420474c908b0a5207e23e9c29302324d04677831d04962444628844f154630443e94aa383de02bc2f885ef22c613a2488c29319de07bc0579341063a092c2d680191222360c4448843040635342ad8aed0be2113c88a86cf14c524469a08cef12b6135462886df83de02bc2d385f10bde2adc444868703d9147e9a2822e8233121c1498267022e046414091c301021b7c1d983870a3e39da36fc4832386020423890ab096a01fc44781b713561b7c1b583b51222155c9a289291d5d1b7e10886df154615024d5c24716fe26ac9a28ab913ae3aba52bc4cb09a224f233ec19f0abe19f2149ca570496099c1b683571ace33f414182812806116c724847f079a2cdc61182930141392694c8e4899fb092c6b38a5706da0f9c05881ef015e0a0c78f8cfc9acf295c1b6824b1ace0a0c533848719f9359e52b836d04960f9c058828316fe3c7422d897695d32ba44bb4cfd88b62dfc4bb4a5794ae0f346558367076a33f414188bb1dc9110654687271186110446d88d513ae167267eca57090e32ac1b38283048242b410081ff1d11295e1418a56912f225c46c928511b52f461da85f10bde0f9467e4a579ace092c2d385ad04ce0064123824106ce42b43fb820103fe21244448e890502295c24984630c3228ec1c4893b00563aba52bc4db17a2295a744c0190496222455ec09d012a3cb2558c4cb097e2af49488ab09acf0a0c528ca51048133ce10084d698bb33546f782311b190bde62e8d671242019c2e6422f914e3b3a116c22d1af608bc67942ef9d120bdc17982ef1d4d2e0e1eb8d90966f0d5c01582271355299e1f48cf9016125764ac895c929b253c25f894c9297252c1c98a668fb31f642968b36892f0b2424b4b5d8c6a1a943558b5c8bab41846b78e990baa421a544c21d170523fe47f8cc080c706640314617806a185a0e2c1c51511002610f80089d6b494422d4c8da1b63b9a16dc08b05b52b461398ad0873f0e7c6464ce589aa3c32529c19714a5) (q (ReplayFast.packedGroup 6 0x240a0e8c03f03d500be081810d22f2040c002802f06da4a54086821106ce0f9422784390bb20d2400c8095013a19bc0e8849303a64b7c1a3823b03fe08042a38889157a25242918c8b1995074e0a58ce5005a2de443741d189aa12f4540824104fa495c014c06114d2332c91181b100522a4c03d83951515018666581d11452289c46a8a871102285c43e891b00c229f20e8c3f909da00a42b58a92805f040c0869179020600141b6810d06ce0ed446483e504ce113c2ec81d3092600bc04291310962096a017c10304ce00141b68367076a176422783e5119204340e982eb252a08440178707236600ac418402f892629ec8b183e504ce0064418802b27ea42c41c48469014209f412c850d0d8200bc6ad91d103a20eac82842eba52a043417541d3911e0ed400c846b03a60214255825b814200fc5de824083a7136c24c8211143e12ec015802f007e356c120832d1092220c12d81d31ff618147b340618762172403041fb87f2246a002c00502a7040c2fa412993a6276c5d689de800b00146038129063a0f341b0844f08720014081834903f609040f780a519822bb42728001064a054a272d0db14a62dac4964325863a0ac444684bd120e27340d789e109da1f7c3ba83251395110696489ca879b0014150428fa38a0a3a094c303000a040c00c80e103f6043401f8b9b198220cc051808505420d8411d812906be1e841dfc0011062277c27284bf098a27ca195c9df065626fc4de88851371061e45a8ff6800b040c002810d03f64a54011819f0dca061a1bec3b9107d096e1d583c90f261e543dc87f3102639345b48e8c83a317640e891d10756072c3a1873f100e1fcc40990371eea2a944f741d18bb211ac26d861f0932148c2a4856d0fe21fe43fd87b90f361d1c1e481d12659061e0818005021a45e42fa844f03f633bc0ea836104ce0a1440b825b14ee092486d892d08d6061c0bb8173108a2bb45404187897a0ac408185f507ca10e40868361042217641a4844122c6136c50f8be7005e0b5c24c81370bfa356c16c81871106074c1d583cd19d5074e7348ff11fde3fe42a781d2830f2a3416c8aa112421f0c2e680ab077e29843ef87db0fba20743be87ab030e15f43eb865f06fa29520c3c1870d0915f61e6841f0d2a413c81b88570f450f361d5882b0f2a1fcc4098e7b1d1d096e40b8a770639085e80a908b21123e3c5688f4a800b040c2fa83e5089e04348bc85f5087200640028285102e436c53b831d042e155c1b5934705820cbc4d2809d005a017c0cb818f269e28ac25e83cc800b17d4187800504b6124c22c843911ee3c644cc44e589ca41547be905315a23ce2272c57d1246139484b457d8afa13947cd909515a23d522bec64311da2b446be44e5870a3c042078ef484b70c0c18781e103c607ec00c846b04b60dac19987d0800b0c0c18781e103c613940869179252a0064002825b05720dac60f8e93282616b215ccca3046e087c683425b821a4a5423588690c3e157c1b58c1f0a46096c60b400586060c3c0f0810d03f64a5413382d90bb20dac1908333110e17f428c861f08d6118c1fe88311dca09f445c815911be225c15c800507921e644038599176215ec2be907e8b33244431882370b3225d2443c33306420c0c18781e1021a07ec2ec888709260c0c18781e104ce0b6446890db1dca44940ac8575115e237c15c48af915e358c11b9058915f258411b8f7f115e3fda4b0cd611a4a35144adcad11a290ae615c8923046e425c20c909a9247361420c8d7e8573244411b803507921e4c3cb87691002248c3028791057237bc1b88db692473dbc3948fa0922323b43c88cdf0832336a476cd31083234b2468c8311dca09f40ac91b908d2035445c88df112d22e60f88237116b41647bf88af9e762b4482b41f19ac207c46ab48979c7a4dc4449c419081e3822443c46b0fa30064772817702e6139c42288ec8dfb00044f246c18d8221221afc0a502ee0d7a081c1030d0f046499143f98366221a14ac8490fa509d655487d0820709d435f81030de634e414a8241231e0fa42f78a7506cd0a5613a81030de634e42d581192192004c14a85ef270d0a5635f81030de609d42d5801904760a542d28a7906cd09d635f836102061bcc69c85ab0232006431f83f90482463c1f485ef04ea1adc31f83610cf6301c4ad427583de02bc24186a903da09d21fcc6bf02061bcc31f85ab0232006411d82950d6e136405242958da61b5437e8c2282a722bc45c89611125040e35f81530be20fa436886cb02321d7414a924506ce1a1c12088bb215a1f4c25680011586248c0818d890826032c1fc46878eba4bec29f823b0b76140486485830026005c1ef93ef032e06741a391eb05a90fe644b88b4852b1afc1b081530be2314408c92fb0d7e23440ed83e9052a0fe4051429599820f7a0a9c1190eba006414a939102a50a5635f81191a720f9414a8315048207bc0578c0706ce12be45d84ad814a00f471843158a7e4bda14ac5d9052a1d74922821100020c5412090ad1112270218ac53f22a50a5614a92fb0eba0d8432a85ef095a09040f780af0c2a067c18a8493125a12bc1fe44ad91a2160430a844303222aba14ac48125f61d741b086550bde244412081ef015e18540cf84ad09aa1a1c0bb829492c34b2445a44ada5f61d7432a85ef03de) (ReplayFast.packedGroup 6 0x415c2c28e86852f0a5c0e9c02903a50a5e01482850132034412081c306ce42b445d81ff10922a9c423814f18760ddc1f282851b2e125466541df920e2794220896a83a70904856829480d725744ac81d2809711440b4402980de070401f80290b260a0c95e853f06c20c0c14b806b0e5e44f4025916103be088c1e38d17189a01bc00082db0251012e037804b17f9077e8b0822323d21cbc0378d1711fe44b20a6d0171fe63b7c1c28d4a80d70a0c01f83e700d504a6000871101be107c09487a881bf13341e6406b80de126c2dc80d107ea1ec426c8e72805300fc11d81c1029a0754181806b0e5e47a401480df17fa122c23980f71385037e0b2872f056a2e14111800100de0b6c2cc89e30bca388c4dd40298e5e47a40148bfd091631944e140298e5e0ad40b2800100de029c042939f05b635942cc89e324e20e14014406b829a0c0c0ea8361007e08ec108834907ce0b642ef816501a2033c037806b0d762ff424986f50296037a035c1590a36059400080d1019e10e403784d909aa2dac37a811d01be0f944f0806f018a4cdc40c91df00d6002c0ef934880d700c4085871b0e1e01ac3b9804d009e219c71e8ee88bbf03441fac0a70cee2dd20fbc5e51af5053611d8211029a07dc01f90c90a1614249ca91e90e5e07040378001195227041fa85fd036a02445fe848b11e600b426c82db1e0e1ad42ef45fd8002270413a871122ce0e4c4e943f58a3647a439780c51e2e1c5c08080470e220fa40da90f083ef0534397823b0382084404d81d904fa07dc2fe83f5005619f21fac38d0da61b2436a8e2907e919f60a6920d03b208440e0823b013609f40fb85fd04ce1cbc23f806f018a11b41f18bf30dea008c58b92330cf917f6397874b005617f23a5d2af26c60e1c26d870b94f6124a2fec0c50bfa48343a588df0ecd1ad6164836683ef1aec23f86bb09a61aec13e872f22ce1a8c11d8093013647a4108806f1112237c45a93f327fe4a3445c80bd0866321c35a83670d960c841a390f703ee17ac2f38af91e0507de0148385009a423c8468b97210607dc385875091734fcc898921500520e14538908c916b0844062920d0e961d9e1e4879d0c331d9c157414d807e08ec0e080cf01a2053430c93952192142c925850d000222d413a8f07084e479c22f48b58002270428d850b018a3c5c0808711012222d45fe90b7106122d65b588af8cde0d9a388c001126118661f380cf04fa026c0a680d10e2200ac957809b09b6124c5c992df0c320e22388c27d0136053411d8711018a23ec4eb890d129d1c460a6803f0382024c06880cf06ce1c443f2c8470ad70f94437414d807e08ec35d84d9029a4e543f580a70106459c3f24391872215ac5ea47e5818a000428d89c10ad6000478b810112610536049823b007e07040a687e506cd053613e80930d460344067803f047607048b39185029a2b6c1b383e515751f9635d84d909a60344067866f15c6007c3d187e4915b39f41a3434588c20d140cf47739de201aa37dc3b9009e1bea029c28700a61dca170c2e1171909e624d8d1704f104a63e68128912f4a2c1ef488da5c226d437889b0911301bc062927127e617f2071c0e31d05163682885e520a5110e04584430b1a2b02443d0871ade41841598e98910b2f3c89d48838386017401641cd882e0732440d3ed0fc921f68328d731d3a0acc84648699cde405c6a582b31ffd219e46f85270a5e4162116c22d184d20fe17690288fcb4ecc61947d1a5fa20ec2cb47c3a5fa165c25591a08f471b2c369930923f91e8617d8ce28efb237c38190590a5e415a381c5270e051c5e2fe871704e22bac29890268e2f33fc6a88d131aa6154455645fd8bfa3fe2381c52920b51b065688d2e8c87190c6ff46b39b02087478142c58ec60b1232fc6d12435190e17f905a8c3f1aec8c284d315c517f67fb8d451db22a2479145ad84de09ec79e42e985d239a222cca5708b116668478f4d211a3e4456890168afb342c6ca8e6a8ad7274c1c9893085530074154451f8d961b4c8fe848f0d69139629a870287230e445ea44c78a6e4422257c92b0a3d12ae2cb84cd25f911664a084cd149d10ee5218e2a879b24cc4f641fb927607ea1dfc5b91a2e3b52162c2c50a450c962b4829d14250bae00c8b7722ce4864625852285b71f9421d89f084b7064c07682da83f724f42638a4883a7131c55a4153899a2532046c1fb035e2352021c387032e06543b181e3140230b402f402f9156166c4564029a2023bea002c02f0206120c00286f3021a1aca002c1030bea00a401780430e2e00141b3832f095900a60818153021a00bc02180e9089e10e4238848301f20014856824125b6397413e913124ae040c1a48831005229a45aa8ab12445010e0a9802f08e2120c00281d306ce010c1da84ae8087040c00c91f10476010c285810d011a31fc130911f077d074e1f2802f08e200140818019021a4a5430f933f10ce0d9c52881d70476157c1a38ec90a45054e002836c80c32ba4461402f82a600141b3802f089e040c086929503a6029403086f32505018621c9131173602941b680610926504c53d8469068e08ec36087d280c3330405283b5069212f40b986cf065e44f4030839f1995074e081810d000a0d9c1b6802f0872029426a84932372116404280a3007e090419688490002))) (q (ReplayFast.packedGroup 6 0x140426b838e84d308ec1b6422d90d220f43e287a90ee61d9c133809b012a21c426c91fd0cbe32942008421085208b42a181d104d23f0469b8fb70a9e0f4c86c8c0884d3084474b84191fc634f47e585e504d108b644284191fc634f41168e61279e3f2a442cfc11a6e3edc0b08e5a90d31d9c3b987c510d221c626c834a90d31f143b9809b1a821d9c7e18fe9046e3a5c434826907ca3f32303c607102521a601a85d908ae10841f28fcd17c20f4a200c4570576100241ec773269520666de93c11bc51f163d487c5217d1f2651991bb14711f163d4877300320ed426c934b23fa0d5c77b82010c760aec04d8e4e8f87026c36747b1816221da3d4c4d90ee64c7a3d2ce5f03551d9e3b38773813604623b3c48526951a8e3518b7a87db22844be83ed12f1198e331925485af00b40ff82d68e97226489243c18d960f02137c26f10611c5e2998ec08e1f075441346dfa6e21ad64498dfb082237da2d6cdc5081e3702137d1d10b5a1e94137827b081a3d1a2e0c36710de0db2212c6db0dc22d4c5e2932487e30374018854f0df21ee42e0873b07a62c9c1f880b508491ace014867d98aa0902335c6d10db21ada1a9c8e506a5187618d831d08b200a48ba4609877a2cb203dc06f0009019e22f88ac80cb048403386eb036213cc3ef87c525262074281864b22721f5c339860900f6019429488c480cf019c1ae9366828f181406d8146894b160c25245fd82f23c7a031c0cf00c62a9a2a9c57b04a5014e2a980528bbf411c2cfd0390822410a2ccc419283916162b0862a8ab301bc45245219c5a4d5a28fc2ed21fd12ae03781028917116461190b888cf16bc047432b8002277c4ed832b097e131454d445987ce040a055c6ef015511062cf8c368857010c1fac02918cd010e04d802900de010c0be439d931a26844b7937b13510c9621586b285ef0bdc11b821f19fd010e00c802906d6010c1f2839c808700a41b580930032026460b834907ca0c7413e8aa7026e026422880190872010c546806f09564bf43e184ed0fb61ebc3e683f50d76134c9608a93064a286453f93b115210fd6546806f134a4ee41928aa0873b0b041968aaa860b120c35d42e1833e0cd45b040e386ce2e341a3402981c600a4037830505c24af41ce8a31054606d48f4824111e642b42458e2f0fa50e7607182e1257a0c1400c8029007a01bc04d8441011e09045f29319091a11ec0e2855d041e2f1c37a8abe85c30c14071801900520b8451882a3012247a447f811485c30c140718029007a026c5f29319038a0e7411d81d904fa071401e931917ca47a400c80c506ce389c44b851f05c228bc26d870707c623ea1cec72f04820a142ae85211b2e20f2182c0e3003200a401e80cf01a23c7c0318193012222ba071c02901c60c3c1b0848718a10b160898883038b121c1f440e380520c3c071824101a20d8403781c50546345c24841c5819e03440d18305003201bc04d88470882023c14080590406123423d82c5178e35a457140e38052033c068830f060a0d8412080e3054621142a040e38482033c06881a305b2006401e8211018a099c049809b108e0a144418047108a080c6cb8135038a121c4428471090612cc35d870701c609c613887c885d71c44080851a85a745ac9fa84da83bf00044f041d38b6e160c740402983be0d9c0e980290482026c0ef832d0529074e16981df03a50b4e01482d303be0a5c12081c30e5e0d9c85681ff0402211c43684670036271435d42d383be00a412090ad03be0a5c014806f05d621242dc806f011e110492781e908fe088c16942eb83be0a5c01482eb052a006414282410e5e14846cb81ff0446211c436918f08da0fa2169c45905a50bae0ef836685a701bc062843b07c6221a0efc06f06c20fd40ef82d3036a026c26c93c3245e1aec24d82d685a700a414b81df05a60bac1b0806f04820e7468b8b98873b1cbc091806f011e11b41f1847f27c6437416c806f242a0314443839d02c625321cecd931c06384c1598cd885a7077c1b0829700520e742ac806f1a2e496c169455982460b6403780c5011e0f8c43493e324290e760ef829700520bae35d83610739077e1fa829700520bac037836105b20314120872f23d207bc46e88ff0cd64f8c00082db10d2077c0da8a2b073b11fc62842eb86c201bc6778d0d0e5e0e7414087b31896110410782eb18e90e760498cef01360b6403782850ab20e7447483f300de1bd4474838103da008c23093e30caa2e2a1cec72f018a008c9f190db14b2221c383839d112915660628869092a008c9f1449580de48520efc00103bd122e00082da888314f404743f580520c721e6c47f07d10a5e014844126520fd422083cd052e00a403782410936345c4ec444187ea00a442483cd0fa50fd6014824107ea0c741b083cd052e01bc24d8d17041e004c00e801f249a46348f082d687eb0f3471d8296879b0a5c1bbc06f0c390ad61968352852f0f941e682970052090428d8029063a0d84108845101a2033c1f38d5b056a016492d8b6b0dbd0ad621c800105b201bc062820f15da144455391250ab207b43728441056a0fd41d583768883273c4fa80ab13e10fd615a85e507563a521e6c29706c2034406780290482070c142831d01da096c02c884686ef3aa4747887119ed0ad615a85e52066357c8c48e84856b) (q (ReplayFast.packedGroup 6 0xddc09d401b827604a4037826d005245d40cc808f0b622d4c00c836b07c6121c1b682210b7a1f3c307801a833309b41fa813b82522d4c0378199027609b439791e903a6091c5bf8d1711fe0a8c479939f036a029c01e8270854704a403780c516da06ac1ef915f05fa07144438bfd1251074e09d819902521cbc29f9133048a4af40ed91e904da212c00c806f1a2e126c47f85b70d36074c10790df0b0612e442892530122000428d871105b6037c6498fda8277066400c812900de10e422880cf01a2345c24d8b6d050214fc95e917503b632641df869b048a478437286d105460c6c09d81de854703b431682d70672139a09dc00101f20a8c08b915f0e2220ec09d813913a90a061238c6684e30c7c22d8842833304a42c9806f018a16a43b9828101260a0c1238b7f056610e42288a8d111a44941388199058a3c7c1a742c5826e2dfc446831f01f21f42138c2670032459c8af892905de0e7448f84f1063e1f745df87ab008e107c1e3875904e10ace1418b7f048e04a4140809901261dcc2d885a9003201bc39791e922ce0dfc00d82c5056644940d5915f05fa247a162c019063e0b147598eda86ff2d4c0378b51158e088c0d582fd123e24a433388271fb50ace05e8b8284f314d4318412982520acc13c837f079a32ac67c437f80321aa4357812903da09e400d85b10b520acc037845106fe091c0f68c6d268613f21bfc28304f31abc159812903de02bc35481ed00de120c23093a304f2135c18d92bd06360dfa230c53f25020dfe22d87d283a701bc0e942b3825207bc057802903de02bc159837f06d90ace19a836a82530acc23084d909a612f42fe824504222a342c980c5069200a41da8191076602bc136925b0bda06ec21c87bd04824af443c80730002077c388851b025213b44e687df22421c9401c80fb24c61bec1c28c768bfb319c159c461079a38d48ba8e350c3e16c42d484611412006403780c5012602646878827056617f41a742b3876630046098ae116b23ad4159461f80de11fc047446188c20914230861f090611841e784d900de0d5c5468e9122ea116c51f897b11e225fc4c081210c96111c908461fa2ea25a2230c06f06a6048c23092eb06fe0f8c241808f04f20cc4644831c88c300a40c881a124590d4e1b692b30051097e2308352810f006412f8087141a20a488b45e7941a459a2ddc91506ba29b2289c2c30a25021e33b808689ef139c041832f1da511de5d2823504663542222c0110d6e16ea008c58100210d3e22d898284330004114910883cf2cf440983d3255a111463c410f821e395c0f38ec7069e3e547d182190aa234cc0198001182a2bba1bcc001019644221a7c10f1cae079c763834f1f063e8c69982138aa213dc39f87f30e7a433429c821300024c5c6028838869f079c763810f1cae084c0008fa31a660f842968551006601347c3883906f20a7c0cd41e79f460d3c2f28fa503ce0a7c0628001023226ea1a7c10f1cae3e8c1a786751f050d3e7d18001021e395c1a78d3303360f847c3434f83ce3e540658d3283cf043c72b8fa30002079c6998c5919f23e1a0f3cd33021e395c0008fa303ce3e0c5fa8c59048e3e1c01481031f4a10541f28f9483cf34cc0878e571f46000462c87a8833714b41188f08830314b40cd931c821f0d3c7b9810f03ce3d9400089c105e2374496591f11f463e9428585e513c604340c08c7f1e0d0d3e7d18477069e3e0a23bc10f257a3e942f28c8103ce3d940878f73257a3e9451e82f11ba212347cf86bb0d322a7a1a7c10f257a079c7b28f7304fa00fc1a79295021a45e41c4802b012a2f7c85f434f821e4af47d285e503ce3d9451e82f10f8a3742087c34f1f4a043c037847703aa20f223bc10f00de0d3c7d281e71eca11dc32f8fa288ef043c2f380cf01a2079c7b28d33046611dc037834f1f4a07045fa809b04fa0c6c0d1899b108e166c02c861f133d179e0f38f65021e34cc119806f069e3e947ca85e7133511de23b810f00de0d3c7d2883d8002278c2f28fa288ef3b1c0f38f6503aa09f441e8f10821f079c7b2847703aa09f4788810f1d8e20f610d8c42821f0d3c23b8f7303ce3d9418d81d5021e34cc11991c30eda21dc07093448cbf08d4280447783ce0c6c01f834f1f4a028c75c80851f3e10447c5434f83ce0a0c18d834f00de301a1a7c2832646079c18d82830a7e07047d1800113c617ac7ca80d10b6e0a8c68b85831f1611dc2f690e483cf0d3c0f39174895701bc08c41e783ce0d3c6998bf50052075422c8f950002032c45841e7869e2fd40f39159272a00a408c41e7869e2fd40f380290205079e0f383d58956023a1a7c65f1a663e947d1852707aa3e941a7865f0f8b2fd420a84191f2a17f47cf434f8cbe34cc7d28fa30a4e0d3c1eacf8312e64e54763827d0bca2c44788434f9ba2197c6998fa517ea0f54037802922aa026c11b85e5069d0f567d285311a66197c1ea823b1d8e17940a18833050e3c421eac03f03a2142c20c840f1f3e3e2c04283d5223d197e7d18d33061e37440188fa50a4e197c7c183e71f2a15c43d4c3e31f0d197e7d28d33046e00fc18781c117ea105420c840f1f2a3e7c7c580850cbe075421580a102e605dc60b819309aa022232fc0a300de00a4280c001170110a663382a08743249c1d0897688032934566438f91ce) (ReplayFast.packedGroup 6 0x17ac70b83c5018a32b221fc3ed1b3208ac70f441f811605f45a48029055a040a1f6c2ad01162d241f6808f22ea00a499143ed850614fc01f92bd22ea09141568e0101162d2468b85b70b064c8c7078407081a385c70d80d11c6e1fac248833b0c390f1670f82c598b20b121e1c283059f006c2dc42ad99c20b3c06582ac859f387c1678e21078608dc2f2852710260c9e30c87fa859f0c9c16783c387c6381a193c04101160314065811923162e6c70b81650fc10b3e000808b18b2366414185b90036241445b42ad87ce385a045c2ad1c1e022c71082cf081e3802167c08b19010ab61568d99007e00040458e2119c201bc2ec80851c3e17d411b8527106602846dd8df30af60b3c1f0844f1c0e0ffc40984d50fea39c470d42cf811638842fa8e1f0a4e338411b85d91c0200d41f286071c0d0ab61568e010002022c67085d91c3e17d40cd83e11c0d0ab60458e21082a385c70f8001059e3382045c08b19c208dc70f408b811609fe2558c9e811701bc08c8e1f0002338403785d901163664123819b1c0e0f8c081408b81160594670806f169200fc29f918b04fe383c0658e170be202945cd83e71c02103470d8d3915022c6438a408b99c201bc1208245011611640658e1684ff000403788b0811701bc000889f0a7e387c67085d91b4609140268551055a0a1c6dd827f23c60054045848b21910c3601d852d000208ac31143098a5608dc9b483d2859f17640cd82c587ca381a15bc5510fb108fe368823e84df07bc057888f00aa01645b5423f8dc217e2002c3c300de16bc05284d90b56169437980050b9e09ba002c6f3000a0f9c2fc40058b5e01bc00280a509b22e6c2d585a50de6006426e81030a460adc23484930d4a18fc0f692bd047d0ade379867903da02c206fc0df126109be00c863b0889001600280a482eb2d5410b400582ea05bc0b8803d014602142418cc3022e00142448487034a0adc9a5826f09ee0e1c1a78276856f33040ba816f02e212b40ce8541000a122424381a50496040c45d8a66800b1224243848308e2069400c816f007a462c162801d010601fc0408c6107ca02940ba8117000a139c2a0826f049602c4227833911762dfc72383ec800b045c0ba807f034a00640b78103000a13dc2a382b708ad09be652826f22250b1601e80a2856f26bc21b41a580a2029408b81a4841b14240ee820a834b20cc0c2c18500a24bcc9ca80052645061602892f3272a4af48f8850d030a05e48aa8245041a31240d2420d82de05c40ba8845007a109c162925716c60ce403f8382834b1aec0008f0710bd061602880a481c71d8c61683c480a301440c2809502ea05c40d280e3050605bc01e929517be0adc08b915903a202c4284820c856f06940c28f1d04890616a0181d5034a038c14180f9238642ac447876d00fe02040c28cf923ba17d408680e10be610dc21c86e5151a0adc55c85d113ae13c43ee9129059e4d140b68926859f245c05682330d090ade5f3934f134a1c1c39b41a585064a5418780e3003200f4a0180951e3a068e766836681c70a0c071810d01d20c2413e915d24ae0c346408004830b121c05840e381d20c24243915d034a02c2028c0e3034621dc1a480e903aa4d5c13e8283003205bc01e80f90912120c23887bb22ba4d2c72e8095059e04540288e5110de4bfc05f93130dce189c94e81af0309068e07180e910ee07549ab828322ba08b40bc91231caa1aec1ce8e50822325449f8889a81c7120c43b81d5050600640b7803d064e05c40ba809501c6068c0c9802d09124d2c0938e510a420d9c1ce40e384fa02540b8887703aa0764141803d056e08ec088819d08e2006405f870901c50ade43b81d526ae0a0c1168e5109120ada193c87703aa500a15bce55073905be241816e85570c8c15b416f82de10fc12183c309121b6436886b7083e0c9c65e8c2f055603149f4937309724c8a155c489083e05bc21f8243055607cc29c846089731a5418c808f1971118619380af21f62bfa20fc6d109121b6435b83c305ce107c0ef8a9b013613444a7441f887e0f0c0b786d109121b6435b82e70002090c26584cd12aa026c08b841f138d0b9e91e84cb1ca105be21f82430786122436c86d10d6e05bc43b9323247a39440ea9357099632f45f582e7185d05be953843f04860f0c24480af03de0314230816f06920914597416f83e602bc0b78bef176a1d2456e416f83e61b6436886b702de12e434b869918323324187808f259505be0b780ae897312e45e98bb705ce0c3c52044b9815e0ecc1438371141d118621f81f3015e4a9c5e48287018a32d48cd8afe887f10fc1e1887707ce09b221fc3cd076a0d9c187867c883f0ecc1cf8784879b481405743c38dc21b442fc85f300de02bc0f7845907ce02c21dfc7f10ff21d4c3898253000601b21cec3c31f6a3ebc3498fb284cb32741324399846e204a1bfc0991d990dde2109124869f0e7c52086891e0e0e6451943158082462a17ec8b3087e11244f4418591ae234c0c288ce85df12fc26289b2858b0524167838685670acc6748e631cb62c0471242b391c22bcc69b88391d950a8e014836c84e304ec633422187ce124a0cccab9088e369a09dc029048d006e00c812900de04ec00d8199044214fc18a9175077e1b4414b4221833204ec3598c6683a70f9444041998036))))) (q (q (q (ReplayFast.packedGroup 6 0x13762a583ac88cb07544974463a042425c34a909488b32f744119220881714bc29a8ff887c328744cf829b11b50ca629a80db0c0a303a04fc283013e040c0378329062216e48ba802909b219aa1e1c4e510e909b6136802886530a0c18880a5059f01bc167428d80de16da054c5290785011e1878047051a337c1948dff006a38740548e1506220ab4294928d019615c43bd8e051b4208ec67c4329808e0c3c14680a91c2a337c70e85f5046e4a34065847f061e011c5a28df106220ab470c86bb0d2e23ac01489b681530f9c21c830f008e0a3466f8e1d1be20c0c6e78311055a0d24054826703aa09f46dc823706e20ca470684711322196c4c6898b11e90ca66dc8371055a14a430283290a9e0f9470240a9861e011c1468cdf1bfe3874054823b070a3682054c28d06220c3c0238b45085600fc8c58cdf1c3a02a4284840b1b421bfc1f0440b870a37fa1f0c35f0dbd0f0e34b8300851b45d4188830f013e040c062802915ee02bc0f98b1b16821d24567409f8622027c03783c2813f45d40ed81d50a7e0c0c18881c108b2092c57b918b013e00141468b9b01021d7497d8c1b189a000463e832a84c309f42da404786220c3c156840b0d2a000418182d9008e1194130854508e611841f084631b8a37242bc860309f90986023803f06220c3c156840b0d2a0004297830305b203ec2d681bf0c0a137413e808310664b4423080a700de00a4285815904c20dbc92483a912ce21844fb87870b2a158a26ec6050d2a14bc16c84dd1bee36ac799837109620ca43fe880f0b0a1ca226ec2d9081e36bc2bd84b10ffa179439444b18ea61da4302894688cb0c44023830f055a102c000830305b21ad42a2846107c2118c6e284111b95118e34a860515a213f42bc8dae88c309f441992d1005244d21f0c5e51b6e2b446e6404788160c4418782ad060613dc02383e115a236da1f0c30f06063734023c30309ee0c4418782ad08161a5400082d90bca011c6d2857b0e5213f440286030f3637242368cd110563702023c085007e1a5429781c10c0a2b4431884fd101e15d437c87b9223e449424c8b691b66129c258846308ca36d40168419082e011c6d58db10a8a0f845028afb1b59102e0008311061e0ab418182d91b7e18142058de91bde11846f284dd0bca13f4349852188fe37b227ec52f160e18c227cc09f0052453a27bc27d0b1e370c130446199aa36fc30281bf08c213762ba857b223e36a49fa827d04c1118623084151bd511861db852f046e17941f28de70a9e487c26e440b861e11841f3840b1bd511862078de4860318c48cc882a852f35141398d1484f7337c6988d850f223582138c7e3127d061e291869b0c2a1ae2083c02b03aa4d1207dc4fd081e0fe407d8187052d03ee27e840f07f2316c62b80fb0af211846fe83011abe09c40ac8ff704f6440c34a87450e861d0438f88071002041c41a84f90e5204bc30085ff0dda17743f4881b0cc909c627e840f01f60fe431081f3039213dc13880a489ef13f420783f908c237f407d8267101a1d0c4038297060214cc235904d09ee475c24c930c88c3120c14b43f988fe0a5a1ddc0a1102e029214bc4fd0816103c208829681f713f4205840f082203ec14bd08707ce414207dc4fd081e11fc7428069090637f2034c4fd081e102c8228ff700d203ec7e082f110663cec1398d5f025e08cc23040fb9abe3fdc07d82ff030f120482c40fb806220cc01f859301f6084410e8b291dda0a5c137815922c6061c1818b3281f73fdc4198f3b04e601f42bc859301f6056424082979fee41641fc86950a5903f618190f681f720cc79d803f111e0f9481980531dda08ec1b28207065a061a034c40f081641147fb803f077603146af8031052e09f4049809b1e7606f403e85210a820d941888b291dda08440268b1d050e1d6c389870500d203ec07e89348a8300047fb8fc1025e08cc17884608a43357c01880cf01a200fc0e0846b20b23cec0de8ff703e6164c826818701ba1d44076880f261600b214bcd5f00623fdc14b81590a4241641fc869505fe14b6582846b209914860008e9b260a084416c83111f8204bc23042979abe00fc2c980a70106146c09782971f820c4498242979abe03e40f9812f030e3f04181829722a913f627e903f083241dc2418e0b0a6200e41e48799100e41dc240846b20fa41d43a8900e89fb13f41f3906e89fb394c20b847f20ed13de180852f0c06439c3e087b90e8e203c2d0880c89eb00642f341298d6204a226ec52b1025122e20a85988043008424544c583862d721c1c6d9070512fe295870287f3164c433408d87f20232135c05504d512e61dd866886d30da45ed44ad83b613d221ac683086905461da815089231b6c56d42c7838e0b1a245c01317ed11c63b188f88707186c1c1446982de3c7a230c90f120e075447b44458d6237b221fc4150826101c83c436380520d8a1d0c3a1133d107e31f801a84471f2c11143ed8afe175a1e2cea116c50bd62f393f2855b022c15642c5865a365a156ce17058a388415684151c01022e67083e51c0e387c1628e21055a380404580350bca4cc47558308858b0bd470b8e1f078a0fb46cc8001023203141628ce085eb387c04582ad078a023c6f183ed087e17ac17a831f048e26021e2ce1f083e10fc1f68d990002022c670824712ca) (ReplayFast.packedGroup 6 0x11c01883e7205215c480d40078006027c023800700ea409c018852907ce0f8c80c8571200d01d604f800700161814023800305b23fe42059027060220ac3c88b2121c21b9c3c9812d0ed249f428f4007800e056403a80a908fe0f8c059809f0622002c3028047000600c418182d90266483405a8f29042e15ec27240b58a5e105c2b890028167405c20b902081530f9c03ac00702b214bc00586050006011c16c80491fee02cc05480751fe6011c00180310ac502a62bd80a8809300c420c8049186211742358c2a816704cc79140758a5e00c4271804900ea3fda024c52f0c0a00c41e187d521c21a3c345879300921e5203acfef0ae23fca003c2d90622011c04f800b000600c4003857b016a02cc03a852f0c0a0f8c7fb8ff30bc6011c00180310016036c16c914902160c8438d85470fe63b64634920a816714bc30280db037e0fa423f814702161a4c2318719023e02cc801411f87720ef48018473200102d61f3852f000e15ec03a800b0c0a02a67fb8003001606fc11b85e507ca0df47f7407580161e4402340078016011c3c8852f008e000c018800b01b60b640a3810b0d261c643b4851f06de001c034847f1e55001e0348f228007002c04f80470622000c6c28d53000e01d468f83710a3e1dbc3cd87d508fe358203ac09f00060c0c188830f015201d413d40a982b204ca03ac47f000f027c0018d53062236140238303061e35f40b1869704f61514230809f06223614023830305b2001c2948d808007002c023830306220b640018d550c0a01d46a78837101e1da428f836f00d2344c2bd852d0bca354203ac47f0622000c6aa852f00162b9c02382d9069235143ea87930f3a1e643ca8721100e02d2001c2d9008e000c00586050d2a04e403a80a902b2058c099811f08e62b4468d413980720f0a08fc13312b502a600186950016011c16c87910152047c09c8d15052e0dc41654139807e0c440e0846104fa020c03481330a1607740bb937f182e117a08fc00b013e0c0c5688d1509ee07c2054c46d00e9000e03a80470016036c18882d9023e02a42a2847308c235fc690800102c61a641d487870f1a1d4c38f85530006042a054c03f1ac602a40ac81631afe10542078d751ad6021425383ff08a20282099c03f04fa499a054cd630a62036c16c8e3c80eb0c0c1888891015235e41888b0b161e011c00580db06060b641a4811f057a1dc43e092a900ea348423084f70a8a35ac2078d6280eb036c15e876b0eae1dbc38f82730af62c0c2a981090216036403a81a90281047e005831106de0dc40348d2081531a54297831106062244005804705b22b44318880f102a1da43cd851f0faa0dbc0348d1508fe0f9c68d84171a3101a6188826108c1003603d845680170c0c188809f008e0b64005800d1f4234c423f8f81021e14a441587930f721e743908799100e01a42358f9880d300c408f400d801611fc1818311001a002c099809f008e0c3c16c80a91a5e2fbc018842b021e1a54297803f00d20214050815908d62c147cb40a986060c44006800b0266027c023830f05b202a456e842b007e349401c810f0d2a14bc2078d27010a02840ac846b160a34aa054c3030622043c006800b0266027c18782d9015207cc21585e5027211ac7bd413983121a5430184fd0af604e20c4c273027320cc78540a9808e00c41818311021e003434a852f05b20622006c00b02660c0c188810f013e011c7b78d2308fe00342a783e51ed100367b380311ee214bc65b83c8801704cc181809f00163dc47b683e708323d9a005c3030622043c04f800b0d2e1a547ce400b82660b641818047013e0c44087813907ce002c4768d2480170f9c294803104f23e747c08163081a02a41e48f890a0a13fc71e87930f2a13dc006800b0ea61fcc7878001046e09446028aea84f30f9c13c841108323ddc27b8f0b000217942bd872909fa1ffc27f8b4a84f309e41f38f7c84f300c4294818986020f2427f8cb682733e6c7d08d2f0a5e00c40ae8f9708da10647bf413386220c0c0238133013e043c09c81891ed6105c7b6418986220c0c0238133013e043c09c818904f211b429782911f3634bc2118f9685230c4418180470266027c0878139031209e423683e30a5e0a446968f8f1f0a00c42b8429186060c440878047013e04cc09c852f082e34a42118f8c84f33df420b8f788313106420a8f8e82733e847b88d311f263e74294803102ba3e6423684131f0104ce09983030622043c04f804708fe3dfc2a883e882670c0c188810f008e027c46f803905b21f543c9879d0f321ee43908807023e11ac7cc84151f19047e06e91d7281643b43448499283d02d630282790d164a7c37387690f7e1934590811f0f2206a428f813906520edc0248d51016a04cc1bd872309ba0b72024c791164206a43b4851f02721efc30280db037e00e41db80b506f615ec39d804908b2152c3634049809201d437b40b58c9a0ebc08f80db037e00e41db87810f061dfc3ba881d03121fbc5b29221016a152c2ed85770522172a2b1c5e301961dec46e8ed88aa314a47bc8d25214200c4065877b11ba3afa165c2cb0a3d140611b85008a8f08ec8614541887217d4396895e800f34c46a98d1f0c0a051c318909d000d01f6139837100fa154a272c69309c914b66a78d230d261814272c00109f9)) (q (ReplayFast.packedGroup 6 0x3ac21d84830d7622540ba409f808a000c151407d808a0b6403e8489054501f616c81c1007e218c07480bb017a033c05c807d048a07ac1ab91590a1632ec460407d80fa2f7c5c481c480fb156c1ef81c480f3000c18d406d808a00a4122406981f6415a022c06907ce011405781ef04821b840d086d1032210a40698877023217da022c0690342064402283e701a608fc43b4045808a075495983cc808b01a42a28045229e432400183cc80d305bc1d2806900064aca034c0af03de02cc034816f074a090c03c86e10da20ed414185f310ee03340ea935700fa01b458d82f1176d01f60578bf906462f62034c16f074a090c03c809f00de02d4141807d03aa02bc10f83b5133626142f2806880fb01f405440b5815e07bc059c245085102a61da8bf9187217941a6409f986a02bc1d9807904862f345698bee80fb02bc0368b1b176a2edc17282aa80f305bc627406d815e0a1c1d9806d16462f5c172837113f501b605783b5233e281c1918b1e80d302bc5b88bf0809b200c40387fd0a52180c30485650c51011e32e82391679010e0008e9f212235d484790670bca066a017c0bf08610036001800d06d9003e028809b25b500360068f3d0006238a006c02f1ac2003c018905704763bbc0268211001900be00780f920ae08ec7778d6104223fe4001802f0c861df44718f3d18a64334386804d006201b409580c718be238c79e82870086050c0b1815b0bd2429c4ff40438196411c0188001050e314c3a7874d219a0f9438f879f0eae1fc481a90ed103e079a017cd610196031c064800f04763bbc026800104223fe46318c5f20ae000c4168f3d050e314c3a7874d0e261d5c40f802f06ea01e4126402f806201b409587350f5a106a007cdff091237fc0f980290349003659f8c5280170ef406e8c90800f0db4001c00b001a18140038047000600c416c802f0a5e1a54021809f00d204e400781470c62056440781330ed21ee479c851f072e179427e85751e66447c0428b670932439c79b400f8d2a14bc302827306e215ec28f84b10ed61ff440787570b4618ac2a98561001e170a034c07d00d1027e34a852f02c6051a03ec007001a00bc34a800b0c0a011c16c813880d3001c006802f0016011c16c80690a3e1dac3c4869500020e9a034c043000e002c1b7837100d23cea021c007001a00bc34a852f00161814023800300620c4416c854508c22b440a38163008611fc7aa40438d2a14bc31888110fe611fc1f185e507323d02017c00d000e011c00180310016027c18880430a8a118401783711eb614a4236807d02ba3d4a017c043001600340038047000600c406d809f05b2147c3b7871f0216058c017407d88fe0f9c1f190890ae241a2021c00d0016011c021807d0a3e1dbc3cd87d480fb002c0068605000e011c16c813907361e42021c047001a002c054851f0ed21dac3b2876f0e3e027c82b81f306221df401f8007000600c406d830f05b201f4085807302b2029c05080c5008608dc93882ae8153001c005809f06de0dc40348f3c80fb318c62f86050062036c38c880f0216042406c8c0b0c624a7c0ac815f0256147c34686910746195c099876b1e7a1d5c27d82530b8e326a03ad0db208100be23f83e307ce425484490690a5215c2006c00d008e002c06d809f06220b6401783e700ea416c3be8e3c80eb003404f8311005e0f9c82d80070006002c02382d902b2058c09990991eba0dc406d846b2126182c15e876f0f3620ac84d402f8622027c0069091005e41fc03a847f080e416a03ac02f013e0c440069091000e002c181830f05b24264209864720b611842368f5d06e22ee2017c09f062200348488cc9000e002c181808509ee3d741b880752132104c82d84f908e200ba03ac09f06220034003800b060613dc7ae8371010a321c1c4802f813e0c4400690910006032c664909b0bea1cb411b88cd005201d2006c00d000e000c04f804706220c3c1a4807d08fe0f9c35d85f5005e1cbc1368bfd016a425c84781630d321502017c02f212e423c34c844a805f000411b85e5005e075445b407d807e00340008047000600c400580db013e0c4416c877d015201f411b85e526621dec05981d5047622dc9378ef28167156445540a98622000c00680a90166027c023830f069201bc0148c67016a416420a8043211d02d601882370bca4cc447e888d134e04144da40b3815e07cc662874917a502a60018303062213dc953883304fa03ec014806f0a010036062803f0166011c00580db013e0c4416c877d001a01f682c840f015241f2006c5e50006027c18880b30efa0314419803f0196001c023800b01b60c0c16c807d1e7e3d441f280b506121084006407d8bca08dc3be80c5106600fc06580db05b20dc403e80b507ca41242fa840f20e6021405181d508e2263a05ad037081e417c054c085015101f62bd83710bca08dc06380c90196000401883b9009e204c3f883bf0ea61be409e812b00fa093c1e983b105161eda059c00301960c0c188854507ce11b41f1908f210a222c8338527046e17944098461077a153c72587f080eb228c037898e800f01d40038311013e40ac7fd8531187e011c00580db061e0b6420a840f2036404c01f8085085602a605081591c7901d604f8311000e40ac1f180750a4e40a203ac311000e40240018311000e) (q (ReplayFast.packedGroup 6 0x45415e8cef10ed0af63b3846700060014183924906262c4c142932516f6045400188771752237491e92ff0f760d8421b80cd087a02aa0becb6317bd001600284d9022a092c35d40058d4600140be4281800a4c8a0bec17d022a0a820bec115016621da0adc1ff0489045626c8115083e4c7a0a2c02918cd04561408489050218d40be84d9022a033c0488097036a30840f982bd06ce0db415f815b028a00648fe89c303fe3b3215fc4d928250af614082bd0502026c9828b7f0c210af604d9305048d0a069a5817d822a136400c81b52352270c037809b019e0a04916886f02f90a0695e83670501045615e80bb0032024408a84d91785027e120809f04890af60da80d28577026c130407d80fa0692146c583051a462a15cc451089e1b32157c5f10d5e16e2155c70f217d0a8e4cc829b142d0a5e0008229039d0a462f2830c84f71b4c1c1834284f3114408c421d867a0cdc058405980b207fc10e426d809e0de2130c00118f9097e0ea828483ef07dc6be41218362048432586ed223a48448ef87df0fb6013c40e87af0242192c0d892110a061bb493087d70ce6477c301856700620fc4969425b8482237412342578a323642022c04506c5061e0228186810f0114043413b808a04ea129c0450f85018e022806280cf01140334029808a00a2128c04504bd093e02282e0849b01142154243808a0d1211fc0451c8108e602286dc843f01141af421d808a096a10dc0450aa9085e02286d6840b01145b541f3808a39f20f8c0451d7903b602280ec83db01142c341eb808a38e20f3c045156d07960228ae2838b011459a41bf808a12420d4c04516e906860228aa6833f0114564419d808a21120cbc0450e29064e02288fe832301142fd4189808a18520bac04509cd05be02284c282d7011447940ef808a03ba0afc04505750576022819e82b701140c94147a5f6082a0a1c62101f201e20a0c4cf035a042c5d1413d85a2461208fcbfb1905038e0ea8827027a07540378da70136038c2cb84d1023d038e00181e103820754413806f1b4e026c13e81e30286038c0a041439b4e209c15f814193d6165c08f81a90b361ba48df85bb131104f602281e10126026c0ea800304fa0a0c907813d08fe1e8c2698ce710a23af467c80d107d104f614181e100061aec8fe8d9a8257156c102411f95be267a089cfdb2116175432e908682171f74894816a821304642fa40eb82320a12074c06f02324a5206cc02323f5005e00b82c917bd03260f68244818f0464038404d8bea10f2007c00f0aae08440268233046e087474880bf1dd901362ab8211009a08d410f8e911a0202fe0019158809b155c1088d5f1a12456410d80031d21003e2ab8211017e0bdc02680c71a12337410d9175227e3a441928401000642945af800f0d823472063c2f70aae084411a821f1d22333c001917503ca01445af832500de026c2f284a927e5013605f80010aae08440638235043e3a440019175007e2d7c0e88325165233ec28585e5081e1064200857b0e52340c15c8695009a02145b38d04818f02fc2ab82111a12086c8ba803f1d220c94594800301f610642008b5f03a20ae434a82ff1a3a142c143911f09a6280a05fc0450aae08441198237043a3a448ba803f1dc6000c78181eb16522d7c285850d08023adc5688ec3082a3bec07d8419224a447c15c842d255e39f45a782d4815f21cc0ff80ae8173122c838840d211101e603c831c808f37bc0238deb017e02e2023c0471be2179429380bf1bca335411b80cb07c6379c1938b94817f02fc66a4009a4161fc43a990cd001102fe0638d8d008e37c429880bf1bde179420c88331bda36a406480031622367c137823b01ad03261e380bf019209143d840c9808a006402380bf078e031c6c68df1083237b42078de9082a37ac01f918b010a0324050817302ee09bc06b80d9040219bc5dd842d0d9d03660238df11bde02fc20c8ded04de103c6f485e51712083c6f3851106ee0c2206bc1d10a12082a064c045007e0214050817302ee07543d8826f10ee2b9494a8850818f00046f781c918ba011c6f88bab1806031a05fc0bf1bca03140238df11bde179466a823701ae031e20a8de707ca37aa05fc3e7008e37c46f584170a4102e61f38de4811f000c4b94047808e046466a80c500020a0c6c68229011e379405c82ad098e013c1f18de68173011c08c80c519aa0a0c04784851bc9023e6c68001078e14e404782191072013c6cf8de7016b091c67c4047816a0f9c6f2808f07ca37bc66a8de7008e12046f6840d1bd22db422784a4808f14ac6e982ad174e011a05acdeb016a37a499e840708fe379205ac58300e2379404784131ba637b42f080b5145a363401f9175257a462c0378a36816b0b6495e845a811f0114081806f011e02d425283f4816b0114081806f011e16e46f28de9081a11141fa40b38b5e1a8a057c25904ae343a054c0fb1d51027e057809f00064c1401f80a90382218c0ce819706a2026c47180bd019e02e40378481090a11bc8ab870922ce244c21f927127e502be04f8003260a00fc05481c110c606740cb83510136238c05d80bd019e02e4242806f06ca000c0e0848108de455c384814d05ea49c49ff848b211a0e1477e40a9838200fc431811300fb070401f8863032e01f424480bd019e02e403780e911c6) (ReplayFast.packedGroup 6 0x36020848507c600640a3821108fe00742a283e7047611b4001883321924af413386bb00864f248b180a1111e318401780730e0e0034830906d1e9642240298ef880870104242801d00064af423f85450d760f9c0a390c9021211b411d848700320f8c04a80512826017c016894901ee07341668d91001a4d5c97f923d0f7639445a19312803b11fc0a380190082090400e80a10146001408c8487008631cc58983e702121bd4061814b033d030e1428485185205fc0b4824303ce156c32a4043890e11b4020801d014604640508147048211fc00c848507c60f9c1428b130086062c2e080ea8087504c589800502b20904108801902f6117c0a5894901864e64006884900862d54095821c81d70d9c13c802c803b051c120808304a603ac00e9323041e0f9c5ab4253828e094c120848506c20cb40db8487012a0a5213cc32d10d9094e0ba88bb0ced08be17782811359051e05f8147045e12141f1848708fe2c4c00c836b0f4e0db402f807905821a84214422f817e051c243847f2825087674c8e1103f24202106ce111fb642046b790870cfe422a0d7c8a7281e22a20cfc3e707c611b41e592a51b222252092c125108d066e00285b8832f01bc65585b8830b01bc00d87b2828f010405280a10232205a095c5370a5e3a9207ed11f09aa4a943e5874a80a715e402940cb9202166c47e40b589b604345cf407180e2376c05a83e71ba902d605a8d8b019637846698ddf046214e412380010426367435f80c527ca33e46eb40b5816a032c6f080711bb60f1c01f853f050645d40b282af032e091436987eb01fa03440d0833d033d03f6369826f043e4c8c10e8d86819718cc6698ddf02561e543f980711bb64f9c1f28dd6816b377405a8dd5019602d46ea8ddd00e2376c0c280fd089e051a0c2c0711bb609e40a3cb6d081a376207ec0711bb602d46ea8ddd0b720014052840d08a22db46ec40cb8832378205ac07101f902be0a985b880e302bc6ea843900e102be00081471b1614e466980cb015e20e49f28d9d016a375a0a3c03f082a101c6f08dd9050614fc146407199a601c46f08ddb082e11fc6ee40718002377c6ed85eb07c6375c0cd8d8b08fe37742048dd9050601c2095c531079103f61f38dda816307d436184e0815f08a41198d8a81170fe493b406780de006400283490116019c0588119089e03a408680fd167604ac12381d903ae25240578147012a2f7a0a3c349048a448c19c90f7028e06141298220828f0d2443240afa4ae02bc1c5412b83aa205c04e871c81fb022c033834914be42fa058c10900cf01bc00280b1000222c40d786fd0a3626ec1d889e713a61b9c33880fd0bea164c8f189e1089207d43c7865d0cb21f6c7a6828b00cd03f6000800501621bf428d89e713a619c437389bb13ba051c2e484390762192c09580fc835f06bc4834147889e276a095c7e324aa2782058ce6702560434058412b82560524733808b000a17c42f78349048a080400c875d183a0e3a095ce67184602c69e28c488117022c2558c9681170d240458c810161022e03782a106920d5c413827f021a4f142fa843900de17440458b7f19f2001440b8285013a4f445d4812b0be6464c372808d1572192421b84f301a61f6c1688617045d022e002808b0956268c0098146811717d494a834900de17441ab8827000a08340d2803f010a2f7c428912304de2ae406982d10996118c11a865d11ee35fc097808a841b043414c834906ae209c289806f041a00fc0f1809502561152106d13319820832168d39d133d0b2e35386ad02b90b160da91a90032270a15ac48100f50426037810885470a8c46a4207840e003a159cfe1046a423a140c4cb1351094602080b084870a14121807883a7337466b867519990736001836682a700140524151806640320a6cd750d2635ca05cc27524ae0d3a02cc0b90bbd015602a805881a7169c4ce409f92ee249c1c9898880d70c1c0358543042d01ae04f818b031a06840a68613060e19ec33c86a70d92034c002806f038e2cac1118153241a01ac90a9014829b034c04f818b000a01bc062830703a6054435690ad04a220b41c6940d090a05340a9cb5b27e62acc58a815316b505360a681cd11f509461838217a15a3c920e9c09f031606340d041519e86034e183861315ee034c168409f80de0c1c309809f0d561a9457b8251042e034e19692bd1e49027e3098307013e38cc15a8331065e05440698281007e074a140c307013e184c15a8f24813f0c1c856809f06d909460e387cb017a094208ac2150565013667c800e800b01340028428809b0134002811505010af627183ac8347138c39940fd89c61fb2033c4e30fd101360268b7b00cd01f61238ee10481019e08a8005264501360028164801b10e40264005845a13643b38467000a04549928b7b057a003403382851e3a0d9c16282bf26ad019e2a1854c80a301f4589400d822a1d9c233932516f621dc1208115003200143b3846723fa0af404a932516f621dc0eb806700a22c4c2a18367001a4bfa033c61303450036002876708ce4c945bd81150f760af49ab91fd0692188400c866f1d9a019c0c5827d23fe03f41658e59086610f405c859f00190b2e91e80190e120b2c6c893130872141a165d2e1079e041498942bfa3a21b7c17d8830857b1d9c233932516f6)))) (q (q (ReplayFast.packedGroup 6 0x6e08f8c4104e9004e009806f003616e40f5863f260a01f4214401b802601bc06f801b09022bdc237805b18961ecc24f8925278e297c37a81890caa02ec105833d003e026c64781e4817701bc02d8c4b01be006c3d98013093e249437a81890caa21041f287311555016e06f801304ce002c062863f098a09141ab82830229006e00d801300de002c240809b01be006413383e90a7611bc10d89250dea1ecc24f81e925c6065c16c818904464f1c0cf8cf900b61c1c19f830b0182087200dc01300de002c1f4853b0b72345c24d80c3094a0014111925b07bd004e00582cf050601bc00d8c4b002607a42d985810f661bd40ae80bb0ca9030621c87a48177006c037801303d20b3c06f82471896099c11484d71c8e0c644c1401381be0b3c29f824700de006c62580130412091c0a24013845e037c167801b00de1bd429f82470182312c13383ed0416004c05d81270472081c121833b02ba045c13d8977036a371a121ce47063225da11cc0df0a7e2dfa117c53f01be0b3c123801b04ce08a610a80c5022a0d5c1038117863e50544b48117268a3aba0a2c26704710306037801b0f662104167826701be0ae40cb80c104520514117824325c614fc11cc0c50471090e13380df018a088c29f8239904e0452117c06f0a7a493c7404229857201bc9fb924f07d1051606f82cf0036065c037884107b2037c15c80c10b26026c8f4800f050602640498847067e2d8c164873108b619b2060c2b900de0304927887e81bf08a406f81448453002c1ea40df8452006406f83d507ce086c14940df84521a9403786b1045e07ac29d85b707ce2bdc0358389000a031411c8367072211bc19a93c711f6000406f42398c7e08a2117c485045201bc25286b1084a14ec2db842915ee01ac3528389000a1aac1f4819f06c20e4413b422980de16e424283d4843f01bc48e8951020228f2094c84b02520f0210ece9919c6410a0abc15705bd08361a08bff16e640420f3c1e7000a081e4cf84cb1331079e0f3899883eb01bc97e41e7899a249a0eec211040d068e00583e882e308dc1158cf6823b1224243807b023a121c511411d822e12240bc817101360b140c981270089043e930918109dd014e0298f6f05fe043a029c2e5107d0046037803f1d62059466180050002014c21c8011257a04342f986e50dfa1f4c889811d03be000404684f30fbe1f7440e880913ce321434f411da4ae0e7a008ceb1000a1bf40ef8a8500ce3ac421481dd000601bc01f801919860014029918b0872002c08e92fb0022495c2c9842903ba000c0378b9b000210e40d289e71162274c0d9867103ea188467a84e900f104760378cc3000204349ec8ca524ae12f410f93d5023a26ec14488b113a606cc1ba83b109e2068c3f3405380de02942fa8af7257a000c29f8c230016059401f92570bf21bcc03785f5231600645cd875d1836014c0338fbb1f9e10347ed84d50655054e0378152830b09640c241c78d062bf20abc05f1031054604d815682571a0c095403b80660a5a012c03b02a1005e01280168043007c01041af842210a20d5d2570292186c1c341a9838e0b5a0cfc5190471066e00c8496830b147421a4183845209b2031c03d00c505fe42e920f0ca6194441741678dd621aa098c7df0fba1c9489481310306059a0bdcbe5007a0f120abc06f0335052e00089e6828f12240144139947229042518938825709641c4411387fa0aa41ff410b9e5e3f12024c2ed009103f60019155260a00a2075c4eb0b361a72063c10b1879030e28e850f0b6d028e17f81388117029c33b81a880e7166c223880b0cba189202fc2f305e20ab2021c03b02ad010601c803719d900be8988ca4803b132c2ce400b88fe002a006c01909762fa4447400b803a003402083e307ce00bc2fa848715ee031c08c846d281e0294051815900ce01cc0388043048e4af416c80531e363f2469d8fd9037a013c018800a80a7000417e404387ce00bc2fa846d003a031c6119175008500be1f3801d0032003402993c900be091c017405f87c6174c04284870a8a11b438480fd1626095a017c01d00a60c5413393c9000a0f8c1f385d3001a12145bf88a9022608bc2368487096e1b542c5802e80a7017c029808b08da010e0068b7f09660f8c1f3801d035e00342428487041a08bc00280428117014c02f83e7003a0034020848507c6121c2a2846d22ea074425986bb06360b1c21e820d045e0acc23b8697054d014e1f3801d0032003402083e3048e09142a28053087a05fc73c877700fe11f2029c00d090a0074236848707ce014a02fc3e7003a003424283e30daa10bc21e848708da014e106824b0d760b9a021c01900820294447811918c21aec117402f8e964f2200ec01d001a12141f183e70e5e121c23f846d00861274152802f092a0832017c6bb0e0d0076037800d090a0f8c29e82cf08fe061400d85b31082493c62583e708da39e41338283048e4f1c0178b7f0356044a006c47f07ce007400683e30e5e11b4021c4b7096a1b5404293e30e1100761f3800d07c6121401480bf003a11fc02181b5093a014c028870680a70b6403780c5242a221a021c49d22620b640288043045e1c1c15d9334808701bc06288870356003c0218c4b2359014600d86ba808724ac045402f845e1c1c00781b523590076006848506a5) (q (ReplayFast.packedGroup 6 0x11a4028c05b00e100d600986bb00a212f42698027005208b45468211006a004c00f83e708720314234807107ca13b43be87db0f5e4f5404382ff174201bc06280fb0bca1c0452293b11495021e7f68fc5081e3f5a028c05109a644c2039c127024900d601a8005003e012e10d891a806b004c01a830500e100d600f8352804f000400f87d300de278c28d81df004e001421c82eb0de2444c33989dc805b04745184027804e004c00f83e7087201bc00084290296077c4f1851b0362059c22889bb0fb6276c05b875f0f5e46dc78983eb048a07bc2b9824922264f54957834e804f0d2400f83530c42000401384390dfa052c0ef851b036202c2013c06f1391007e00f863f003e009c06186bb0906092c013c3e70026006400f8129009601cc35d808708a2078c0f08027087201bc06280cf01a2024c89a83e5090601e403880ed005a134c1ff84b9006a003c673899b133a022c97e89eb0376048201ac01f04ce00d454680270d120f9c21c806f03de07c40bf808b046a474c2cb89eb0316031c07f8caf1f71031e14e91650bca284a045c06f1336267497e89eb08a62612043c04b01c601ce01384288097007c0098238804f009c12280030481009e02580350266007c009807307ce18f40258087004e1aec2418078804f007c90781c304021a6c0ed81d508a2004c091803508720b0c19d85230e3a16441fd8001004e24c2043c04b03b6075401a808a80e718fc00f404b803e18fc09d401f810e012c0ea80930132004c01a878b003203ac03784510dea04ec1208a5f02d20d8400f8109040603ba025c0350096031c0758439133a267c493814302de23dc92a87db0f9a133c5468451132617142268073132e1cac9a2416f933a23dc427885308720314090c1211329050e47b92550fbe20742678827130a1de432693610562050c31b415183fa15ca0a0d069081e4172075c04b00de021c063899b266e00d454681d508722a7c48e895117461f7c0758361153a0d5452e40eb94be021a063c04b018e050421c8adf053a286c2b480ea8283031c8b9835d053a286a063c45100de050454f8439006a012c0378a7f1432254426780c714d61cac6388a908283012c21c806f02822a7428b8a5c828301bc48e404b83ea021c0ea80ab048e01bc37a808703aa030c014836100320a14120801f108e080c02580ef81a2211c0ce816f0caa110a00fc08703aa00a404c80d1019e030c14283e7060e365c120881706c208441338035003e03bc10782652396443416987070b1a2bcc8e840ab80de2a5a043c14b006a000449881df087205045d187dd0f561f6c3e684cf00de278c22881ad089a166c20e89df07d628944e94035800a00d40d78361010e000c04d843900de054400091430b3602aa0d7c087035e026c1214087800a021a0a8c06f0175021e04d800103be00d40018349013610e4214802906c21884055890709d6132c0d887df06e6207437e86c30c6d00d601a8001013606bc04385150122025c067809b0cde06844a4856b0851021e950884c806b0004048809b02a200140a5806f13c6166c0ef84cb1fca10e428d81b104c61f743d5841d010e3c840de8d4107ce3f0c01a8173085206bc0da80c508a206b42e2880b0e923b5c12383ef231e067443c8fcd01aa1bea043c24d048a091c0ed809b036a4ac40a4819d019e09541128086849b026c21441af813606ba125c0c30499090e0378440847325a498f42359fd208dc6a0422f805202fa114cfe30bca3f920b8c17124ed088e8918216831703ec20785e5047234da0b5c52721ae1c5a084c019108d00262f285270011037e1088037266a02fc06f8233046a35c206fcd3b046e3f7201bc2230212062c1178247045208bc7f98e7f24e2062c108904507d205ac06f8df905f600dc9ab88dd056e3baa06fc22f044608a440b816b01bd08be7f98223031607540b59357045249c41178fbb04763bac1218df905fe41244168f35050e2862121c16b034908be17982f1209212246fc418b90ee05ae0b5818b0446090c04c822f1cfe03140008d590126092c01490450482316481788831712250c244846f10d9092e121822f048d05ae8f4872f02d63564121822f1cfe03140009045048231648c7902e845f08bc121cd59045201bc8229271047308dc4cd422f844608a403781d5045e08ec7dd9271192908be111827d1e6a35641149047018a3bac544904484530464111c001045e24c411190450452000482380c31f76070c21491130a2a080437e80c3176618fc29d846f090218e44f3852320864f1c26489de845f088c82380c31f76019c00282230b72411a114c4290446411c06182448447164c82285f5018108760b1846515e9086e4a78101147506b600089da804f26ec4ef89db004e274a063c1ad018d084e5058b2514d501864c1806f00c102ae4fc890901562742105c1d10509082649c88ef06b6254a103c179062d064601e819083d748f497f8857262507a631f8cb2808301046c741e5950a26649c78992833f12748984197883238520c4d0bb1ae5016686d845700b1030e00580c2829b004c35f408b81a2022a0a2c14d1add016621e80588233004c08c41178bca084c77e411582f601c207bc2c101ed040e178928c81bf04748e140c38026040a060c5e5017700044f1405b80de27ac2cb81011305) (ReplayFast.packedGroup 6 0x407406e83c90f3a1d1c01d800500f900ee0508d51007e00ec73a407d82b238f416c8b9118f5018e141806280e7409c036c045002e1a1a031c045002e02ba028c01700a2409c029c04505064c8a028c01710660694023803f0c4203ec20c8085204202840bb8c8724ae014416c805309aa100c044851903e5014600b80850142056402385350032014421682050cde1e4471e8f6f01ba4b9480e405182b2011c01c91310932129c028901c80bb01142fa405181ba2fb471e404980021d52022c14d0186046401ac011048d009e7368e12800f005c13380130136024c0038d730e5e009c678827d1a9634642bd8035008a35b4005803709be0624643838d020e1a240248d7500a2123c66c40519ae600e49ff8cae8093005c3018ad11a524b6c0518cd8808b00d400b8007004e33c46a580131ae6026c022803708e611ec23c8d6f028a1aec66c822f1aea08741798d3a808b005c009846b031100d600b821101be0f1c0244027802e001c00580370cea35c2003c0070016009c0228246804f005c009800b006e009c0038e8b23ca099c062883910fe045c77d4007804e00d40038013002e4c1c0718356806b005c00583e9006a2e3c0d38017004e004c906800b006a08ec98383e90aba01740ec81d503821cbc049809b013208241558a9908fa133488e852300461f6c8c792190f9a2f041fb802b07d61e8c3e4817d020500d600980350489009e03780271336012e0058049802e01341f440278016009c0a38013002e01bc52f8483192a0d2a013c00b004e011600b83e9002600d4142825b0482005c10b80231b2e2df201ac0190052005c8f4809303aa076413481cd06d201ac3d1837e804f026c037824703aa325400fc21f00e1005e00f801700e6018c0228027007a046c0728c3a804f01cc00b801f06da0d5c0284017804e026c024803500c600a4025806d004e07640e08013003e0f9c037807d011601c400b8fc102163f0c2f28a3c809300d436986cb00c600a4064806d003e0cec97681be802f00d4369804b004e005c00f8049005604ac6548388809300d402581c1004e0764031806d005201f4045807100263ed47d98d3500923d7a045c04b004e075c00f811b01ce03940d0407d951a07bc01486db0da6004c00f843900de42fc54c8c9504121fdc19d890b08a213349c987db14b628d4234815680c7012c01a86db0d96005c00f81c4809700d400f807d002e01cc00f803500c618340258b7f00de266c310864508720d5c4ce888d219e20844938271133101ce04d802680c7007c1b68b7f12ee007c01380991b8d011600f80170056004c037835306ae0112025c36d22ae01f2022cba5013d00d601a80450096009c04d801f002e00ac00c80930132033c240806306da0d9c3378c3b0fc9018e013809b003e005c06780d10322004c1f380730e0e447c65286df05e202c410f812f03ed012e01a801307ce012c95d883080971204022c035004e033c04d801f01a20644049801700260f9c03780450096022c05b885f27aa321c8758062816f011c00983e708ee02dc0978c6b1aa6103c95d8d48816f011c00c802701a2033c00b8013003e01bc058845b02ae0be413e80ed20564abc42380cb167608fa058c01f121d022e26d911f1061012e0228027019e026c00f80d10322005c00983e7087201bc1ee9337009601ce013809b003e005c015815527ea4abc0d08ca917c608f410a83a080970f7454684db0e0e447c2788ca50fb6017c3e68b310271011600c8027019e026c00f80d10322024c04c801700260f9c01480450cde0684025802b02aa136c88f805b0dbd012e01380990032024c00f80450cde0684067809b01a2064400b801307ce012c25e87070926055407988308097009c067809b003e03440c880470132006404980450cde068409b8a8d002e004c21c806f043e012c99b84f10fba44a43d588090c5e25542cd85bf083a408c4a283eb143d00d600f8017172200d4036850b004e033c04d801f01a2064400b801304160964015805b008d00d60138093002e004c0378035050a0fcc2c491ed00c71bd40ae4035806a142c2888027019e026c00f80d10126026400b801300de07440148bbb032a1bd401181ed0a2205740e3868104f607c41074035802e007c5c840178116007c1b6821106ce001400b806b06921884013826700260f9c21c806f004600d4165801900e60d1c11d820103fe026403181a102120a1431d8185029e03542c786df10620afc8e893f316b628fc0fd84a10cc619d42c6409f9336027c1e8408b8116009c1168017003e0d5c02d848900e1022e01392a1048e075c228801700260f9c2378481016200bc04586791611022e1f38013004e08b4950803508a2005c24080b1048e01bc00f827d10be32941f585430c6a091454686210872056c101813d030e1b9405b93f312962d6c1148857011502de3108a3f12e2198441087b503d102c601392a1006a005c2408635048e075c2a182450026007c85f8073167608041a1869b0d72066c16a80f1034100d600987a2802f004c1e08451003e00d4013835706924a84058807300de325459d8343016e005c42340b7800a05ec21c8a990412133462387db0f9a43dc11084d3118e332c1ad8918816300d400f90be806b114401a408b899a254a01ac01f06a600d4013801f045a))) (q (ReplayFast.packedGroup 6 0x1bbc27887db0f5e2ebc4cb87df0eea17244cf82bd13124fd415892c511ed004e010803b001e07bc04580450bea10e404c80130d12022c0168045003e4a5408686e70052215404f8067017e023411a86950d32043c049402d802601841ac862716fe0184045804500261a248ac801f046a02841ca8699008600b439b8c8d0902021a009c03b0116009c0094029815a00a200bc045001e010c14284af015e009c1028016815b020c02285f5087202fc0d9896d015a08cc11b8a12815b020c0218a11015a02fc06986ef008a17d421c887b126e001405e84cb0d09010e227805c808308c45d591ef02d500960218025008102d61718dc0803b01ac053801d00c502265c891248103474436f8181028240c200bc1a30186113c15a80c70102022405a8016803300642604007800e0eea065c0070425032600381ea818f001c9234057800e015a02cc00700b10036003800c818b001ca0140c180321a8205fc007054502f600383e08177001c13740b7800e0442059c007034902c60038e58811b001c04640af800e09aa055c0071ca9029e0038e50814b001c29240a3800e3302050c0070e4d027e00385cc8137001c4194099800e227204bc0072315024e003813e8123001c865408f800e4c8a045c0071049022600393c88107001c43b407d800e033203bc00726ad01ce003888e80df001c989406d800e1eea035c0072479018e00392fe80b7001c0504053800e0292025c007036d00ee00388a4805b001c4654029800e22f2010c00711b1005e00384568027236c003c007036a026c01640078042012c00983610052030c003801700de1cbc029803b00d645ac722920c80770084029801300960d8401d80c3002e0f749064053807602aa025c04b017a004c0108029002e0d9c0e686410c72006412d8d90809701bc90a80068077001c037803b088e247201dc03b000e01bc2238a9c8077004c01080290c420d24003801700de00ec2238293079e00dc4ab403b8dde06c40098021005218841a484cd09de043c3ef8131103a04043308021000e111c009806f148e0d8432740378dde0412010c04b00de266c003844725f9007e00482370071004e00f801700de004c010803f007600dc09980a7010a4e7c36a91e100a609740264053803e008401f80370266005c01d80a7273e1b548f080850026001c2238b87009b002c1064021848e008201dc01f04c2001a01bc1b5003e00b6003806f000217b416d40218852007e0038013004200dc04d803b04fa00b4026801f000e005c5178ca11f66123420b8fae809b111c1ee923a807700dc016809b006e00840098007002e01bc00582470e5e0d2c65088e905a6016c08a4037806e004c003801700de297c0d1804d217a266a010c021005a00de003806f14be0662016c00700de2a642238c948043004c003806f005a008422380370471008600b80930132004c98f84d30c7e04a4091806f001608e446081d507fe266c010885103b900de0ea92fc805b08b4009801700160d2c460809909a6067c0898c2907b23284003806f09ea3912004c03900760024675802d1aa6002c6a2829100a500b6036803a801300ec03180091a9200ec20783e71a8900262c9802d001234d401f80390076005c8c580850142179423b80671336097c64a402d8076005c41940098076005c00488331a25002601b8cff005a030c6a98009007100de06180030076005c11d808f006d00b601d8439005a003a031c0631aa5014e1f28d468077014c6a9800b0075014e02280391a9600042f5811913c5014608c8013000201148de403b9a8a10546a5402d805a084400380c3017e000c01bcd451aa610646a7826f01ad00b601c822b19d5009e0138153008a2dec2e780e902be006431d40278166054a00dc0452529001e013801b018600ec00b8e8b0036001c07e4027804e00dc29981c90036030c01d8007002e01bc062805127fe030446e8219009e418a013c0370a66072400d80c30076001c00b806f018a00b402993ff0182086402790631286009c3e94053839201460038241085100de00d80c3002e00dc16c802d1c2a0bec80c402d8036001c01640378036030c00b8d73211a03140e4887d07c601dc01b401b80a2001c00b91e90002006a028c03b002e004c983401b80de278c00b851500a601cc0408083010a02440ba8931034e278422384cd2726014483687dd02ca03e4894939f21ca05b48af801a80e7005c397851500a6216c889806f13c6064c5df8051088e2782028c0170a36004c6498051001604bc0cb803680a7444c42d807d00e6014c0bc820502e6025c05e88632262129c07b4053a226258c029807d897a01bc4f1801702ea069c4f09393088e1f6c3d78165273e30941e781a280e7444c4b1866710b601bc0398005040a05cc04b8c450b72218c38e92b10582194c256820680e7444c4b180538f7a496c43c824680a3004c00b93ff007701bc00380ba8073002c7fb803900a239d480b803b00ba014c81380c30016089c7fb8413080e408480790cb0b06011c3e3856f2051014e6a880511cea14cc03990170306014a028c00b00e601448134073a02e10547fb405387c64012028c0530077002c0098ff7002e405c20a90268073005c0398419204203ec0428f45008e00e4298800100a200ec814405180a21ce473a403b88ea) (q (ReplayFast.packedGroup 6 0x2400a86bb09a630a400e80170036009c00092c8804300d4008818d031e012c102809d007e00e40158a7307ee03d2004c02f00aa09941c08021049d001e028800700122ce4123802c8047012401140018002480a01fd419004500ee16c82168073298c0114033826a008a017c361004500260008e62800f3994000c00f0086084401d82d9075600ec01c80c3000e00240058d610066084416c8001039600fc82b8f811bfe036c3a281b90026097c1f290350772013c0b0870508420fbc03a4009807a0104017821100760b640e4800b004a3c1439f87f30a660d846af80091aba09042f280bb0ada152410740098076002c10882d9005e335c00480391a4a14cc0b18af0808300ec16c8211075500be000802f0076002c01c8079008201142409050808b00ec061800b0026097c01c84111b2e40fa020c03b007201e4240800b042200ec16c81c9004a3c1439f87f3007e011400093e700820f9481840418bca1a640204045a7ce101201fc00b0076072412d83e8807707241238211001600ec000802300722bcc01f4039801600e2016c5e5005900e6007803d039200940008211008e008c02280c3048247944a181cf0e7e2bcc3f9803905f6074c6fa8dff27ce37f2023c00f008a0d840e4824104b607bc1f4801d002e009c21c92c9003500e600480391ff24f9c7f74045801e010e0e48246807f072401f82fb05d100fe05a8046807b00f400780b3048d00f606180068007000c011403580f2008a018c1d5004500be1088af2801b0034064402d801a266a015c00d00b100a600680aa804f003403e4023801a01da00fc00d00dd0076006806c803700340354019801a4b8200bc00d00c5005600686f4802700340474011850a0016006801300220014010803f00b601fc04280b080270044002800f007e09f403984f5010a0a0c026800503aa003403b80b70726032a008c0110016003c0ea803f050602cc00b800d00ee004c05593d5002a3ed45c8911e802f00340238349001201b403b812d003900569ea885f09aa0212008c00f03aa005400680770022029a00ac015012a002c00781d903aa09f414192af084e06ac92b814923d64d8c36286d50da6003403b803f0166004c891805f010e08ec2af83db0e160f5c02b86e302ee03b200ac00d001e07540524011872a032a006c00f008a00340598247000f047401e80b3000d003600580270052008c016804300320914123803f002e11ac00884db010a0032008c045002a00641238023002200b40218245002e120425f80bb08d6056403384d501820144038913101aa00c49ea808705fe38f47e1801f1f79005e00881d5007e026c0f7808d0dca0174013801b005210e4022801700ce025492b885f005e29a467292a509e603048ab81a90fbe2cec1ce8157117d005e01f821100ca021400b8830803301741f28043004600b40008015042201142ec807b00c211bc00c80530056000c12f90db01021b7c418816300d100ae02980270052005410880450bb2022425988310e0e00ac032808080330d2402e808d004e00a421c81591626504c5a6913100d2006404a803480d3011436f8001002a08442ec800300d2474433a8181206900661a4805d011a009c21c85c1006a0274111801880d3005429380450dbe000410885d905b2000c8e880810cea07e4208903a8093075412d403580021bf40ef87d3274a279a00ac05d07ce005402e8267006a0844022808320ae0f94034804901362bcc754404984220a1411d8048810703ec034c04321b6005406c8035008a449412f8b9100f5005600580010022010c1088045002a436c0344015802200d412080290016000401c80a3004e010c108804501720d84041801515ae01a2041c011001600041088045012e01a60548af300d100d6021808301f600d412381d5011608b404880b3224a01c401c8b9119623faa048c0670117020c07d8035048e075c042c08500b5020e01a824703aa01147f480d9004600e4033802d00ca00aa024c0fb20d63d6c83d80491e050146028800b1a6d014604180511a81020e04184191a79020e041809110b1020e1e3808b0106106469e809b00123444139857b0c6614c41e4879710021ca42408d42811700040388ce91a6e1e8400440838bca34fa032c1d72162016a030c47f056900ee08e80c4805b01142f94029808a0432010c023001d007e2978ec4802f041c08f401380ee029c3138062801f004c1b680130186020c2fa8439252a04342ec8349005210a400180e1050a0924010802d0642003c2ac899f11ee005c5e58989017e495414787db00ca010c3af87af1326054498840178052020c00785590026030c07084290042000c142824903de010c4c981e50ec215ca007c013005a10a404180c300060384007801f02e202f467c83330d32005a016c36b002500860698020802700a4009829b053e266c02285f508724a540868429133a010c4c980bf03ce17240d986ef09e21f6c3d79213175e0fac4cb802d0076267c045806110aa262415e864b132901864ce89770c4e0182045c0450bea10e40d984f10fb61d7c1428817049215cc0f78251198d01868ac806106ae021a030ce4322464e8201dc04525f247ea016c02900260a6c14f899b004e00a4009829b133a0a7c4cd89850c9a01142fa84390086264c0f380bf0366) (ReplayFast.packedGroup 2 0x26000401480010692003c0188246800304640008005000d0006002803d0002046400591e50006188401d8025011a15f400e8017003e003400d8019006e15c435e400380762122000c03d000218840078023011a0a4c21c800c8003046400180330016004440b8035001e00bc12081ef0042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38948 : (runProg 6 (evenMask 217) (s38948,get4 s38948 0) p38948).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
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
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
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
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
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
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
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
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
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
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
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
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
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
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h38 h68 h70 h87 h88 h94 h96 h100 h102 h106 h108 h116
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38948 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3813,(R Z7699 u94 94),(R u1 Z3 1)⟩,⟨Z952,(R Z5428 u87 87),Z952,Z952⟩,⟨(R Z1920 u102 102),Z6458,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2917 49),Z7136,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R (R (R Z4539 u32 32) u96 96) u112 112),Z7819,(R u70 (R u65 Z225 65) 70)⟩,⟨(R u70 Z1112 70),(R (R (R Z5730 u32 32) u96 96) u124 124),(R u70 Z1112 70),(R u70 Z1112 70)⟩,⟨(R u108 (R u106 Z2174 106) 108),Z6602,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u127 Z3164 127),Z7251,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z471,(R Z4936 u76 76),Z471,Z471⟩,⟨Z1308,(R Z6016 u68 68),Z1308,Z1308⟩,⟨(R u49 Z2516 49),(R Z6769 u68 68),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3322,Z7393,Z3322,Z3322⟩⟩,⟨⟨(R u15 Z728 15),Z5232,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1491,Z6230,Z1491,Z1491⟩,⟨(R u113 Z2731 113),(R (R Z6881 u68 68) u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3593,Z7595,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3863,(R (R Z7727 u94 94) u116 116),(R u65 Z26 65)⟩,⟨Z978,(R (R Z5486 u87 87) u124 124),Z978,Z978⟩,⟨Z1977,(R Z6498 u94 94),Z1977,Z1977⟩,⟨Z2965,Z7172,Z2965,Z2965⟩⟩,⟨⟨(R (R u70 Z295 70) u102 102),Z4770,(R (R u70 Z295 70) u102 102),(R (R u70 Z295 70) u102 102)⟩,⟨(R u24 Z1194 24),(R (R (R Z5752 u32 32) u96 96) u124 124),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2314,Z6648,Z2314,Z2314⟩,⟨Z3201,Z7279,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5011 u32 32) u76 76) u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1341,Z6120,Z1341,Z1341⟩,⟨(R u113 Z2538 113),(R Z6792 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3420,Z7432,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z754 79),(R Z5288 u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1519,Z6270,Z1519,Z1519⟩,⟨(R u38 Z2773 38),Z7066,(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3644,(R Z7630 u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4037,Z7746,(R u70 (R u65 Z68 65) 70)⟩,⟨(R (R (R Z1019 u68 68) u88 88) u116 116),(R (R Z5541 u32 32) u96 96),(R (R (R Z1019 u68 68) u88 88) u116 116),(R (R (R Z1019 u68 68) u88 88) u116 116)⟩,⟨Z2038,(R Z6532 u94 94),Z2038,Z2038⟩,⟨(R u106 Z3011 106),(R Z7199 u116 116),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4809 u87 87) u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1264,(R (R Z5871 u112 112) u124 124),Z1264,Z1264⟩,⟨Z2351,(R Z6702 u116 116),Z2351,Z2351⟩,⟨(R u63 Z3233 63),Z7328,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z634 15),Z5114,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1389,(R Z6158 u116 116),Z1389,Z1389⟩,⟨(R u113 Z2575 113),(R Z6827 u68 68),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3491,Z7457,Z3491,Z3491⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5329 u32 32) u96 96),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6314,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2808 63),Z7097,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3706,(R Z7649 u116 116),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z146,Z4311,Z7778,Z146⟩,⟨(R Z1071 u87 87),(R (R Z5607 u32 32) u96 96),(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨(R Z2108 u42 42),Z6562,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z3094 u44 44),Z7234,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u1 Z424 1),Z4895,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1292,(R Z5982 u68 68),Z1292,Z1292⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6747 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3261 127),(R Z7349 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z684,Z5194,Z684,Z684⟩,⟨Z1422,Z6194,Z1422,Z1422⟩,⟨Z2652,(R Z6846 u68 68),Z2652,Z2652⟩,⟨Z3542,Z7568,Z3542,Z3542⟩⟩,⟨⟨Z907,(R (R (R Z5369 u32 32) u96 96) u112 112),Z907,Z907⟩,⟨(R u100 Z1845 100),Z6414,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2870,Z7116,Z2870,Z2870⟩,⟨Z3761,Z7672,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3823,(R Z7704 u94 94),(R u1 Z8 1)⟩,⟨(R Z965 u87 87),(R (R Z5441 u87 87) u124 124),(R Z965 u87 87),(R Z965 u87 87)⟩,⟨(R u38 Z1926 38),Z6466,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u49 Z2930 49),Z7148,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4546 u32 32) u96 96) u124 124),Z7828,(R u65 Z233 65)⟩,⟨(R u24 Z1132 24),(R (R (R Z5740 u32 32) u96 96) u107 107),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z6618 u116 116),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3177,Z7256,Z3177,Z3177⟩⟩,⟨⟨(R Z483 u42 42),(R Z4951 u76 76),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1322,(R Z6024 u68 68),Z1322,Z1322⟩,⟨(R u113 Z2525 113),(R (R Z6776 u68 68) u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3327,(R Z7412 u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5247 u32 32) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1495 u94 94),Z6242,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2739 113),Z7040,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3601,Z7610,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3874,(R (R Z7731 u94 94) u116 116),(R u65 Z30 65)⟩,⟨(R u24 Z982 24),(R (R Z5505 u87 87) u112 112),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2004,(R Z6510 u94 94),Z2004,Z2004⟩,⟨(R Z2986 u42 42),Z7178,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R (R u70 Z299 70) u102 102),(R Z4780 u112 112),(R (R u70 Z299 70) u102 102),(R (R u70 Z299 70) u102 102)⟩,⟨(R (R u24 Z1203 24) u32 32),(R (R Z5833 u112 112) u124 124),(R (R u24 Z1203 24) u32 32),(R (R u24 Z1203 24) u32 32)⟩,⟨Z2329,Z6660,Z2329,Z2329⟩,⟨Z3211,(R Z7290 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),Z5068,(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨Z1364,(R Z6128 u94 94),Z1364,Z1364⟩,⟨(R u49 Z2543 49),(R Z6811 u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3445,(R Z7437 u94 94),Z3445,Z3445⟩⟩,⟨⟨(R u15 Z759 15),(R Z5303 u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1525,(R Z6282 u116 116),Z1525,Z1525⟩,⟨Z2788,(R Z7071 u94 94),Z2788,Z2788⟩,⟨Z3671,(R Z7634 u94 94),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4146 u32 32) u96 96),Z7753,(R u1 Z89 1)⟩,⟨Z1023,(R Z5577 u112 112),Z1023,Z1023⟩,⟨(R u38 Z2045 38),Z6540,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u63 Z3023 63),(R Z7216 u94 94),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u24 Z370 24),(R (R Z4827 u32 32) u96 96),(R u24 Z370 24),(R u24 Z370 24)⟩,⟨Z1273,Z5915,Z1273,Z1273⟩,⟨Z2358,Z6710,Z2358,Z2358⟩,⟨(R u127 Z3248 127),(R Z7332 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5140 u32 32) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1394,Z6166,Z1394,Z1394⟩,⟨Z2594,(R (R Z6831 u68 68) u94 94),Z2594,Z2594⟩,⟨Z3498,Z7467,Z3498,Z3498⟩⟩,⟨⟨Z864,Z5340,Z864,Z864⟩,⟨(R (R Z1736 u36 36) u42 42),Z6334,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u63 Z2826 63),Z7101,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3722,Z7653,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4378 u32 32) u96 96),Z7792,Z162⟩,⟨(R u24 Z1077 24),(R (R (R Z5659 u32 32) u96 96) u112 112),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R Z2135 u107 107),Z6568,(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨Z3124,(R Z7238 u94 94),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z440 65),(R Z4900 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1296,(R (R Z5988 u68 68) u94 94),Z1296,Z1296⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6752 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3266 63),Z7353,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z694,(R Z5208 u87 87),Z694,Z694⟩,⟨(R (R Z1444 u76 76) u124 124),Z6202,(R (R Z1444 u76 76) u124 124),(R (R Z1444 u76 76) u124 124)⟩,⟨Z2665,(R Z6861 u68 68),Z2665,Z2665⟩,⟨Z3553,(R Z7579 u94 94),Z3553,Z3553⟩⟩,⟨⟨Z913,(R Z5393 u112 112),Z913,Z913⟩,⟨(R (R u100 (R Z1867 u68 68) 100) u116 116),Z6426,(R (R u100 (R Z1867 u68 68) 100) u116 116),(R (R u100 (R Z1867 u68 68) 100) u116 116)⟩,⟨(R u24 Z2877 24),(R Z7120 u94 94),(R u24 Z2877 24),(R u24 Z2877 24)⟩,⟨Z3765,(R Z7685 u116 116),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3843,(R Z7710 u94 94),(R u1 Z18 1)⟩,⟨Z970,(R (R (R Z5456 u32 32) u87 87) u96 96),Z970,Z970⟩,⟨(R u38 Z1932 38),Z6480,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2946 113),Z7154,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u70 Z275 70),(R (R Z4552 u32 32) u96 96),Z7832,(R u70 Z275 70)⟩,⟨Z1148,(R (R Z5744 u32 32) u96 96),Z1148,Z1148⟩,⟨(R u106 Z2182 106),Z6626,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3190,Z7264,Z3190,Z3190⟩⟩,⟨⟨(R u106 Z492 106),(R Z4978 u76 76),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1329,(R Z6028 u68 68),Z1329,Z1329⟩,⟨(R u113 Z2530 113),(R Z6781 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3355,Z7422,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z745 79),(R Z5256 u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1505,(R Z6250 u94 94),Z1505,Z1505⟩,⟨Z2750,Z7044,Z2750,Z2750⟩,⟨Z3620,(R Z7615 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3880,Z7737,(R u1 Z37 1)⟩,⟨Z986,Z5520,Z986,Z986⟩,⟨Z2025,(R Z6519 u94 94),Z2025,Z2025⟩,⟨(R Z2990 u42 42),Z7190,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4788 u32 32) u96 96),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1235,(R Z5856 u107 107),Z1235,Z1235⟩,⟨Z2339,Z6670,Z2339,Z2339⟩,⟨Z3220,Z7298,Z3220,Z3220⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z5077 u32 32) u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1371,Z6136,Z1371,Z1371⟩,⟨(R u49 Z2547 49),(R Z6816 u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3458,(R Z7443 u94 94),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z5308 u112 112) u124 124),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6290,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2797,Z7075,Z2797,Z2797⟩,⟨Z3682,(R (R Z7640 u94 94) u116 116),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4210 u32 32) u96 96),(R Z7763 u116 116),(R u1 Z100 1)⟩,⟨Z1046,Z5585,Z1046,Z1046⟩,⟨(R u100 Z2063 100),Z6548,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u127 Z3057 127),Z7223,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u70 Z394 70),(R (R (R Z4853 u32 32) u96 96) u107 107),(R u70 Z394 70),(R u70 Z394 70)⟩,⟨Z1283,(R Z5960 u68 68),Z1283,Z1283⟩,⟨(R u38 Z2368 38),(R Z6735 u68 68),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3252 127),Z7336,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5145 u32 32) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1402,Z6174,Z1402,Z1402⟩,⟨(R u49 Z2598 49),(R (R (R Z6836 u68 68) u94 94) u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3506,Z7473,Z3506,Z3506⟩⟩,⟨⟨Z888,Z5351,Z888,Z888⟩,⟨Z1783,Z6344,Z1783,Z1783⟩,⟨(R u127 Z2840 127),Z7106,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3737,Z7663,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R Z4472 u32 32) u96 96),Z7801,(R Z167 u36 36)⟩,⟨Z1083,(R Z5700 u124 124),Z1083,Z1083⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6578,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u63 Z3128 63),(R Z7242 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4923 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1300,(R Z5996 u68 68),Z1300,Z1300⟩,⟨Z2478,(R Z6757 u68 68),Z2478,Z2478⟩,⟨(R u63 Z3272 63),Z7368,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u70 Z702 70),(R Z5221 u87 87),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1452,Z6210,Z1452,Z1452⟩,⟨(R Z2672 u36 36),(R (R Z6866 u68 68) u116 116),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3561,(R Z7586 u94 94),Z3561,Z3561⟩⟩,⟨⟨Z922,(R Z5412 u112 112),Z922,Z922⟩,⟨Z1885,Z6442,Z1885,Z1885⟩,⟨Z2899,(R Z7126 u94 94),Z2899,Z2899⟩,⟨Z3793,(R Z7689 u94 94),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R Z7716 u94 94),(R u65 Z22 65)⟩,⟨Z974,(R (R (R Z5461 u32 32) u87 87) u96 96),Z974,Z974⟩,⟨(R u38 Z1941 38),Z6490,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u113 Z2955 113),Z7168,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u70 Z285 70),(R (R Z4749 u76 76) u124 124),Z7851,(R u70 Z285 70)⟩,⟨(R u24 Z1186 24),(R (R (R (R Z5748 u32 32) u96 96) u112 112) u124 124),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2295,Z6638,Z2295,Z2295⟩,⟨Z3197,Z7274,Z3197,Z3197⟩⟩,⟨⟨(R u106 Z505 106),(R (R (R Z5007 u32 32) u76 76) u96 96),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R Z1336 u94 94),Z6108,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u113 Z2534 113),(R Z6786 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3412,Z7426,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5264 u32 32) u96 96) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1509,Z6260,Z1509,Z1509⟩,⟨(R u38 Z2761 38),Z7052,(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3637,Z7621,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3885,Z7741,(R u1 Z44 1)⟩,⟨Z990,(R (R Z5537 u32 32) u96 96),Z990,Z990⟩,⟨Z2030,(R Z6526 u94 94),Z2030,Z2030⟩,⟨(R u106 Z3001 106),Z7194,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4797 u124 124),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1257,(R Z5865 u112 112),Z1257,Z1257⟩,⟨Z2345,Z6694,Z2345,Z2345⟩,⟨(R Z3227 u94 94),Z7305,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5104 u32 32) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1381,Z6144,Z1381,Z1381⟩,⟨(R u49 Z2551 49),(R Z6821 u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3465,Z7449,Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5315 u87 87),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6306 u94 94),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2803 u102 102),Z7080,(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3697,Z7644,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4269 u32 32) u96 96),(R Z7767 u116 116),(R u65 Z128 65)⟩,⟨Z1058,(R (R Z5603 u32 32) u96 96),Z1058,Z1058⟩,⟨Z2083,(R Z6558 u116 116),Z2083,Z2083⟩,⟨Z3075,(R Z7227 u94 94),Z3075,Z3075⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R Z4857 u32 32) u96 96) u124 124),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1288,(R Z5968 u68 68),Z1288,Z1288⟩,⟨(R u106 Z2393 106),(R Z6741 u68 68),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3256 127),(R Z7343 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z671,Z5184,Z671,Z671⟩,⟨Z1409,Z6186,Z1409,Z1409⟩,⟨(R u113 Z2634 113),(R Z6841 u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3522,Z7485,Z3522,Z3522⟩⟩,⟨⟨Z903,(R Z5361 u124 124),Z903,Z903⟩,⟨(R u100 Z1798 100),(R Z6406 u94 94),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2859,Z7110,Z2859,Z2859⟩,⟨Z3756,Z7667,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4534 u32 32) u96 96),Z7813,(R u1 Z211 1)⟩,⟨(R u24 Z1091 24),(R Z5707 u124 124),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u106 Z2170 106),Z6594,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3153 127),(R Z7247 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z459,(R Z4932 u76 76),Z459,Z459⟩,⟨Z1304,(R Z6004 u68 68),Z1304,Z1304⟩,⟨(R u49 Z2511 49),(R Z6763 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3318,Z7379,Z3318,Z3318⟩⟩,⟨⟨(R u70 Z715 70),Z5227,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1470,(R Z6222 u116 116),Z1470,Z1470⟩,⟨(R u49 Z2706 49),(R Z6873 u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3579,Z7590,Z3579,Z3579⟩⟩,⟨⟨Z939,(R Z5417 u124 124),Z939,Z939⟩,⟨Z1913,(R Z6450 u94 94),Z1913,Z1913⟩,⟨(R (R Z2910 u88 88) u116 116),Z7130,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,⟨Z3799,(R Z7695 u94 94),Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3814,(R Z7701 u94 94),(R u1 Z4 1)⟩,⟨Z953,(R Z5430 u87 87),Z953,Z953⟩,⟨(R Z1922 u102 102),Z6460,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2920 49),Z7138,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R (R (R Z4540 u32 32) u96 96) u112 112),(R Z7820 u116 116),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u70 Z1121 70),(R (R Z5731 u32 32) u96 96),(R u70 Z1121 70),(R u70 Z1121 70)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6604,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u127 Z3165 127),Z7253,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z473,(R Z4938 u76 76),Z473,Z473⟩,⟨Z1316,(R (R Z6018 u68 68) u116 116),Z1316,Z1316⟩,⟨(R u49 Z2517 49),(R Z6771 u68 68),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3324,(R Z7395 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z731 15),Z5234,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1492,Z6232,Z1492,Z1492⟩,⟨(R u113 Z2732 113),(R (R Z6882 u68 68) u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3595,Z7596,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3864,(R Z7728 u94 94),(R u65 Z27 65)⟩,⟨Z979,(R (R Z5499 u87 87) u112 112),Z979,Z979⟩,⟨Z1978,(R Z6500 u94 94),Z1978,Z1978⟩,⟨Z2969,Z7173,Z2969,Z2969⟩⟩,⟨⟨(R (R u70 Z296 70) u102 102),Z4772,(R (R u70 Z296 70) u102 102),(R (R u70 Z296 70) u102 102)⟩,⟨(R u24 Z1195 24),(R (R Z5824 u107 107) u112 112),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2318,Z6650,Z2318,Z2318⟩,⟨Z3203,(R Z7287 u116 116),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5052 u76 76) u112 112) u124 124),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1343,Z6122,Z1343,Z1343⟩,⟨(R u113 Z2540 113),(R (R Z6807 u68 68) u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3432,(R Z7434 u94 94),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z755 79),Z5289,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1520,Z6272,Z1520,Z1520⟩,⟨Z2775,Z7067,Z2775,Z2775⟩,⟨Z3647,(R Z7631 u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4039,Z7750,(R u65 Z69 65)⟩,⟨(R (R Z1020 u68 68) u116 116),(R Z5562 u112 112),(R (R Z1020 u68 68) u116 116),(R (R Z1020 u68 68) u116 116)⟩,⟨Z2039,Z6534,Z2039,Z2039⟩,⟨(R Z3013 u124 124),Z7200,(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4815 u32 32) u96 96),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1265,(R Z5872 u124 124),Z1265,Z1265⟩,⟨Z2352,(R Z6704 u116 116),Z2352,Z2352⟩,⟨(R u63 Z3237 63),(R Z7329 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z643,(R (R Z5116 u32 32) u96 96),Z643,Z643⟩,⟨Z1390,(R Z6160 u116 116),Z1390,Z1390⟩,⟨(R u113 Z2576 113),(R Z6828 u68 68),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3493,Z7461,Z3493,Z3493⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5334 u107 107),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6316,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2811 63),Z7098,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3716,Z7650,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z149,(R (R (R Z4326 u32 32) u87 87) u96 96),(R Z7779 u116 116),Z149⟩,⟨(R Z1072 u87 87),(R Z5640 u107 107),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R u106 Z2115 106),Z6563,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z3095 u44 44),(R Z7235 u116 116),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u1 Z426 1),Z4897,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1293,(R Z5984 u68 68),Z1293,Z1293⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6748 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3263 127),(R (R Z7350 u94 94) u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z690,(R (R Z5197 u32 32) u96 96),Z690,Z690⟩,⟨(R (R Z1441 u76 76) u96 96),Z6196,(R (R Z1441 u76 76) u96 96),(R (R Z1441 u76 76) u96 96)⟩,⟨Z2654,(R Z6847 u68 68),Z2654,Z2654⟩,⟨Z3546,Z7576,Z3546,Z3546⟩⟩,⟨⟨Z908,(R (R Z5370 u32 32) u96 96),Z908,Z908⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6416,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2871,Z7117,Z2871,Z2871⟩,⟨Z3762,(R Z7682 u116 116),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3829,(R Z7705 u94 94),(R u1 Z9 1)⟩,⟨(R Z966 u87 87),(R (R (R Z5443 u32 32) u87 87) u96 96),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u38 Z1927 38),Z6470,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u49 Z2932 49),(R Z7149 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4548 u32 32) u96 96) u124 124),Z7829,(R u65 Z237 65)⟩,⟨(R u24 Z1133 24),(R (R (R (R Z5741 u32 32) u96 96) u107 107) u124 124),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨(R u106 Z2179 106),(R Z6620 u116 116),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3182,Z7257,Z3182,Z3182⟩⟩,⟨⟨(R Z484 u42 42),(R (R (R (R Z4955 u32 32) u76 76) u87 87) u96 96),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1323,(R Z6025 u68 68),Z1323,Z1323⟩,⟨(R u113 Z2526 113),(R Z6777 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3328,Z7413,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z742 79),(R Z5252 u107 107),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1496 u94 94),Z6244,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2743 113),Z7041,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3602,Z7611,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3875,(R Z7732 u94 94),(R u65 Z32 65)⟩,⟨(R u24 Z983 24),(R Z5507 u87 87),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2006,(R Z6511 u94 94),Z2006,Z2006⟩,⟨Z2987,Z7184,Z2987,Z2987⟩⟩,⟨⟨(R u15 Z308 15),Z4781,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R u24 Z1204 24) u32 32),(R Z5834 u112 112),(R (R u24 Z1204 24) u32 32),(R (R u24 Z1204 24) u32 32)⟩,⟨Z2330,(R Z6662 u116 116),Z2330,Z2330⟩,⟨Z3214,(R Z7291 u116 116),Z3214,Z3214⟩⟩,⟨⟨Z567,(R Z5069 u112 112),Z567,Z567⟩,⟨Z1366,Z6130,Z1366,Z1366⟩,⟨(R u49 Z2544 49),(R Z6812 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3451,(R Z7440 u94 94),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z760 15),(R Z5305 u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1553,(R Z6284 u116 116),Z1553,Z1553⟩,⟨Z2790,Z7072,Z2790,Z2790⟩,⟨Z3672,(R Z7635 u94 94),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4148 u32 32) u96 96),Z7755,(R u1 Z90 1)⟩,⟨Z1025,Z5578,Z1025,Z1025⟩,⟨(R u38 Z2046 38),Z6542,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u63 Z3024 63),Z7217,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4838 u32 32) u96 96),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1274,Z5918,Z1274,Z1274⟩,⟨(R u38 Z2362 38),Z6712,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3249 127),Z7333,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5142 u32 32) u96 96) u107 107),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1396,Z6168,Z1396,Z1396⟩,⟨(R u49 Z2595 49),(R (R Z6832 u68 68) u94 94),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3500,Z7470,Z3500,Z3500⟩⟩,⟨⟨Z885,(R (R Z5341 u32 32) u96 96),Z885,Z885⟩,⟨(R u106 (R u100 Z1752 100) 106),Z6336,(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨Z2829,Z7103,Z2829,Z2829⟩,⟨Z3724,Z7656,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4380 u32 32) u96 96),(R Z7794 u116 116),(R Z164 u36 36)⟩,⟨(R u24 Z1078 24),(R (R Z5660 u32 32) u96 96),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u108 (R u106 Z2163 106) 108),Z6570,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u63 Z3125 63),(R Z7239 u94 94),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4902,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1297,(R Z5990 u68 68),Z1297,Z1297⟩,⟨(R Z2475 u44 44),(R (R Z6753 u68 68) u94 94),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3267 63),Z7355,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z695 u6 6),(R Z5210 u87 87),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),Z6204,(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,⟨Z2669,(R Z6862 u68 68),Z2669,Z2669⟩,⟨Z3557,(R Z7581 u94 94),Z3557,Z3557⟩⟩,⟨⟨Z914,Z5394,Z914,Z914⟩,⟨Z1871,Z6434,Z1871,Z1871⟩,⟨(R u24 Z2878 24),(R Z7121 u94 94),(R u24 Z2878 24),(R u24 Z2878 24)⟩,⟨Z3767,(R Z7686 u116 116),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3847,(R Z7711 u94 94),(R u65 Z19 65)⟩,⟨(R u24 Z971 24),(R (R (R (R Z5458 u32 32) u87 87) u96 96) u107 107),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u38 Z1935 38),(R Z6482 u116 116),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u113 Z2947 113),(R Z7155 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u70 Z276 70),(R Z4735 u76 76),Z7842,(R u70 Z276 70)⟩,⟨Z1155,(R (R (R Z5745 u32 32) u96 96) u124 124),Z1155,Z1155⟩,⟨(R u106 Z2187 106),Z6628,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3194,Z7268,Z3194,Z3194⟩⟩,⟨⟨(R u106 Z495 106),(R (R (R Z4980 u32 32) u76 76) u96 96),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1330,Z6102,Z1330,Z1330⟩,⟨(R u113 Z2531 113),(R (R Z6782 u68 68) u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3357,(R Z7423 u94 94),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5260 u32 32) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1506,(R Z6252 u94 94),Z1506,Z1506⟩,⟨Z2753,Z7046,Z2753,Z2753⟩,⟨Z3632,Z7616,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,(R Z7738 u116 116),(R u1 Z38 1)⟩,⟨(R u24 Z987 24),(R (R Z5521 u32 32) u96 96),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2027,(R Z6520 u94 94),Z2027,Z2027⟩,⟨(R Z2991 u42 42),(R Z7191 u94 94),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u15 Z317 15),Z4791,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1236,(R (R Z5860 u107 107) u124 124),Z1236,Z1236⟩,⟨Z2342,Z6672,Z2342,Z2342⟩,⟨Z3224,Z7300,Z3224,Z3224⟩⟩,⟨⟨(R Z590 u44 44),(R Z5084 u112 112),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1375,Z6138,Z1375,Z1375⟩,⟨(R u49 Z2548 49),(R Z6817 u68 68),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3460,Z7445,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z767 15),(R Z5309 u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6292,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2800 u102 102),Z7076,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3684,(R Z7641 u94 94),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4211 u32 32) u96 96),Z7764,(R u1 Z104 1)⟩,⟨Z1048,(R (R Z5587 u32 32) u96 96),Z1048,Z1048⟩,⟨Z2066,Z6554,Z2066,Z2066⟩,⟨(R u127 Z3062 127),(R Z7224 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),(R (R Z4854 u32 32) u96 96),(R (R Z404 u68 68) u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨Z1285,(R Z5962 u68 68),Z1285,Z1285⟩,⟨(R u106 Z2380 106),(R Z6736 u68 68),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3253 127),Z7339,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5146 u32 32) u96 96) u124 124),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1403,Z6176,Z1403,Z1403⟩,⟨(R u49 Z2610 49),(R (R Z6837 u68 68) u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3517,Z7477,Z3517,Z3517⟩⟩,⟨⟨Z889,(R (R Z5352 u32 32) u96 96),Z889,Z889⟩,⟨(R Z1788 u36 36),Z6346,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2846 127),(R Z7107 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3738,(R Z7664 u116 116),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4522 u32 32) u96 96),Z7802,Z194⟩,⟨Z1085,Z5701,Z1085,Z1085⟩,⟨(R u106 Z2167 106),Z6580,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u63 Z3140 63),(R Z7244 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4924 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1301,(R Z5998 u68 68),Z1301,Z1301⟩,⟨(R Z2479 u44 44),(R Z6760 u68 68),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3292 127),Z7369,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u70 Z706 70),Z5222,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1453,Z6212,Z1453,Z1453⟩,⟨(R Z2673 u36 36),(R Z6867 u68 68),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3572,(R Z7587 u94 94),Z3572,Z3572⟩⟩,⟨⟨Z934,(R Z5414 u112 112),Z934,Z934⟩,⟨Z1886,Z6444,Z1886,Z1886⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z7127 u94 94),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,⟨Z3794,(R Z7690 u94 94),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3858,(R Z7717 u94 94),(R u65 Z23 65)⟩,⟨(R u24 Z975 24),(R (R (R (R Z5462 u32 32) u87 87) u96 96) u124 124),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u38 (R Z1947 u6 6) 38),Z6492,(R u38 (R Z1947 u6 6) 38),(R u38 (R Z1947 u6 6) 38)⟩,⟨(R u113 Z2956 113),Z7169,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u70 Z287 70),(R (R Z4757 u32 32) u96 96),(R Z7852 u116 116),(R u70 Z287 70)⟩,⟨(R u24 Z1188 24),(R (R (R Z5749 u32 32) u96 96) u112 112),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2300,Z6640,Z2300,Z2300⟩,⟨Z3198,(R Z7275 u116 116),Z3198,Z3198⟩⟩,⟨⟨(R Z506 u76 76),(R (R (R (R Z5008 u32 32) u76 76) u96 96) u112 112),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R Z1337 u94 94),Z6110,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u113 Z2535 113),(R Z6789 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3413,Z7427,Z3413,Z3413⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5265 u32 32) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1510,Z6262,Z1510,Z1510⟩,⟨(R u38 Z2767 38),Z7053,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3639,(R Z7627 u116 116),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3886,Z7742,(R u1 Z45 1)⟩,⟨Z998,(R (R (R Z5538 u32 32) u96 96) u112 112),Z998,Z998⟩,⟨(R u38 Z2032 38),(R Z6527 u94 94),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u106 Z3008 106),Z7195,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4799 u87 87),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1259,Z5867,Z1259,Z1259⟩,⟨Z2347,Z6696,Z2347,Z2347⟩,⟨(R Z3228 u94 94),Z7306,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z622 15),Z5110,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1382,Z6148,Z1382,Z1382⟩,⟨(R u113 Z2572 113),(R Z6822 u68 68),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3467,(R Z7450 u116 116),Z3467,Z3467⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5316 u32 32) u87 87) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6308 u94 94),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2804 u102 102),Z7081,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3699,Z7645,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4270 u32 32) u96 96),Z7768,(R u65 Z129 65)⟩,⟨Z1059,(R (R (R Z5604 u32 32) u96 96) u112 112),Z1059,Z1059⟩,⟨Z2099,(R Z6559 u116 116),Z2099,Z2099⟩,⟨Z3082,Z7228,Z3082,Z3082⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4858 u32 32) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1289,(R Z5970 u68 68),Z1289,Z1289⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6744 u68 68),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3257 127),(R Z7344 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z677,Z5186,Z677,Z677⟩,⟨Z1410,Z6188,Z1410,Z1410⟩,⟨(R u113 Z2635 113),(R Z6842 u68 68),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3524,(R Z7486 u116 116),Z3524,Z3524⟩⟩,⟨⟨Z904,(R (R Z5365 u32 32) u96 96),Z904,Z904⟩,⟨(R u100 Z1801 100),(R Z6408 u94 94),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2860,Z7111,Z2860,Z2860⟩,⟨Z3758,Z7669,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z4536 u32 32) u96 96),(R Z7815 u116 116),(R u1 Z212 1)⟩,⟨Z1094,(R (R (R Z5726 u32 32) u96 96) u107 107),Z1094,Z1094⟩,⟨(R u106 Z2171 106),Z6596,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3154 127),Z7248,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z460,(R (R Z4933 u76 76) u112 112),Z460,Z460⟩,⟨Z1305,(R Z6006 u68 68),Z1305,Z1305⟩,⟨(R u49 Z2512 49),(R Z6764 u68 68),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3319,(R Z7380 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R Z720 u94 94),(R Z5229 u107 107),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1471,(R Z6224 u116 116),Z1471,Z1471⟩,⟨(R u49 Z2707 49),(R (R Z6878 u68 68) u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3586,Z7591,Z3586,Z3586⟩⟩,⟨⟨Z940,(R Z5419 u87 87),Z940,Z940⟩,⟨Z1917,(R Z6452 u94 94),Z1917,Z1917⟩,⟨(R (R Z2911 u88 88) u116 116),Z7133,(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩,⟨Z3800,(R Z7696 u94 94),Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3816,(R (R Z7702 u94 94) u116 116),(R u1 Z5 1)⟩,⟨Z963,(R Z5431 u87 87),Z963,Z963⟩,⟨Z1923,Z6462,Z1923,Z1923⟩,⟨(R u49 Z2921 49),Z7143,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z4542 u32 32) u96 96),Z7822,(R u70 (R u65 Z227 65) 70)⟩,⟨(R (R Z1124 u88 88) u94 94),(R (R (R Z5738 u32 32) u96 96) u107 107),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6608,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u127 Z3166 127),(R Z7254 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4940 u76 76),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1317,(R (R Z6020 u68 68) u116 116),Z1317,Z1317⟩,⟨(R u49 Z2518 49),(R Z6773 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3325,(R Z7396 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5236 u32 32) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1493,Z6234,Z1493,Z1493⟩,⟨(R u113 Z2733 113),(R Z6883 u68 68),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3596,Z7601,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3866,(R Z7729 u94 94),(R u65 Z28 65)⟩,⟨Z980,(R Z5502 u87 87),Z980,Z980⟩,⟨Z2001,(R Z6504 u94 94),Z2001,Z2001⟩,⟨Z2976,Z7176,Z2976,Z2976⟩⟩,⟨⟨(R (R u70 Z297 70) u102 102),(R (R Z4773 u32 32) u96 96),(R (R u70 Z297 70) u102 102),(R (R u70 Z297 70) u102 102)⟩,⟨(R u24 Z1198 24),(R Z5828 u112 112),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2319,Z6652,Z2319,Z2319⟩,⟨Z3208,Z7288,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z550 79),Z5059,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1362,Z6124,Z1362,Z1362⟩,⟨Z2541,(R Z6808 u68 68),Z2541,Z2541⟩,⟨Z3434,(R Z7435 u94 94),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z757 79),(R Z5290 u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1521 u32 32),Z6278,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2781,Z7069,Z2781,Z2781⟩,⟨Z3649,Z7632,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4078 u32 32) u76 76) u96 96),(R Z7751 u116 116),(R u65 Z71 65)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),Z5563,(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨Z2040,Z6536,Z2040,Z2040⟩,⟨Z3018,Z7201,Z3018,Z3018⟩⟩,⟨⟨Z353,Z4818,Z353,Z353⟩,⟨Z1268,Z5890,Z1268,Z1268⟩,⟨(R u38 Z2356 38),(R Z6706 u116 116),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3241 63),Z7330,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5127 u32 32) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1392,Z6162,Z1392,Z1392⟩,⟨(R u113 Z2577 113),(R (R Z6829 u68 68) u94 94),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3495,(R Z7465 u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5336 u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6320,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2814 63),Z7099,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3719,Z7651,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z152,(R (R (R Z4328 u32 32) u87 87) u96 96),Z7780,Z152⟩,⟨(R Z1075 u87 87),(R Z5650 u124 124),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u106 Z2116 106),Z6564,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z3096 u44 44),Z7236,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4898 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1294,(R (R Z5986 u68 68) u94 94),Z1294,Z1294⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6749 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3264,(R Z7351 u94 94),Z3264,Z3264⟩⟩,⟨⟨(R Z692 u6 6),Z5205,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R (R Z1442 u96 96) u124 124),Z6198,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2656,(R Z6856 u68 68),Z2656,Z2656⟩,⟨Z3547,Z7577,Z3547,Z3547⟩⟩,⟨⟨Z911,(R (R (R Z5371 u32 32) u96 96) u124 124),Z911,Z911⟩,⟨(R u108 (R u100 Z1849 100) 108),Z6418,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u24 Z2872 24),(R Z7118 u94 94),(R u24 Z2872 24),(R u24 Z2872 24)⟩,⟨Z3763,Z7683,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3830,(R Z7708 u94 94),(R u1 Z12 1)⟩,⟨Z967,(R Z5451 u87 87),Z967,Z967⟩,⟨(R u38 Z1929 38),Z6472,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2940 113),Z7150,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4550 u32 32) u96 96),(R Z7830 u116 116),(R u65 Z238 65)⟩,⟨(R u24 Z1135 24),(R (R (R Z5742 u32 32) u96 96) u107 107),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨(R u106 Z2180 106),Z6622,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3184,Z7259,Z3184,Z3184⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z4958 u76 76) u87 87),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1324,(R Z6026 u68 68),Z1324,Z1324⟩,⟨(R u113 Z2527 113),(R Z6778 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3351,(R Z7420 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z743 79),(R Z5254 u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1497 u94 94),Z6246,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2744 113),(R Z7042 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3603,Z7612,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3878,Z7733,(R u65 Z34 65)⟩,⟨Z984,(R (R Z5510 u32 32) u96 96),Z984,Z984⟩,⟨Z2007,(R Z6512 u94 94),Z2007,Z2007⟩,⟨(R Z2988 u42 42),(R Z7185 u116 116),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u15 Z309 15),Z4783,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1205 24),(R Z5837 u124 124),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2331,(R Z6664 u116 116),Z2331,Z2331⟩,⟨Z3215,Z7292,Z3215,Z3215⟩⟩,⟨⟨Z576,Z5070,Z576,Z576⟩,⟨Z1369,Z6132,Z1369,Z1369⟩,⟨(R u49 Z2545 49),(R Z6814 u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3452,(R (R Z7441 u94 94) u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z762 15),Z5306,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6286,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2792,Z7073,Z2792,Z2792⟩,⟨Z3675,(R Z7636 u94 94),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4190,(R Z7756 u116 116),(R u1 Z91 1)⟩,⟨Z1044,(R Z5581 u112 112),Z1044,Z1044⟩,⟨Z2050,Z6544,Z2050,Z2050⟩,⟨(R u63 Z3025 63),Z7218,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z375 u6 6),Z4846,(R Z375 u6 6),(R Z375 u6 6)⟩,⟨Z1277,Z5951,Z1277,Z1277⟩,⟨(R u38 Z2363 38),(R Z6731 u68 68),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3250 127),Z7334,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5143 u32 32) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1397,Z6170,Z1397,Z1397⟩,⟨(R u49 Z2596 49),(R (R Z6833 u68 68) u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3501,(R Z7471 u116 116),Z3501,Z3501⟩⟩,⟨⟨Z886,(R Z5346 u107 107),Z886,Z886⟩,⟨(R u106 (R u100 Z1753 100) 106),(R Z6338 u116 116),(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨(R u127 Z2834 127),(R Z7104 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3733,Z7658,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4426 u32 32) u96 96),Z7799,(R Z165 u36 36)⟩,⟨(R u24 Z1080 24),(R (R (R Z5661 u32 32) u96 96) u124 124),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6572,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u63 Z3126 63),(R Z7240 u94 94),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4903 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1298,(R Z5992 u68 68),Z1298,Z1298⟩,⟨(R Z2476 u44 44),(R Z6754 u68 68),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3269 63),(R Z7359 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z696 u6 6),(R (R (R Z5211 u32 32) u87 87) u96 96),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R (R (R Z1446 u76 76) u96 96) u124 124),Z6206,(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R (R Z1446 u76 76) u96 96) u124 124)⟩,⟨(R Z2670 u36 36),(R Z6863 u68 68),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3559,(R Z7584 u94 94),Z3559,Z3559⟩⟩,⟨⟨Z915,(R Z5408 u112 112),Z915,Z915⟩,⟨(R u38 Z1873 38),Z6436,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2880,(R Z7124 u94 94),Z2880,Z2880⟩,⟨Z3773,Z7687,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3848,(R Z7714 u94 94),(R u65 Z20 65)⟩,⟨Z972,(R (R (R Z5459 u32 32) u87 87) u96 96),Z972,Z972⟩,⟨(R u38 Z1936 38),Z6486,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u113 Z2952 113),Z7156,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u70 Z281 70),(R Z4737 u76 76),(R Z7849 u116 116),(R u70 Z281 70)⟩,⟨(R u24 Z1183 24),(R (R Z5746 u32 32) u96 96),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R Z2212 u44 44),Z6630,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3195,(R Z7269 u116 116),Z3195,Z3195⟩⟩,⟨⟨(R u106 Z503 106),(R (R (R Z4991 u32 32) u76 76) u96 96),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1334,Z6104,Z1334,Z1334⟩,⟨(R u113 Z2532 113),(R Z6783 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3359,Z7424,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5262 u32 32) u96 96) u107 107),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1507,Z6254,Z1507,Z1507⟩,⟨(R u38 Z2756 38),(R Z7050 u116 116),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3633,Z7617,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3882,Z7739,(R u1 Z39 1)⟩,⟨(R u24 Z988 24),(R (R Z5534 u32 32) u96 96),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2028,(R (R Z6522 u94 94) u116 116),Z2028,Z2028⟩,⟨(R u106 Z2997 106),Z7192,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4795 u112 112),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1247,(R Z5863 u112 112),Z1247,Z1247⟩,⟨Z2343,(R Z6690 u116 116),Z2343,Z2343⟩,⟨(R Z3225 u94 94),Z7303,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R Z591 u44 44),(R Z5088 u87 87),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1376,Z6140,Z1376,Z1376⟩,⟨(R u49 Z2549 49),(R (R Z6818 u68 68) u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3463,Z7446,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z786 79),(R Z5310 u124 124),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6298,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2801,Z7078,Z2801,Z2801⟩,⟨Z3686,(R Z7642 u94 94),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4212 u32 32) u96 96),Z7765,(R u65 Z126 65)⟩,⟨Z1049,(R Z5592 u107 107),Z1049,Z1049⟩,⟨(R u100 Z2075 100),Z6556,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R (R Z3068 u107 107) u124 124),Z7225,(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨Z406,(R (R (R Z4855 u32 32) u96 96) u112 112),Z406,Z406⟩,⟨Z1286,(R Z5964 u68 68),Z1286,Z1286⟩,⟨(R u106 Z2381 106),(R (R Z6737 u68 68) u94 94),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3254 127),(R Z7340 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5147 u32 32) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1404,Z6182,Z1404,Z1404⟩,⟨(R u113 Z2632 113),(R (R Z6838 u68 68) u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3519,(R Z7483 u116 116),Z3519,Z3519⟩⟩,⟨⟨Z901,Z5358,Z901,Z901⟩,⟨(R Z1789 u36 36),Z6348,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2849 127),Z7108,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3739,Z7665,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4524 u32 32) u96 96),(R Z7805 u116 116),(R u1 Z206 1)⟩,⟨(R u24 Z1087 24),(R (R Z5703 u112 112) u124 124),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R u106 Z2168 106),Z6588,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3151 127),(R (R Z7245 u94 94) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4925 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1302,(R Z6000 u68 68),Z1302,Z1302⟩,⟨(R u49 Z2509 49),(R (R Z6761 u68 68) u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),Z7373,(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u70 Z708 70),Z5223,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1455,Z6218,Z1455,Z1455⟩,⟨Z2700,(R Z6868 u68 68),Z2700,Z2700⟩,⟨Z3575,Z7588,Z3575,Z3575⟩⟩,⟨⟨Z935,(R Z5415 u124 124),Z935,Z935⟩,⟨Z1891,Z6446,Z1891,Z1891⟩,⟨(R (R Z2908 u88 88) u116 116),Z7128,(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩,⟨Z3795,(R Z7693 u94 94),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3860,(R (R Z7720 u94 94) u116 116),(R u65 Z24 65)⟩,⟨(R u24 Z976 24),(R (R (R Z5463 u32 32) u87 87) u96 96),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u38 (R Z1948 u6 6) 38),(R Z6494 u94 94),(R u38 (R Z1948 u6 6) 38),(R u38 (R Z1948 u6 6) 38)⟩,⟨(R u113 Z2958 113),(R Z7170 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u70 Z290 70),(R Z4766 u124 124),(R u70 Z290 70),(R u70 Z290 70)⟩,⟨(R u24 Z1189 24),(R (R (R Z5750 u32 32) u96 96) u124 124),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2302,(R Z6642 u116 116),Z2302,Z2302⟩,⟨Z3199,Z7276,Z3199,Z3199⟩⟩,⟨⟨Z512,(R (R (R Z5009 u32 32) u76 76) u96 96),Z512,Z512⟩,⟨(R Z1339 u94 94),Z6112,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u113 Z2536 113),(R (R Z6790 u68 68) u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3417,Z7430,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5266 u32 32) u96 96) u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1517,Z6264,Z1517,Z1517⟩,⟨Z2768,Z7056,Z2768,Z2768⟩,⟨Z3641,Z7628,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z4006 u32 32) u96 96),Z7744,(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R Z1017 u68 68) u88 88),(R (R Z5539 u32 32) u96 96),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨(R u38 Z2033 38),(R Z6528 u94 94),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z3009,Z7196,Z3009,Z3009⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4802 u32 32) u87 87) u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1260,(R Z5868 u124 124),Z1260,Z1260⟩,⟨Z2348,Z6698,Z2348,Z2348⟩,⟨(R Z3229 u94 94),(R Z7321 u94 94),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z630 15),(R Z5111 u112 112),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1387,Z6154,Z1387,Z1387⟩,⟨(R u113 Z2573 113),(R Z6825 u68 68),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3488,Z7451,Z3488,Z3488⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5323 u87 87) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6310,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2805 u102 102),Z7095,(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3703,Z7646,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4271 u32 32) u96 96),Z7772,(R u65 Z130 65)⟩,⟨Z1069,(R (R Z5605 u32 32) u96 96),Z1069,Z1069⟩,⟨(R Z2104 u42 42),(R Z6560 u116 116),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3086,Z7230,Z3086,Z3086⟩⟩,⟨⟨(R u1 Z415 1),(R Z4879 u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1290,(R Z5978 u68 68),Z1290,Z1290⟩,⟨Z2401,(R (R Z6745 u68 68) u116 116),Z2401,Z2401⟩,⟨(R u127 Z3258 127),(R Z7345 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z678,(R Z5187 u112 112),Z678,Z678⟩,⟨Z1414,(R Z6190 u94 94),Z1414,Z1414⟩,⟨(R u113 Z2636 113),(R Z6844 u68 68),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3525,Z7488,Z3525,Z3525⟩⟩,⟨⟨Z905,(R (R (R Z5367 u32 32) u96 96) u107 107),Z905,Z905⟩,⟨Z1810,Z6410,Z1810,Z1810⟩,⟨(R u24 Z2863 24),Z7114,(R u24 Z2863 24),(R u24 Z2863 24)⟩,⟨Z3759,(R Z7670 u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z4537 u32 32) u96 96) u112 112),(R Z7816 u116 116),(R u1 Z213 1)⟩,⟨(R u70 Z1108 70),(R (R (R Z5728 u32 32) u96 96) u112 112),(R u70 Z1108 70),(R u70 Z1108 70)⟩,⟨(R u106 Z2172 106),Z6598,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3162 127),Z7249,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z462,(R Z4934 u76 76),Z462,Z462⟩,⟨Z1306,(R Z6008 u68 68),Z1306,Z1306⟩,⟨(R u49 Z2514 49),(R Z6767 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3320,Z7381,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z726 15),Z5230,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1473,Z6226,Z1473,Z1473⟩,⟨(R u49 Z2719 49),(R Z6879 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3589,Z7593,Z3589,Z3589⟩⟩,⟨⟨Z941,(R (R (R Z5420 u32 32) u87 87) u96 96),Z941,Z941⟩,⟨(R Z1918 u102 102),Z6454,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2912,(R Z7134 u116 116),Z2912,Z2912⟩,⟨Z3810,(R Z7697 u94 94),Z3810,Z3810⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3820,(R Z7703 u94 94),(R u1 Z6 1)⟩,⟨(R Z964 u87 87),(R (R (R Z5432 u32 32) u87 87) u96 96),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u38 Z1925 38),Z6464,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u49 Z2927 49),Z7144,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4544 u32 32) u96 96),(R Z7827 u116 116),(R u65 Z232 65)⟩,⟨(R u24 Z1130 24),(R (R (R (R Z5739 u32 32) u96 96) u107 107) u112 112),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6616,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3175,Z7255,Z3175,Z3175⟩⟩,⟨⟨(R Z482 u42 42),(R (R (R Z4941 u32 32) u76 76) u96 96),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1318,(R Z6022 u68 68),Z1318,Z1318⟩,⟨(R u49 Z2524 49),(R Z6775 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3326,Z7397,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z735 15),(R Z5241 u107 107),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1494 u94 94),Z6236,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2738 113),Z7038,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3598,Z7604,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3868,(R (R Z7730 u94 94) u116 116),(R u65 Z29 65)⟩,⟨(R u24 Z981 24),(R (R (R Z5504 u87 87) u112 112) u124 124),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2002,(R Z6508 u94 94),Z2002,Z2002⟩,⟨Z2978,(R Z7177 u94 94),Z2978,Z2978⟩⟩,⟨⟨(R (R u70 Z298 70) u102 102),Z4776,(R (R u70 Z298 70) u102 102),(R (R u70 Z298 70) u102 102)⟩,⟨(R u24 Z1201 24),(R Z5832 u112 112),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2326,Z6658,Z2326,Z2326⟩,⟨Z3209,Z7289,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5062 u32 32) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1363,(R Z6126 u94 94),Z1363,Z1363⟩,⟨(R u49 Z2542 49),(R Z6810 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3437,(R Z7436 u94 94),Z3437,Z3437⟩⟩,⟨⟨Z758,(R Z5300 u107 107),Z758,Z758⟩,⟨(R Z1522 u32 32),Z6280,(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨Z2783,Z7070,Z2783,Z2783⟩,⟨Z3651,(R Z7633 u94 94),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4080 u32 32) u76 76) u96 96),Z7752,Z88⟩,⟨(R (R (R Z1022 u68 68) u88 88) u116 116),(R Z5574 u107 107),(R (R (R Z1022 u68 68) u88 88) u116 116),(R (R (R Z1022 u68 68) u88 88) u116 116)⟩,⟨(R u38 Z2044 38),Z6538,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u63 Z3019 63),Z7215,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4820 u107 107),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1271,Z5891,Z1271,Z1271⟩,⟨(R u38 Z2357 38),(R Z6708 u116 116),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3247 63),Z7331,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z646 79),Z5137,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1393,Z6164,Z1393,Z1393⟩,⟨(R Z2593 u116 116),(R (R Z6830 u68 68) u94 94),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3496,Z7466,Z3496,Z3496⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5339,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1712,Z6326,Z1712,Z1712⟩,⟨(R u63 Z2821 63),Z7100,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3721,Z7652,Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z158,(R Z4349 u87 87),Z7781,Z158⟩,⟨Z1076,(R (R (R Z5657 u32 32) u96 96) u107 107),Z1076,Z1076⟩,⟨(R u106 Z2119 106),Z6566,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R Z3097 u44 44),Z7237,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4899 u112 112) u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1295,(R (R Z5987 u68 68) u94 94),Z1295,Z1295⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6751 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3265 63),(R Z7352 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z693 u6 6),Z5207,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),Z6200,(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨Z2658,(R Z6859 u68 68),Z2658,Z2658⟩,⟨Z3551,(R Z7578 u94 94),Z3551,Z3551⟩⟩,⟨⟨Z912,(R (R Z5372 u32 32) u96 96),Z912,Z912⟩,⟨(R u108 (R u100 Z1855 100) 108),Z6420,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R u24 Z2875 24),(R Z7119 u94 94),(R u24 Z2875 24),(R u24 Z2875 24)⟩,⟨Z3764,Z7684,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3842,(R (R Z7709 u94 94) u116 116),(R u1 Z14 1)⟩,⟨(R Z969 u87 87),(R Z5453 u87 87),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u38 Z1930 38),Z6478,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2943 113),Z7151,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4551 u32 32) u96 96),(R Z7831 u116 116),(R u65 Z239 65)⟩,⟨(R u24 Z1136 24),(R (R (R Z5743 u32 32) u96 96) u112 112),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨(R u106 Z2181 106),Z6624,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3188,Z7263,Z3188,Z3188⟩⟩,⟨⟨Z491,(R (R (R Z4968 u32 32) u76 76) u96 96),Z491,Z491⟩,⟨Z1328,(R Z6027 u68 68),Z1328,Z1328⟩,⟨(R u113 Z2529 113),(R Z6780 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3352,Z7421,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z744 79),Z5255,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1499,Z6248,Z1499,Z1499⟩,⟨(R u113 Z2745 113),Z7043,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3613,Z7614,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z35,Z3879,Z7734,Z35⟩,⟨Z985,(R Z5515 u107 107),Z985,Z985⟩,⟨Z2024,(R Z6518 u94 94),Z2024,Z2024⟩,⟨(R Z2989 u42 42),Z7186,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u15 Z314 15),Z4786,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R (R u24 Z1208 24) u32 32),(R (R Z5853 u107 107) u112 112),(R (R u24 Z1208 24) u32 32),(R (R u24 Z1208 24) u32 32)⟩,⟨Z2338,Z6668,Z2338,Z2338⟩,⟨Z3217,(R Z7296 u94 94),Z3217,Z3217⟩⟩,⟨⟨Z579,Z5072,Z579,Z579⟩,⟨Z1370,Z6134,Z1370,Z1370⟩,⟨(R u49 Z2546 49),(R (R Z6815 u68 68) u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3456,(R Z7442 u94 94),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z763 15),(R Z5307 u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6288,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2794,Z7074,Z2794,Z2794⟩,⟨Z3680,(R Z7639 u94 94),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4209 u32 32) u96 96),Z7758,(R u1 Z92 1)⟩,⟨Z1045,(R Z5583 u112 112),Z1045,Z1045⟩,⟨(R u100 Z2062 100),Z6546,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u63 Z3037 63),Z7220,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u70 Z383 70),(R (R Z4851 u32 32) u96 96),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1282,(R Z5958 u68 68),Z1282,Z1282⟩,⟨Z2364,(R Z6732 u68 68),Z2364,Z2364⟩,⟨(R u127 Z3251 127),Z7335,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5144 u32 32) u96 96) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1398,Z6172,Z1398,Z1398⟩,⟨(R u49 Z2597 49),(R (R Z6835 u68 68) u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3505,Z7472,Z3505,Z3505⟩⟩,⟨⟨Z887,Z5349,Z887,Z887⟩,⟨Z1765,Z6342,Z1765,Z1765⟩,⟨(R u127 Z2837 127),Z7105,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3735,Z7660,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z4470 u32 32) u96 96),(R Z7800 u116 116),(R Z166 u36 36)⟩,⟨Z1081,(R (R Z5662 u32 32) u96 96),Z1081,Z1081⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6574,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u63 Z3127 63),(R Z7241 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4910 u32 32) u76 76) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1299,(R Z5994 u68 68),Z1299,Z1299⟩,⟨(R Z2477 u44 44),(R Z6756 u68 68),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3270 63),Z7360,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z697 u6 6),(R (R Z5218 u87 87) u112 112),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1447,Z6208,Z1447,Z1447⟩,⟨(R Z2671 u36 36),(R Z6865 u68 68),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3560,(R (R Z7585 u94 94) u116 116),Z3560,Z3560⟩⟩,⟨⟨Z917,Z5411,Z917,Z917⟩,⟨(R u38 Z1875 38),(R Z6438 u116 116),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨Z2888,(R (R Z7125 u94 94) u116 116),Z2888,Z2888⟩,⟨Z3774,(R Z7688 u94 94),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3849,(R (R Z7715 u94 94) u116 116),(R u65 Z21 65)⟩,⟨Z973,(R (R (R (R Z5460 u32 32) u87 87) u96 96) u112 112),Z973,Z973⟩,⟨(R u38 Z1938 38),Z6488,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u113 Z2953 113),Z7157,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u70 Z284 70),(R (R (R Z4740 u32 32) u76 76) u96 96),(R Z7850 u116 116),(R u70 Z284 70)⟩,⟨(R u24 Z1185 24),(R (R (R Z5747 u32 32) u96 96) u112 112),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R Z2214 u44 44),Z6632,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3196,Z7270,Z3196,Z3196⟩⟩,⟨⟨(R u106 Z504 106),(R (R (R Z5004 u32 32) u76 76) u96 96),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R Z1335 u94 94),Z6106,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u113 Z2533 113),(R Z6785 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3395,Z7425,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5263 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1508,Z6256,Z1508,Z1508⟩,⟨Z2757,Z7051,Z2757,Z2757⟩,⟨Z3635,(R Z7620 u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3883,Z7740,(R u1 Z43 1)⟩,⟨(R u24 Z989 24),(R (R (R Z5536 u32 32) u96 96) u107 107),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2029,(R Z6525 u94 94),Z2029,Z2029⟩,⟨Z2998,Z7193,Z2998,Z2998⟩⟩,⟨⟨(R u15 Z320 15),Z4796,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1254,(R (R Z5864 u112 112) u124 124),Z1254,Z1254⟩,⟨Z2344,(R Z6692 u116 116),Z2344,Z2344⟩,⟨(R Z3226 u94 94),(R Z7304 u116 116),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z618,(R (R (R Z5091 u32 32) u87 87) u96 96),Z618,Z618⟩,⟨Z1377,Z6142,Z1377,Z1377⟩,⟨(R u49 Z2550 49),(R Z6819 u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3464,Z7447,Z3464,Z3464⟩⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),Z5311,(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6302,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2802 u102 102),(R Z7079 u116 116),(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3688,Z7643,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4254 u87 87),(R Z7766 u116 116),(R u65 Z127 65)⟩,⟨Z1057,(R (R Z5600 u32 32) u96 96),Z1057,Z1057⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z6557 u116 116),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨Z3073,Z7226,Z3073,Z3073⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4856 u32 32) u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1287,(R Z5966 u68 68),Z1287,Z1287⟩,⟨Z2384,(R Z6738 u68 68),Z2384,Z2384⟩,⟨(R u127 Z3255 127),Z7341,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z669,(R Z5180 u107 107),Z669,Z669⟩,⟨Z1408,Z6184,Z1408,Z1408⟩,⟨(R u113 Z2633 113),(R Z6840 u68 68),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3521,Z7484,Z3521,Z3521⟩⟩,⟨⟨Z902,(R Z5359 u112 112),Z902,Z902⟩,⟨(R u100 Z1797 100),Z6402,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2855 u87 87),Z7109,(R Z2855 u87 87),(R Z2855 u87 87)⟩,⟨Z3741,Z7666,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R (R Z4532 u32 32) u96 96) u107 107),(R Z7812 u116 116),(R u1 Z207 1)⟩,⟨(R u24 Z1089 24),(R Z5704 u112 112),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R u106 Z2169 106),(R Z6590 u116 116),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3152 127),(R Z7246 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z455,(R (R (R Z4926 u32 32) u76 76) u96 96),Z455,Z455⟩,⟨Z1303,(R Z6002 u68 68),Z1303,Z1303⟩,⟨(R u49 Z2510 49),(R Z6762 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3317,Z7375,Z3317,Z3317⟩⟩,⟨⟨(R u70 Z712 70),(R (R Z5224 u32 32) u96 96),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1456,Z6220,Z1456,Z1456⟩,⟨(R u49 Z2701 49),(R Z6870 u68 68),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3578,Z7589,Z3578,Z3578⟩⟩,⟨⟨Z938,Z5416,Z938,Z938⟩,⟨Z1911,Z6448,Z1911,Z1911⟩,⟨(R Z2909 u88 88),Z7129,(R Z2909 u88 88),(R Z2909 u88 88)⟩,⟨Z3797,(R (R Z7694 u94 94) u116 116),Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R Z7721 u94 94),(R u65 Z25 65)⟩,⟨(R u24 Z977 24),(R (R Z5484 u87 87) u112 112),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u38 (R Z1950 u6 6) 38),(R Z6496 u94 94),(R u38 (R Z1950 u6 6) 38),(R u38 (R Z1950 u6 6) 38)⟩,⟨Z2961,(R Z7171 u116 116),Z2961,Z2961⟩⟩,⟨⟨(R u70 Z294 70),Z4768,(R u70 Z294 70),(R u70 Z294 70)⟩,⟨(R u24 Z1192 24),(R (R Z5751 u32 32) u96 96),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2313,(R Z6644 u116 116),Z2313,Z2313⟩,⟨Z3200,Z7277,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R (R Z5010 u32 32) u76 76) u96 96) u124 124),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1340 u94 94),Z6118,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u113 Z2537 113),(R Z6791 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3418,(R Z7431 u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5267 u32 32) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1518,Z6268,Z1518,Z1518⟩,⟨(R u38 Z2769 38),(R Z7057 u94 94),(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3642,Z7629,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z4008 u32 32) u96 96),(R Z7745 u116 116),(R u70 (R u65 Z67 65) 70)⟩,⟨(R (R Z1018 u88 88) u116 116),(R (R (R Z5540 u32 32) u96 96) u124 124),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R u38 Z2034 38),(R Z6530 u94 94),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u106 Z3010 106),Z7198,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4805 u87 87),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1262,(R Z5870 u112 112),Z1262,Z1262⟩,⟨(R u38 Z2350 38),Z6700,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3232 63),Z7322,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z633 15),Z5112,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1388,Z6156,Z1388,Z1388⟩,⟨(R u113 Z2574 113),(R (R Z6826 u68 68) u116 116),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3489,Z7452,Z3489,Z3489⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5326 u87 87),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6312,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2806,(R Z7096 u94 94),Z2806,Z2806⟩,⟨Z3704,Z7648,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R Z4272 u32 32) u96 96),Z7775,(R Z139 u68 68)⟩,⟨(R Z1070 u87 87),(R (R (R Z5606 u32 32) u96 96) u124 124),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R Z2107 u42 42),Z6561,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3093,Z7231,Z3093,Z3093⟩⟩,⟨⟨(R u1 Z421 1),Z4880,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1291,(R Z5980 u68 68),Z1291,Z1291⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6746 u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3260 127),(R Z7346 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z683,Z5191,Z683,Z683⟩,⟨(R Z1415 u32 32),(R Z6192 u94 94),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2645 u116 116),(R (R Z6845 u68 68) u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3536,(R Z7567 u94 94),Z3536,Z3536⟩⟩,⟨⟨Z906,(R (R Z5368 u32 32) u96 96),Z906,Z906⟩,⟨(R Z1817 u107 107),Z6412,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u24 Z2866 24),(R Z7115 u116 116),(R u24 Z2866 24),(R u24 Z2866 24)⟩,⟨Z3760,Z7671,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R (R (R Z4538 u32 32) u96 96) u112 112),Z7817,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1109,(R (R Z5729 u32 32) u96 96),Z1109,Z1109⟩,⟨(R u108 (R u106 Z2173 106) 108),Z6600,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u127 Z3163 127),Z7250,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z470,(R (R Z4935 u76 76) u124 124),Z470,Z470⟩,⟨Z1307,(R Z6014 u68 68),Z1307,Z1307⟩,⟨(R u49 Z2515 49),(R (R Z6768 u68 68) u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3321,(R Z7392 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z727 15),(R Z5231 u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1490,Z6228,Z1490,Z1490⟩,⟨(R u113 Z2727 113),(R Z6880 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3591,(R Z7594 u116 116),Z3591,Z3591⟩⟩,⟨⟨Z951,(R (R Z5427 u87 87) u112 112),Z951,Z951⟩,⟨(R Z1919 u102 102),Z6456,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2914 49),Z7135,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3811,(R Z7698 u94 94),Z3811,Z3811⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38948 ok38948)
