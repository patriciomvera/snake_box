import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s36607 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424567) (lf 134152767569976) (lf 57349)) (node (lf 1319069) (lf 1008926176385433690) (lf 1319069) (lf 1319069)) (node (lf 57729259987013) (lf 864791188845625398) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846250187) (lf 127550597431391) (lf 16846250187) (lf 16846250187))) (node (node (lf 2885787659) (lf 3408225) (lf 14496399448) (lf 2885787659)) (node (lf 892941) (lf 927827290380107804) (lf 892941) (lf 892941)) (node (lf 12470404365078690807826) (lf 15033172040) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 13724936103172250681396) (lf 9127690248) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 3422724115) (lf 107212853018652) (lf 3422724115) (lf 3422724115)) (node (lf 16443154581) (lf 1008905279020367912) (lf 16443154581) (lf 16443154581)) (node (lf 53332555817037) (lf 1004410478170505224) (lf 53332555817037) (lf 53332555817037)) (node (lf 9445854497302006923448) (lf 97866467393556) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 3959644171) (lf 1135006073083625524) (lf 3959644171) (lf 3959644171)) (node (lf 16980074677) (lf 100067235512366) (lf 16980074677) (lf 16980074677)) (node (lf 1925315) (lf 1004410480989077554) (lf 1925315) (lf 1925315)) (node (lf 17249050873) (lf 7231952432688632627242) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1335435) (lf 3440961) (lf 7969903274725300846660) (lf 1335435)) (node (lf 434181) (lf 864770297587630096) (lf 434181) (lf 434181)) (node (lf 99740291233316286277107722) (lf 136351656640566) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584211047) (lf 81372987424776) (lf 7584211047) (lf 7584211047))) (node (node (lf 42333143965709) (lf 3244397) (lf 42333143965709) (lf 42333143965709)) (node (lf 8781505959233624260750) (lf 8855247889082935050268) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215052822) (lf 119860458373196) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1135043461982748852) (lf 6567806579146423091212) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1243008891726479364) (lf 1134996726765027356) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 135801968320663) (lf 1008908577555300392) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510733389981) (lf 1004400582834143244) (lf 121510733389981) (lf 121510733389981)) (node (lf 16846119099) (lf 111060607123476) (lf 16846119099) (lf 16846119099))) (node (node (lf 10478164982626875817996) (lf 927848738104918074) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1581247) (lf 138550143057966) (lf 1581247) (lf 1581247)) (node (lf 16443580645) (lf 1004418177973239864) (lf 16443580645) (lf 16443580645)) (node (lf 3326211) (lf 118758665027626) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9463472261) (lf 3457353) (lf 1044942872938086468) (lf 9463472261)) (node (lf 1035923583015338118) (lf 8264952072126085890064) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59929625469003) (lf 12885491776) (lf 59929625469003) (lf 59929625469003)) (node (lf 1974385) (lf 7231889363602151653384) (lf 1974385) (lf 1974385))) (node (node (lf 1171471) (lf 3424633) (lf 1171471) (lf 1171471)) (node (lf 63225878470707) (lf 8043699236229295472668) (lf 63225878470707) (lf 63225878470707)) (node (lf 66526426882121) (lf 138552290541646) (lf 66526426882121) (lf 66526426882121)) (node (lf 2039929) (lf 7969876222341210996748) (lf 2039929) (lf 2039929))) (node (node (lf 1499287) (lf 1597480) (lf 1499287) (lf 1499287)) (node (lf 66524816023593) (lf 123151745351720) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827035) (lf 1099000914021089292) (lf 1827035) (lf 1827035)) (node (lf 1056891) (lf 8560054953404329705510) (lf 1056891) (lf 1056891))) (node (node (lf 8117288054694580748428) (lf 117660831105096) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 614467) (lf 918833285130944564) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 13288333382) (lf 16577781927) (lf 16577781927)) (node (lf 3391773) (lf 891810590002561074) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355835527) (lf 3424599) (lf 120959835799626) (lf 13355835527)) (node (lf 3959775243) (lf 113259361976336) (lf 3959775243) (lf 3959775243)) (node (lf 120960037978252) (lf 9150593972437638709312) (lf 120960037978252) (lf 120960037978252)) (node (lf 16577896691) (lf 828737105475076104) (lf 16577896691) (lf 16577896691))) (node (node (lf 10035172900632860393480) (lf 3408255) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 7852171315) (lf 9298275991627431346204) (lf 7852171315) (lf 7852171315)) (node (lf 104576584825608357357895706) (lf 9150593986731289870426) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905775456441) (lf 134149814779916) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12416360585) (lf 11677491246) (lf 12416360585) (lf 12416360585)) (node (lf 11585104751532957909018) (lf 15033172008) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 843877) (lf 1004411579695415334) (lf 843877) (lf 843877)) (node (lf 2023647) (lf 891803992932794406) (lf 2023647) (lf 2023647))) (node (node (lf 1269903) (lf 1008919579315667022) (lf 1269903) (lf 1269903)) (node (lf 125357547602052) (lf 117659824472116) (lf 125357547602052) (lf 125357547602052)) (node (lf 108807751488355205353373736) (lf 14967046232) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3424553) (lf 8117450199120411656248) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 155659) (lf 3178809) (lf 8560262128882793775160) (lf 155659)) (node (lf 1581217) (lf 1080987066810892384) (lf 1581217) (lf 1581217)) (node (lf 57729259986953) (lf 8265006136212335362102) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727060930667) (lf 6272523563778688778248) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10403029131) (lf 3514795) (lf 134155183489116) (lf 10403029131)) (node (lf 11142328850567594852366) (lf 1080949679992406044) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 133605361377491) (lf 1117010363385823304) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104933028083) (lf 8560280116893024223240) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10134659219) (lf 878304192388087836) (lf 10134659219) (lf 10134659219)) (node (lf 65424633258007) (lf 100060390408232) (lf 65424633258007) (lf 65424633258007)) (node (lf 51133398229021) (lf 14966390792) (lf 51133398229021) (lf 51133398229021)) (node (lf 8389615675) (lf 101165002326036) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550643867) (lf 864791194952532022) (lf 12550643867) (lf 12550643867)) (node (lf 16980123805) (lf 8265006131814288850990) (lf 16980123805) (lf 16980123805)) (node (lf 8929278100447367282850) (lf 11946156082) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249018097) (lf 828755797172748330) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 118760409858116) (lf 7158066364012550996100)) (node (lf 30239724216359) (lf 1008885487810969616) (lf 30239724216359) (lf 30239724216359)) (node (lf 129207314784459) (lf 9150449853951027707962) (lf 129207314784459) (lf 129207314784459)) (node (lf 7449927759) (lf 6567788562548890320904) (lf 7449927759) (lf 7449927759))) (node (node (lf 112709673787531) (lf 3441009) (lf 112709673787531) (lf 112709673787531)) (node (lf 16174817425) (lf 8264961085922410414108) (lf 16174817425) (lf 16174817425)) (node (lf 135804250415303) (lf 138552156323916) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986667575) (lf 93467883945996) (lf 7986667575) (lf 7986667575))) (node (node (lf 1243022086335799300) (lf 107214463729704) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 9076653869361651826838) (lf 927847081589604392) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103322218653) (lf 1004410478438940684) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792889672658419804) (lf 127553281785876) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10537361557) (lf 1135014320964337722) (lf 10537361557) (lf 10537361557)) (node (lf 1581121) (lf 100067638165556) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 1099000916973879352) (lf 1892455) (lf 1892455)) (node (lf 3326217) (lf 134151828045866) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221601413) (lf 3244363) (lf 115462009143366) (lf 13221601413)) (node (lf 2751782921) (lf 100065222246416) (lf 2751782921) (lf 2751782921)) (node (lf 51132458639373) (lf 8265060184905422045248) (lf 51132458639373) (lf 51132458639373)) (node (lf 1657395039200723052) (lf 8117333079141820743688) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 5301985295) (lf 3539321) (lf 5301985295) (lf 5301985295)) (node (lf 133602945179827) (lf 117658213859356) (lf 133602945179827) (lf 133602945179827)) (node (lf 1549304248486510664) (lf 136353804124246) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 66528306077785) (lf 108861046964236) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12282159239) (lf 119859854393384) (lf 12282159239) (lf 12282159239)) (node (lf 136901614297269) (lf 927853678659469352) (lf 136901614297269) (lf 136901614297269)) (node (lf 12987084341976450695256) (lf 882810540257738772) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 974959) (lf 801732000385220646) (lf 974959) (lf 974959))) (node (node (lf 221207) (lf 136352529055816) (lf 221207) (lf 221207)) (node (lf 1663171) (lf 1008905279020531764) (lf 1663171) (lf 1663171)) (node (lf 66527500755017) (lf 122608834936902) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359007) (lf 127555295051826) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7305658333200028598407) (lf 3211609) (lf 9002983996548232970314) (lf 7305658333200028598407)) (node (lf 102816082649227) (lf 136349106503696) (lf 102816082649227) (lf 102816082649227)) (node (lf 12322848423038629232654) (lf 927853678659469384) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16577880275) (lf 7969876220142187741192) (lf 16577880275) (lf 16577880275))) (node (node (lf 1224996691971768328) (lf 89619861667856) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 64325255864341) (lf 95662343831592) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003542139083) (lf 9298240000213807661152) (lf 138003542139083) (lf 138003542139083)) (node (lf 141303956283577) (lf 8560280119092047478796) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14563942537) (lf 878301994975412276) (lf 14563942537) (lf 14563942537)) (node (lf 16845856947) (lf 1008923970718318632) (lf 16845856947) (lf 16845856947)) (node (lf 942187) (lf 1004418176765280294) (lf 942187) (lf 942187)) (node (lf 9445859000902036996286) (lf 127554489745446) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1564823) (lf 14362894422) (lf 1564823) (lf 1564823)) (node (lf 98531217821735768226848834) (lf 136351522422836) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1117024664621465828) (lf 15571083368) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3408175) (lf 108863999754296) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 1044936275868319800) (lf 1204357)) (node (lf 15101075617) (lf 1117024662070427760) (lf 15101075617) (lf 15101075617)) (node (lf 57730333745161) (lf 1008906378532159542) (lf 57730333745161) (lf 57730333745161)) (node (lf 7584194661) (lf 76974940848136) (lf 7584194661) (lf 7584194661))) (node (node (lf 13624270987) (lf 3260771) (lf 9002984000946279481426) (lf 13624270987)) (node (lf 16040452267) (lf 6862999529118679597084) (lf 16040452267) (lf 16040452267)) (node (lf 1089988771729391762) (lf 1080987063388209224) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 139104933028021) (lf 666609717912698892) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12013723795) (lf 10940022812) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 963870381587218472) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057693) (lf 1044909887320743944) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599027) (lf 107762072190996) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550627467) (lf 13087719478) (lf 12550627467) (lf 12550627467)) (node (lf 1135012671697354908) (lf 1008901980485648430) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 7047258181) (lf 105015306715186) (lf 7047258181) (lf 7047258181)) (node (lf 17248952513) (lf 7969876238833885413418) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 73733) (lf 3260741) (lf 134153572876356) (lf 73733)) (node (lf 56628540203047) (lf 6862999522521609830416) (lf 56628540203047) (lf 56628540203047)) (node (lf 8043708269824413548682) (lf 112162668904506) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194319) (lf 91268592222216) (lf 16175194319) (lf 16175194319))) (node (node (lf 112710479126669) (lf 3539313) (lf 112710479126669) (lf 112710479126669)) (node (lf 131954281660560) (lf 9150449837458353291292) (lf 131954281660560) (lf 131954281660560)) (node (lf 9076798002144061571270) (lf 9298140910026889052236) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130775) (lf 97865930522636) (lf 16712130775) (lf 16712130775))) (node (node (lf 12147990677) (lf 105564055535656) (lf 12147990677) (lf 12147990677)) (node (lf 31339772813353) (lf 1080969471201902632) (lf 31339772813353) (lf 31339772813353)) (node (lf 1135030266232520860) (lf 9396019212) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139105067245789) (lf 8117540251321749930004) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 88521223348365) (lf 13087801408) (lf 88521223348365) (lf 88521223348365)) (node (lf 1441222253865320480) (lf 8264979113515059462196) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 6912794663) (lf 945863686705791044) (lf 6912794663) (lf 6912794663)) (node (lf 3457297) (lf 1044928579286925354) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2617319431) (lf 3490127) (lf 13288439878) (lf 2617319431)) (node (lf 57727112241161) (lf 105562780467216) (lf 57727112241161) (lf 57727112241161)) (node (lf 112713566560397) (lf 9150512907644345892928) (lf 112713566560397) (lf 112713566560397)) (node (lf 17248952553) (lf 97865662087176) (lf 17248952553) (lf 17248952553))) (node (node (lf 13892722831) (lf 3391869) (lf 13892722831) (lf 13892722831)) (node (lf 8929043885775664726162) (lf 136349911810076) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16711950553) (lf 138553095848026) (lf 16711950553) (lf 16711950553)) (node (lf 113643749955258445950943320) (lf 111060070252556) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12416376981) (lf 131954482479144) (lf 12416376981) (lf 12416376981)) (node (lf 12953526453) (lf 1008918473160097832) (lf 12953526453) (lf 12953526453)) (node (lf 12987084341976450662432) (lf 12819005460) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2105583) (lf 828753598149492774) (lf 2105583) (lf 2105583))) (node (node (lf 516111) (lf 13691805772) (lf 516111) (lf 516111)) (node (lf 11953832472922519257092) (lf 7896125296833490157620) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66528037642281) (lf 1004421477716131914) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195173) (lf 8560262125584258891826) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9740205138888510980100) (lf 3391835) (lf 1098989367538319434) (lf 9740205138888510980100)) (node (lf 837765199679471754) (lf 9298167898639304491024) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 113813078204559) (lf 1080976068271767624) (lf 113813078204559) (lf 113813078204559)) (node (lf 16309182643) (lf 7969885227341442498568) (lf 16309182643) (lf 16309182643))) (node (node (lf 88520417976457) (lf 819744752043212816) (lf 88520417976457) (lf 88520417976457)) (node (lf 101716973740181) (lf 819754091852234792) (lf 101716973740181) (lf 101716973740181)) (node (lf 138003407855771) (lf 1004384089891045384) (lf 138003407855771) (lf 138003407855771)) (node (lf 141303956185305) (lf 6272640663966070390804) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 972865490509791368) (lf 927840490224205876) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 102816351084699) (lf 1117015860944044072) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990885) (lf 1004413778987139114) (lf 1990885) (lf 1990885)) (node (lf 8658067553) (lf 972868786225610790) (lf 8658067553) (lf 8658067553))) (node (node (lf 8191210140627507527822) (lf 15033983072) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 98531217821735768159698950) (lf 8855419039062914973748) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136355549880548) (lf 16376127604) (lf 136355549880548) (lf 136355549880548)) (node (lf 3522863) (lf 7969903268128231079992) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1204359) (lf 3522875) (lf 7969885260326791331908) (lf 1204359)) (node (lf 434217) (lf 702640711539064848) (lf 434217) (lf 434217)) (node (lf 50033081294923) (lf 113261912113206) (lf 50033081294923) (lf 50033081294923)) (node (lf 8389501005) (lf 630578721870413832) (lf 8389501005) (lf 8389501005))) (node (node (lf 7453250302387237781643) (lf 3211625) (lf 1098997064119713880) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 7600869292068403839004) (lf 96218744414351) (lf 96218744414351)) (node (lf 48934106587207) (lf 1135039055815114824) (lf 48934106587207) (lf 48934106587207)) (node (lf 9298276040563618513076) (lf 91268860657676) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14161436819) (lf 1008913529384468508) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669479) (lf 864793387331960872) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709890977997) (lf 860268902083624972) (lf 123709890977997) (lf 123709890977997)) (node (lf 16846315739) (lf 108861583835156) (lf 16846315739) (lf 16846315739))) (node (node (lf 1286173) (lf 1116992774085738550) (lf 1286173) (lf 1286173)) (node (lf 532543) (lf 119858445107246) (lf 532543) (lf 532543)) (node (lf 893029) (lf 1004411580903374904) (lf 893029) (lf 893029)) (node (lf 3187075) (lf 8560181056392919564330) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 3211591) (lf 972885278900027460) (lf 4630618117)) (node (lf 10847144912192706764806) (lf 7600869285471334072336) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1679437) (lf 131953878499386) (lf 1679437) (lf 1679437)) (node (lf 16040911055) (lf 747672312182259720) (lf 16040911055) (lf 16040911055))) (node (node (lf 918813498284261508) (lf 3342709) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 32439284441139) (lf 1008892084880998428) (lf 32439284441139) (lf 32439284441139)) (node (lf 9076798001593970114710) (lf 117661569302606) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 828739304498331660) (lf 16577781975) (lf 16577781975))) (node (node (lf 3691175955) (lf 112163272884264) (lf 3691175955) (lf 3691175955)) (node (lf 66524279136297) (lf 113254932742184) (lf 66524279136297) (lf 66524279136297)) (node (lf 778331) (lf 1004421473555382284) (lf 778331) (lf 778331)) (node (lf 17249050869) (lf 9003056024455457079316) (lf 17249050869) (lf 17249050869))) (node (node (lf 10537312397) (lf 1135012670153392192) (lf 10537312397) (lf 10537312397)) (node (lf 17248559289) (lf 7527136372163099492404) (lf 17248559289) (lf 17248559289)) (node (lf 15638257831) (lf 122608700719172) (lf 15638257831) (lf 15638257831)) (node (lf 3277077) (lf 828760195219259442) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10134560903) (lf 3277139) (lf 9002983994349209714758) (lf 10134560903)) (node (lf 57728185999369) (lf 918813493921644560) (lf 57728185999369) (lf 57728185999369)) (node (lf 990904631520952460) (lf 131954281152576) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7852679251) (lf 7305739390291907379208) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892706439) (lf 3506557) (lf 13892706439) (lf 13892706439)) (node (lf 3825639475) (lf 9298140883638609985564) (lf 3825639475) (lf 3825639475)) (node (lf 51133398278171) (lf 136355548954736) (lf 51133398278171) (lf 51133398278171)) (node (lf 136905775554793) (lf 118756651761676) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14564139159) (lf 878300895061114926) (lf 14564139159) (lf 14564139159)) (node (lf 1116998273120780468) (lf 13825065000) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1013431976714764448) (lf 1004421474092253204) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 2056431) (lf 7969876236634862157862) (lf 2056431) (lf 2056431))) (node (node (lf 1319055) (lf 1080976071694614604) (lf 1319055) (lf 1319055)) (node (lf 125907840311429) (lf 113261777895476) (lf 125907840311429) (lf 125907840311429)) (node (lf 108807751488355205487820840) (lf 14094426194) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3326245) (lf 7305793459875714990136) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9731907719) (lf 3277149) (lf 14093746258) (lf 9731907719)) (node (lf 8633913991695749628042) (lf 837755296490520604) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1071978770998018190) (lf 1080977167783411784) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68727597867109) (lf 115457848393736) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 720655664502898824) (lf 918841536031588368) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 134702322573461) (lf 927840484519739432) (lf 134702322573461) (lf 134702322573461)) (node (lf 9224371956933029675162) (lf 1004400582565707784) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445854497302812360920) (lf 765693307761541140) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 972878685320413320) (lf 1008905283517022260) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12953542837) (lf 1135043453861691432) (lf 12953542837) (lf 12953542837)) (node (lf 1990887) (lf 1004421475568648234) (lf 1990887) (lf 1990887)) (node (lf 8658034753) (lf 9003056034351061729318) (lf 8658034753) (lf 8658034753))) (node (node (lf 6509830173) (lf 981902379597906006) (lf 6509830173) (lf 6509830173)) (node (lf 1035941177349128326) (lf 9298239976024551850036) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315742763) (lf 122609640243282) (lf 7315742763) (lf 7315742763)) (node (lf 3309875) (lf 118759604551736) (lf 3309875) (lf 3309875)))))) (node (node (node (node (node (lf 90117) (lf 3473719) (lf 7969939296925250109496) (lf 90117)) (node (lf 10805813393) (lf 1080983768276009050) (lf 10805813393) (lf 10805813393)) (node (lf 40136939708425) (lf 7527136373262611120182) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846250155) (lf 134155384815724) (lf 16846250155) (lf 16846250155))) (node (node (lf 5033271307) (lf 3440993) (lf 134154915053656) (lf 5033271307)) (node (lf 164933992267788) (lf 10469310492) (lf 164933992267788) (lf 164933992267788)) (node (lf 12470512451469747699730) (lf 16107044936) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13724918087124272316468) (lf 134149546344456) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 5570207763) (lf 878297595318222876) (lf 5570207763) (lf 5570207763)) (node (lf 1098979476296319124) (lf 1080962874132037672) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 68725987057755) (lf 1004411577682149384) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445854496202495295672) (lf 7969795161945964691476) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 6107389979) (lf 1135006070465912884) (lf 6107389979) (lf 6107389979)) (node (lf 16980074653) (lf 102266258800686) (lf 16980074653) (lf 16980074653)) (node (lf 1925283) (lf 1004411580500721714) (lf 1925283) (lf 1925283)) (node (lf 17249050865) (lf 101166478721066) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1597579) (lf 3473729) (lf 8117477227315245695044) (lf 1597579)) (node (lf 827445) (lf 79169669365776) (lf 827445) (lf 827445)) (node (lf 120410416455883) (lf 8855401025763917086774) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584211023) (lf 666607518889443336) (lf 7584211023) (lf 7584211023))) (node (node (lf 5167521805) (lf 3285391) (lf 5167521805) (lf 5167521805)) (node (lf 12953444497) (lf 9297969746852769595420) (lf 12953444497) (lf 12953444497)) (node (lf 119311441748167) (lf 123158993305676) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023543) (lf 6789167508031340363788) (lf 2023543) (lf 2023543))) (node (node (lf 1243022086335799314) (lf 1135014318951071772) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 7010591510958326464662) (lf 1116994970222805032) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103053766813) (lf 860288693293219852) (lf 139103053766813) (lf 139103053766813)) (node (lf 9298289549712696230074) (lf 7969903248337021779988) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10478164980977407000588) (lf 13087752250) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564859) (lf 9150593962542034059310) (lf 1564859) (lf 1564859)) (node (lf 15638241477) (lf 972882535221231672) (lf 15638241477) (lf 15638241477)) (node (lf 3178761) (lf 120957688315946) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000343173) (lf 3490121) (lf 9003056050843736145988) (lf 10000343173)) (node (lf 1035927981061849222) (lf 8855247882485865283600) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 51132458688525) (lf 1080969471201968192) (lf 51132458688525) (lf 51132458688525)) (node (lf 62129856946281) (lf 7305676339897124077576) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1140973579) (lf 3449251) (lf 1140973579) (lf 1140973579)) (node (lf 11289920813158069854226) (lf 8265060165114212745244) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 66526963769417) (lf 9150593980134220103758) (lf 66526963769417) (lf 66526963769417)) (node (lf 66528440393785) (lf 8117450174931155845132) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1761431) (lf 117658683621416) (lf 1761431) (lf 1761431)) (node (lf 11511308765289750364200) (lf 131948912115752) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1827031) (lf 747678908379611156) (lf 1827031) (lf 1827031)) (node (lf 1056879) (lf 765703203366191142) (lf 1056879) (lf 1056879))) (node (node (lf 270363) (lf 119859854393416) (lf 270363) (lf 270363)) (node (lf 680003) (lf 12080185396) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 14966898758) (lf 15503777959) (lf 15503777959)) (node (lf 3473693) (lf 9002902918560800620594) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208417415) (lf 3473751) (lf 127556905664586) (lf 11208417415)) (node (lf 7181131819) (lf 119856431841296) (lf 7181131819) (lf 7181131819)) (node (lf 1695823) (lf 9298167925027583557696) (lf 1695823) (lf 1695823)) (node (lf 16846332147) (lf 9002839845076273135624) (lf 16846332147) (lf 16846332147))) (node (node (lf 1224988445433233416) (lf 3441023) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 64324987412501) (lf 810743593928343592) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510733439179) (lf 9298167939321234718810) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905775325369) (lf 8560262104693537964044) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14563844233) (lf 13087653934) (lf 14563844233) (lf 14563844233)) (node (lf 11585104751532957843482) (lf 16107044904) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 942181) (lf 12819152934) (lf 942181) (lf 942181)) (node (lf 2023615) (lf 111061815083046) (lf 2023615) (lf 2023615))) (node (node (lf 1564827) (lf 1080977173353726030) (lf 1564827) (lf 1564827)) (node (lf 1026932878448541828) (lf 119858847760436) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136905372803303) (lf 14764728412) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457321) (lf 8560172056890246201400) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 9518817189505810874372) (lf 3211577) (lf 972878681830260792) (lf 9518817189505810874372)) (node (lf 1843361) (lf 1080987068958376032) (lf 1843361) (lf 1843361)) (node (lf 57730333745221) (lf 9150449851752004452406) (lf 57730333745221) (lf 57730333745221)) (node (lf 7584194667) (lf 7231754255613330292744) (lf 7584194667) (lf 7584194667))) (node (node (lf 11476770955) (lf 3539297) (lf 15570141288) (lf 11476770955)) (node (lf 11142328850567594819598) (lf 1116978477548240924) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 133605092909203) (lf 1008926169741606984) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905641320629) (lf 1044909887589253128) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10403094675) (lf 107212853280796) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855654) (lf 918834384642424872) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725718605853) (lf 945860934235734024) (lf 68725718605853) (lf 68725718605853)) (node (lf 8255332411) (lf 7969822183543728963604) (lf 8255332411) (lf 8255332411))) (node (node (lf 14698127515) (lf 100066497462326) (lf 14698127515) (lf 14698127515)) (node (lf 16980025501) (lf 9150449847353957941294) (lf 16980025501) (lf 16980025501)) (node (lf 1876069) (lf 14966734898) (lf 1876069) (lf 1876069)) (node (lf 17249018081) (lf 9002839863767970807850) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1089541) (lf 3178821) (lf 120959433146436) (lf 1089541)) (node (lf 30239321546759) (lf 1116971880478474256) (lf 30239321546759) (lf 30239321546759)) (node (lf 120410282221707) (lf 918836583665827898) (lf 120410282221707) (lf 120410282221707)) (node (lf 7449731119) (lf 6789149491433807593480) (lf 7449731119) (lf 7449731119))) (node (node (lf 112710479093899) (lf 3457393) (lf 112710479093899) (lf 112710479093899)) (node (lf 12886327440) (lf 9150404801462079504412) (lf 12886327440) (lf 12886327440)) (node (lf 119311441649815) (lf 8265105227498765598796) (lf 119311441649815) (lf 119311441649815)) (node (lf 113038991888536552793096246) (lf 7969759128750899150860) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10537312403) (lf 100066497314856) (lf 10537312403) (lf 10537312403)) (node (lf 9076653868811560468630) (lf 12885426216) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103053652125) (lf 891817738975625228) (lf 139103053652125) (lf 139103053652125)) (node (lf 14020102025499227619436) (lf 9932996628) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10537361549) (lf 918839888039215168) (lf 10537361549) (lf 10537361549)) (node (lf 1441187619047669792) (lf 7896026217641687826484) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7986815079) (lf 1004411581708681284) (lf 7986815079) (lf 7986815079)) (node (lf 3375377) (lf 8560262121186212380714) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221666949) (lf 3359055) (lf 118760544075846) (lf 13221666949)) (node (lf 7046766631) (lf 8264961079325340647440) (lf 7046766631) (lf 7046766631)) (node (lf 59928551661581) (lf 9150503900445091135552) (lf 59928551661581) (lf 59928551661581)) (node (lf 1657395039200723048) (lf 8560054936911655288840) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9731956875) (lf 3187075) (lf 9731956875) (lf 9731956875)) (node (lf 133603213631667) (lf 119857237147676) (lf 133603213631667) (lf 133603213631667)) (node (lf 136904298930391) (lf 123159932829786) (lf 136904298930391) (lf 136904298930391)) (node (lf 66528306077753) (lf 7969885229540465754124) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429642887) (lf 123156241842216) (lf 14429642887) (lf 14429642887)) (node (lf 12953526455) (lf 13690830888) (lf 12953526455) (lf 12953526455)) (node (lf 12986944728738600517664) (lf 1004410478975811604) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 115457138689183988937637950) (lf 101166210285606) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 221199) (lf 138551552344136) (lf 221199) (lf 221199)) (node (lf 1728707) (lf 1080962874132201524) (lf 1728707) (lf 1728707)) (node (lf 66527500754985) (lf 1099000917913403462) (lf 66527500754985) (lf 66527500754985)) (node (lf 3473695) (lf 11946262578) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1122313) (lf 3277145) (lf 990902975944425546) (lf 1122313)) (node (lf 129205167055019) (lf 138548129792016) (lf 129205167055019) (lf 129205167055019)) (node (lf 12322920488879339945998) (lf 13690830920) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577880243) (lf 8560172030501967134728) (lf 16577880243) (lf 16577880243))) (node (node (lf 79724190736521) (lf 107212047712272) (lf 79724190736521) (lf 79724190736521)) (node (lf 7852171285) (lf 918829986595848232) (lf 7852171285) (lf 7852171285)) (node (lf 121510733373595) (lf 9298276029010826690656) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905641238745) (lf 990868891083964428) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14564139169) (lf 864790095440904244) (lf 14564139169) (lf 14564139169)) (node (lf 12550758555) (lf 1117010363385823272) (lf 12550758555) (lf 12550758555)) (node (lf 13060808272824844976194) (lf 122606687453222) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 2105473) (lf 11140956198) (lf 2105473) (lf 2105473))) (node (node (lf 1826967) (lf 14631067738) (lf 1826967) (lf 1826967)) (node (lf 98530627489893313900199942) (lf 138550545711156) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131957033582820) (lf 1564780) (lf 131957033582820) (lf 131957033582820)) (node (lf 3440943) (lf 8560181064089500958776) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1335429) (lf 3440955) (lf 9003056044246666379320) (lf 1335429)) (node (lf 1368227) (lf 1135039058432458864) (lf 1368227) (lf 1368227)) (node (lf 12101532535098123534344) (lf 1116992771199664182) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 68727060930637) (lf 7969624018563054534664) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11476885643) (lf 3309923) (lf 1044950569519480914) (lf 11476885643)) (node (lf 11745419407) (lf 7084360458003596869660) (lf 11745419407) (lf 11745419407)) (node (lf 1089990970752647314) (lf 1117015860944044104) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136905641205941) (lf 6272640659568023879692) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14161207443) (lf 13087506460) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957911) (lf 1008906378532012072) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718491165) (lf 105012488142856) (lf 68725718491165) (lf 68725718491165)) (node (lf 16980599019) (lf 7969876226739257507860) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698111115) (lf 981884785264377910) (lf 14698111115) (lf 14698111115)) (node (lf 138551351525532) (lf 112161863598126) (lf 138551351525532) (lf 138551351525532)) (node (lf 860261) (lf 122607492759602) (lf 860261) (lf 860261)) (node (lf 17248821441) (lf 8560172049193664806954) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630585349) (lf 3293509) (lf 7969939303522319876164) (lf 4630585349)) (node (lf 56628540137479) (lf 7084360451406527102992) (lf 56628540137479) (lf 56628540137479)) (node (lf 8634004080183119200394) (lf 113262180548666) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194287) (lf 7969741112153366380552) (lf 16175194287) (lf 16175194287))) (node (node (lf 112710479093893) (lf 3178869) (lf 112710479093893) (lf 112710479093893)) (node (lf 131954281660560) (lf 918820090991411228) (lf 131954281660560) (lf 131954281660560)) (node (lf 8191327264458147414166) (lf 9150593979034708475980) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130743) (lf 101164465455116) (lf 16712130743) (lf 16712130743))) (node (node (lf 12147925125) (lf 10939334696) (lf 12147925125) (lf 12147925125)) (node (lf 66524279136309) (lf 1116998268757737512) (lf 66524279136309) (lf 66524279136309)) (node (lf 1135028616763637916) (lf 14966423564) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 16980599029) (lf 8560262109091584475156) (lf 16980599029) (lf 16980599029))) (node (node (lf 10805813397) (lf 1008911880586788928) (lf 10805813397) (lf 10805813397)) (node (lf 1581241) (lf 8855274923874838855732) (lf 1581241) (lf 1581241)) (node (lf 16040927463) (lf 1004418178778546244) (lf 16040927463) (lf 16040927463)) (node (lf 3490065) (lf 101167015591986) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4764803079) (lf 3162451) (lf 134153707094086) (lf 4764803079)) (node (lf 3825541129) (lf 8265006115321614434320) (lf 3825541129) (lf 3825541129)) (node (lf 121509793849485) (lf 117660629778496) (lf 121509793849485) (lf 121509793849485)) (node (lf 140753663541480) (lf 8560090965708674318344) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 11745222795) (lf 3416479) (lf 11745222795) (lf 11745222795)) (node (lf 8929061900174174208146) (lf 138548935098396) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 136354476007638) (lf 131956428636256) (lf 136354476007638) (lf 136354476007638)) (node (lf 113643749955258445950943288) (lf 8117477196528920117260) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14563860629) (lf 136350381572136) (lf 14563860629) (lf 14563860629)) (node (lf 136902151184565) (lf 1080976068271767592) (lf 136902151184565) (lf 136902151184565)) (node (lf 141302345474265) (lf 9932890132) (lf 141302345474265) (lf 141302345474265)) (node (lf 2105567) (lf 9002839861568947552294) (lf 2105567) (lf 2105567))) (node (node (lf 86441664369572614215221262) (lf 981896882039767116) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 97926681079912863791333380) (lf 8265060178308352278580) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129453998121) (lf 122609103372362) (lf 62129453998121) (lf 62129453998121)) (node (lf 3227941) (lf 972875383295377458) (lf 3227941) (lf 3227941)))) (node (node (node (lf 79791760605864921497911300) (lf 3490139) (lf 118761349382226) (lf 79791760605864921497911300)) (node (lf 1053944579064422562) (lf 783712100156768284) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1071978770998051014) (lf 1117004865827602504) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 9224480056519836713138) (lf 8560181037701221892104) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731940489) (lf 878301992559493136) (lf 9731940489) (lf 9731940489)) (node (lf 134702591025331) (lf 864790088797028392) (lf 134702591025331) (lf 134702591025331)) (node (lf 138003407790235) (lf 1004393985495842824) (lf 138003407790235) (lf 138003407790235)) (node (lf 141303956185273) (lf 91269397528596) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 972878685320429716) (lf 927848737702264884) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 138001260109979) (lf 1135030259721961512) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876163) (lf 12819185706) (lf 1876163) (lf 1876163)) (node (lf 8658067521) (lf 9002983976757023670310) (lf 8658067521) (lf 8658067521))) (node (node (lf 1318945) (lf 16107724912) (lf 1318945) (lf 1318945)) (node (lf 118211393151111) (lf 9298140896832749518900) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925227) (lf 16375513183) (lf 1925227) (lf 1925227)) (node (lf 3162419) (lf 8117477220718175928376) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 8560181070686570725444) (lf 1335431)) (node (lf 335877) (lf 85771570872336) (lf 335877) (lf 335877)) (node (lf 58829979639883) (lf 119858981978166) (lf 58829979639883) (lf 58829979639883)) (node (lf 110016824881924623630630988) (lf 6272559592575707807752) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1155085) (lf 3309929) (lf 1044956067077619804) (lf 1155085)) (node (lf 131403384971431) (lf 98966515908636) (lf 131403384971431) (lf 131403384971431)) (node (lf 65426915254343) (lf 1135043453861691464) (lf 65426915254343) (lf 65426915254343)) (node (lf 1135043461982863540) (lf 7969741114352389636108) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 7748434236364146507923) (lf 1080953531236483100) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 102259413696552) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103322218715) (lf 1004393985764278284) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846315707) (lf 7969885233938512265236) (lf 16846315707) (lf 16846315707))) (node (node (lf 51129237020685) (lf 1135007172595253302) (lf 51129237020685) (lf 51129237020685)) (node (lf 516155) (lf 123156980039726) (lf 516155) (lf 516155)) (node (lf 7852564549) (lf 12819300408) (lf 7852564549) (lf 7852564549)) (node (lf 3219847) (lf 891806191956049962) (lf 3219847) (lf 3219847)))) (node (node (node (lf 172037) (lf 3227975) (lf 9002983993249698086980) (lf 172037)) (node (lf 100617059360903) (lf 98965710602256) (lf 100617059360903) (lf 100617059360903)) (node (lf 51132458688581) (lf 136351925076026) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040911023) (lf 9002758780282980319240) (lf 16040911023) (lf 16040911023))) (node (node (lf 918820095555379338) (lf 3252619) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 30240126951443) (lf 1080949679992668188) (lf 30240126951443) (lf 30240126951443)) (node (lf 1777753) (lf 119860592590926) (lf 1777753) (lf 1777753)) (node (lf 16577781943) (lf 7305793435686459179020) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838921751) (lf 113260637044776) (lf 5838921751) (lf 5838921751)) (node (lf 35737953542185) (lf 589864) (lf 35737953542185) (lf 35737953542185)) (node (lf 778327) (lf 105012756578316) (lf 778327) (lf 778327)) (node (lf 17249050845) (lf 6567806593440074252326) (lf 17249050845) (lf 17249050845))) (node (node (lf 121506572181645) (lf 113262784528456) (lf 121506572181645) (lf 121506572181645)) (node (lf 1597507) (lf 105565196386356) (lf 1597507) (lf 1597507)) (node (lf 16040911047) (lf 1098986074036666436) (lf 16040911047) (lf 16040911047)) (node (lf 3293461) (lf 107764085456946) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208302727) (lf 3293523) (lf 1044943972449714246) (lf 11208302727)) (node (lf 10920940896786378440712) (lf 9664266256) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 112713499443340) (lf 136352327729216) (lf 112713499443340) (lf 112713499443340)) (node (lf 7852679219) (lf 101164197019656) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892968591) (lf 3539325) (lf 13892968591) (lf 13892968591)) (node (lf 31339638579221) (lf 9150593952646429409308) (lf 31339638579221) (lf 31339638579221)) (node (lf 67626206978123) (lf 138554572243056) (lf 67626206978123) (lf 67626206978123)) (node (lf 136905775554777) (lf 120955675049996) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10805747849) (lf 107214061240366) (lf 10805747849) (lf 10805747849)) (node (lf 1531963) (lf 1117005965339246632) (lf 1531963) (lf 1531963)) (node (lf 9445746397716005191840) (lf 105013293449236) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2056415) (lf 8560172046994641551398) (lf 2056415) (lf 2056415))) (node (node (lf 1564833) (lf 1080976073842098252) (lf 1564833) (lf 1564833)) (node (lf 125358017388738) (lf 8043708256622689763380) (lf 125358017388738) (lf 125358017388738)) (node (lf 108807456308923179341512744) (lf 14093639762) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3162407) (lf 7453367412465659838520) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9731907717) (lf 3293533) (lf 134154512400466) (lf 9731907717)) (node (lf 352269) (lf 864776894657396764) (lf 352269) (lf 352269)) (node (lf 8781650092016033906830) (lf 1117005965339246664) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867061) (lf 118756383326216) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1204243) (lf 10939924496) (lf 1204243) (lf 1204243)) (node (lf 12416622741) (lf 12080021544) (lf 12416622741) (lf 12416622741)) (node (lf 9224371956933029609626) (lf 860288693024784392) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445854497302812360888) (lf 6789203541226405904404) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1269787) (lf 1008913530995081268) (lf 1269787) (lf 1269787)) (node (lf 12953542813) (lf 7527082325669036064814) (lf 12953542813) (lf 12953542813)) (node (lf 1892547) (lf 1099000916034355242) (lf 1892547) (lf 1892547)) (node (lf 8657969249) (lf 1098969576329019430) (lf 8657969249) (lf 8657969249))) (node (node (lf 4362346513) (lf 1008923977362178134) (lf 4362346513) (lf 4362346513)) (node (lf 1035945575395639430) (lf 7084387493895012302902) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7181262891) (lf 1099000918718709842) (lf 7181262891) (lf 7181262891)) (node (lf 3375413) (lf 120958627840056) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 155653) (lf 3506487) (lf 8560235107285029503032) (lf 155653)) (node (lf 15100813469) (lf 1080983770423492698) (lf 15100813469) (lf 15100813469)) (node (lf 57730333745223) (lf 7600923349557583544374) (lf 57730333745223) (lf 57730333745223)) (node (lf 15772246187) (lf 5460866824533992112136) (lf 15772246187) (lf 15772246187))) (node (node (lf 5033517067) (lf 3473761) (lf 127558113624156) (lf 5033517067)) (node (lf 1433647) (lf 963856087935942684) (lf 1433647) (lf 1433647)) (node (lf 12470512453668770955282) (lf 16643981384) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13724936101522781798452) (lf 8560262102494514708488) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5570256915) (lf 819744752848519196) (lf 5570256915) (lf 5570256915)) (node (lf 1499191) (lf 1135006070465789992) (lf 1499191) (lf 1499191)) (node (lf 53332555816989) (lf 12818907144) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056315) (lf 8560090972305744085012) (lf 2056315) (lf 2056315))) (node (node (lf 10537361555) (lf 1135014320561684532) (lf 10537361555) (lf 10537361555)) (node (lf 12953493661) (lf 8264979110216524578862) (lf 12953493661) (lf 12953493661)) (node (lf 1990851) (lf 1004413779524010034) (lf 1990851) (lf 1990851)) (node (lf 17249050849) (lf 7969822195638356869162) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1335443) (lf 3506497) (lf 909834884116725828) (lf 1335443)) (node (lf 1315106070263562244) (lf 918813493921382416) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 129206509478091) (lf 105565599039546) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584210991) (lf 9002677715489687502856) (lf 7584210991) (lf 7584210991))) (node (node (lf 5167620109) (lf 3375473) (lf 5167620109) (lf 5167620109)) (node (lf 16174817455) (lf 7084369465202851627036) (lf 16174817455) (lf 16174817455)) (node (lf 135804250415315) (lf 131955086458956) (lf 135804250415315) (lf 135804250415315)) (node (lf 8121147479) (lf 7231889365801174908940) (lf 8121147479) (lf 8121147479))) (node (node (lf 1243022085866012676) (lf 107214061027368) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 9076653869361651925158) (lf 105557948629032) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103322218701) (lf 1004403881369075724) (lf 139103322218701) (lf 139103322218701)) (node (lf 2072701) (lf 115458653700116) (lf 2072701) (lf 2072701))) (node (node (lf 10478164982626875768844) (lf 1008913531397734458) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1564855) (lf 7084369478396991160372) (lf 1564855) (lf 1564855)) (node (lf 16443547845) (lf 1004421476508172344) (lf 16443547845) (lf 16443547845)) (node (lf 3211529) (lf 127554758180906) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221568645) (lf 3539273) (lf 1098986069003436100) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 9297969740255699828752) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928551710733) (lf 1116998268757803072) (lf 59928551710733) (lf 59928551710733)) (node (lf 13577380161132323242088) (lf 93467615510536) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 3154255887) (lf 3473785) (lf 3154255887) (lf 3154255887)) (node (lf 11289920815357093109778) (lf 9298077833243826683932) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 1549291054346977352) (lf 119861129461846) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 66528440295513) (lf 8560172032700990390284) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12282159251) (lf 117660831105064) (lf 12282159251) (lf 12282159251)) (node (lf 11511308769138242388008) (lf 136347495497768) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1827023) (lf 1004400583371014164) (lf 1827023) (lf 1827023)) (node (lf 1007735) (lf 9002776811174164250662) (lf 1007735) (lf 1007735))) (node (node (lf 270359) (lf 123158389325896) (lf 270359) (lf 270359)) (node (lf 1614019) (lf 963869282075738164) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266164902) (lf 1004418178912763974) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490077) (lf 115460666966066) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355901063) (lf 3490135) (lf 13556875338) (lf 13355901063)) (node (lf 32438747488267) (lf 123154966773776) (lf 32438747488267) (lf 32438747488267)) (node (lf 61028197556295) (lf 9150666030031676768320) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443662547) (lf 7305793433487435923464) (lf 16443662547) (lf 16443662547))) (node (node (lf 1224996691971784716) (lf 3506559) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 3825639445) (lf 819750793317302312) (lf 3825639445) (lf 3825639445)) (node (lf 138003542139091) (lf 9298276025712291807322) (lf 138003542139091) (lf 138003542139091)) (node (lf 141303956283625) (lf 972854492574449676) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14564139157) (lf 1008913530592428078) (lf 14564139157) (lf 14564139157)) (node (lf 12550824107) (lf 16643981352) (lf 12550824107) (lf 12550824107)) (node (lf 876647) (lf 11140849702) (lf 876647) (lf 876647)) (node (lf 1958111) (lf 118758396592166) (lf 1958111) (lf 1958111))) (node (node (lf 1826971) (lf 1135020368882270286) (lf 1826971) (lf 1826971)) (node (lf 1630279) (lf 123157382692916) (lf 1630279) (lf 1630279)) (node (lf 136905372803301) (lf 14967079004) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391789) (lf 882806689282687032) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1106053) (lf 3277113) (lf 9002983986652628320312) (lf 1106053)) (node (lf 12953329809) (lf 1117015865977405536) (lf 12953329809) (lf 12953329809)) (node (lf 48933166948361) (lf 918834384642572342) (lf 48933166948361) (lf 48933166948361)) (node (lf 8389501035) (lf 7305541231908302716936) (lf 8389501035) (lf 8389501035))) (node (node (lf 13624254603) (lf 3162467) (lf 134155988795496) (lf 13624254603)) (node (lf 11745452199) (lf 6641611578635998052380) (lf 11745452199) (lf 11745452199)) (node (lf 1089990970954113218) (lf 1080983764853276744) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 139104664576181) (lf 6272559594774731063308) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12013707411) (lf 918841536836894748) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 927841584031383592) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057741) (lf 1004418174752014344) (lf 68725987057741) (lf 68725987057741)) (node (lf 8255266875) (lf 8560117993903508357140) (lf 8255266875) (lf 8255266875))) (node (node (lf 12550627475) (lf 107214598111286) (lf 12550627475) (lf 12550627475)) (node (lf 105565599989916) (lf 918829986596061230) (lf 105565599989916) (lf 105565599989916)) (node (lf 7315726437) (lf 1004418177570586674) (lf 7315726437) (lf 7315726437)) (node (lf 17249018049) (lf 7305793452179133595690) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 872488965) (lf 3195205) (lf 127556503011396) (lf 872488965)) (node (lf 56628540153895) (lf 6641611572038928285712) (lf 56628540153895) (lf 56628540153895)) (node (lf 120410416439435) (lf 12482838586) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194347) (lf 7231871349203642138632) (lf 16175194347) (lf 16175194347))) (node (node (lf 86321394720901) (lf 3482023) (lf 86321394720901) (lf 86321394720901)) (node (lf 16107700398) (lf 102265050841116) (lf 16107700398) (lf 16107700398)) (node (lf 135804116164759) (lf 9150548943038434689100) (lf 135804116164759) (lf 135804116164759)) (node (lf 16712130803) (lf 8560054939110678544396) (lf 16712130803) (lf 16712130803))) (node (node (lf 12147925139) (lf 107214597963816) (lf 12147925139) (lf 12147925139)) (node (lf 1515577) (lf 981890277923356712) (lf 1515577) (lf 1515577)) (node (lf 1135030266232520908) (lf 1004411577950584844) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 14020102025499227619420) (lf 134150351650836) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 121506572230797) (lf 918841539252813888) (lf 121506572230797) (lf 121506572230797)) (node (lf 1441222253865320504) (lf 837768491569725492) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7047274567) (lf 13154115652) (lf 7047274567) (lf 7047274567)) (node (lf 3408145) (lf 972870985248866346) (lf 3408145) (lf 3408145)))) (node (node (node (lf 882786900221427845) (lf 3440975) (lf 120959567364166) (lf 882786900221427845)) (node (lf 31338833174537) (lf 7084387473004291375120) (lf 31338833174537) (lf 31338833174537)) (node (lf 59929625468941) (lf 113262583201856) (lf 59929625468941) (lf 59929625468941)) (node (lf 1657395039200706664) (lf 765686710691774472) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 9731956871) (lf 3219847) (lf 9731956871) (lf 9731956871)) (node (lf 6863008549520194945170) (lf 123155772080156) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 15101272279) (lf 131956025983066) (lf 15101272279) (lf 15101272279)) (node (lf 66528305946681) (lf 8560181039900245147660) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14429905047) (lf 123158389325864) (lf 14429905047) (lf 14429905047)) (node (lf 136902151184567) (lf 963882476215304232) (lf 136902151184567) (lf 136902151184567)) (node (lf 106390194929471084095537184) (lf 1004411578487455764) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105595) (lf 7969822193439333613606) (lf 2105595) (lf 2105595))) (node (node (lf 188431) (lf 927853684363739212) (lf 188431) (lf 188431)) (node (lf 1613893) (lf 7600977391653600460852) (lf 1613893) (lf 1613893)) (node (lf 57731273269289) (lf 13556768842) (lf 57731273269289) (lf 57731273269289)) (node (lf 3490079) (lf 134152364916786) (lf 3490079) (lf 3490079)))) (node (node (node (lf 40134926016521) (lf 3293529) (lf 9003002010946742485066) (lf 40134926016521)) (node (lf 129204361715851) (lf 8855446040869469945872) (lf 129204361715851) (lf 129204361715851)) (node (lf 12322920488879339913230) (lf 963882476215304264) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846315731) (lf 882780301003620360) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956877) (lf 878297594512916496) (lf 9731956877) (lf 9731956877)) (node (lf 11363716797751741530132) (lf 11677319208) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 138003542139035) (lf 1004379691844468744) (lf 138003542139035) (lf 138003542139035)) (node (lf 136905641238713) (lf 1044912086612508684) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14564139145) (lf 107214463893556) (lf 14564139145) (lf 14564139145)) (node (lf 16845856939) (lf 1008926169741606952) (lf 16845856939) (lf 16845856939)) (node (lf 1892581) (lf 1004403883382341674) (lf 1892581) (lf 1892581)) (node (lf 8658067577) (lf 134151559610406) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564815) (lf 14631329882) (lf 1564815) (lf 1564815)) (node (lf 98531217785703672605851654) (lf 8265105214304626065460) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136355080093924) (lf 884831) (lf 136355080093924) (lf 136355080093924)) (node (lf 3457327) (lf 891813888537444408) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597573) (lf 3473723) (lf 1098979471933669432) (lf 1597573)) (node (lf 1400995) (lf 702640709391581200) (lf 1400995) (lf 1400995)) (node (lf 12101532535098123517960) (lf 112162400469046) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 8389533805) (lf 8117197971152999383048) (lf 8389533805) (lf 8389533805))) (node (node (lf 13624369291) (lf 3342691) (lf 1098993765584830546) (lf 13624369291)) (node (lf 16040452263) (lf 810733699665920028) (lf 16040452263) (lf 16040452263)) (node (lf 8929206034056095482002) (lf 1135030259721961544) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104664461493) (lf 6789149493632830849036) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12013756563) (lf 963877533110681628) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669491) (lf 1116992771199516712) (lf 135802102669491) (lf 135802102669491)) (node (lf 12839492374438441861196) (lf 122604674187272) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 16980599003) (lf 882786898073387028) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698373275) (lf 1008906383028650038) (lf 14698373275) (lf 14698373275)) (node (lf 138550948823196) (lf 113261375242286) (lf 138550948823196) (lf 138550948823196)) (node (lf 7852630117) (lf 1099000916571226162) (lf 7852630117) (lf 7852630117)) (node (lf 9482761497348356702400) (lf 882798992701292586) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1409392645) (lf 3342661) (lf 945863681135755332) (lf 1409392645)) (node (lf 10846928735012546469894) (lf 810727102596153360) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 8634058123378647646346) (lf 8265069188806141919290) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943823) (lf 8117315064743311228936) (lf 16040943823) (lf 16040943823))) (node (node (lf 702640716170477700) (lf 3277173) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16107700368) (lf 10469572636) (lf 16107700368) (lf 16107700368)) (node (lf 9076798002144061571222) (lf 9298167931624653324364) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880279) (lf 7969822179145682452492) (lf 16577880279) (lf 16577880279))) (node (node (lf 810733704834072708) (lf 13086818344) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35737953558569) (lf 1135012667535654952) (lf 35737953558569) (lf 35737953558569)) (node (lf 1135030266232406172) (lf 945860934504169484) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 16980599005) (lf 9002983966861419020308) (lf 16980599005) (lf 16980599005))) (node (node (lf 10805813389) (lf 1008911876090257472) (lf 10805813389) (lf 10805813389)) (node (lf 1581217) (lf 9297996781644673400884) (lf 1581217) (lf 1581217)) (node (lf 16577798375) (lf 1004421477313478724) (lf 16577798375) (lf 16577798375)) (node (lf 3522833) (lf 7969822200036403380274) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4765048839) (lf 3195219) (lf 8560262136579375169606) (lf 4765048839)) (node (lf 7046897705) (lf 9150449830861283524624) (lf 7046897705) (lf 7046897705)) (node (lf 121509793800333) (lf 119859653066816) (lf 121509793800333) (lf 121509793800333)) (node (lf 1990771) (lf 9002812823478508863496) (lf 1990771) (lf 1990771))) (node (node (lf 13892706443) (lf 3441021) (lf 13892706443) (lf 13892706443)) (node (lf 8929061901273685835922) (lf 8265123215508996046876) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1794139) (lf 136354475212896) (lf 1794139) (lf 1794139)) (node (lf 113643749955258445950812216) (lf 909804097791148044) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12416376969) (lf 138549404860456) (lf 12416376969) (lf 12416376969)) (node (lf 16711622837) (lf 1117004865827602472) (lf 16711622837) (lf 16711622837)) (node (lf 123709890961569) (lf 14966489108) (lf 123709890961569) (lf 123709890961569)) (node (lf 2105535) (lf 7305793449980110340134) (lf 2105535) (lf 2105535))) (node (node (lf 1319067) (lf 1008918477656555596) (lf 1319067) (lf 1319067)) (node (lf 11953940559313576148996) (lf 8855355988668131672116) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66527500509225) (lf 1099000918181838922) (lf 66527500509225) (lf 66527500509225)) (node (lf 3260709) (lf 9002983983354093436978) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9740205152082650513412) (lf 3178845) (lf 120960372670546) (lf 9740205152082650513412)) (node (lf 1053937981793255562) (lf 810733698323644444) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 999912930287337614) (lf 1135019264605519944) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2007157) (lf 891787500258377736) (lf 2007157) (lf 2007157))) (node (node (lf 10805715085) (lf 864770297789153296) (lf 10805715085) (lf 10805715085)) (node (lf 12148170901) (lf 98960878764072) (lf 12148170901) (lf 12148170901)) (node (lf 9224371956933029675210) (lf 860280996443275272) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141303956054201) (lf 747678909252026388) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 972878684649324680) (lf 13087703092) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 138001260044443) (lf 1117024657037197352) (lf 138001260044443) (lf 138001260044443)) (node (lf 1876131) (lf 11409285162) (lf 1876131) (lf 1876131)) (node (lf 8658034801) (lf 8560280133385698639910) (lf 8658034801) (lf 8658034801))) (node (node (lf 2214830097) (lf 16644595832) (lf 2214830097) (lf 2214830097)) (node (lf 1035945575865442498) (lf 8855446060660679245876) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7449976939) (lf 16376389748) (lf 7449976939) (lf 7449976939)) (node (lf 3195187) (lf 909828287046959160) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1597575) (lf 3375425) (lf 891820485607211076) (lf 1597575)) (node (lf 827433) (lf 810727101253877776) (lf 827433) (lf 827433)) (node (lf 99740291233317385855918146) (lf 123157516910646) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1957999) (lf 6567707497755597504520) (lf 1957999) (lf 1957999))) (node (node (lf 1140957195) (lf 3342697) (lf 1098999263142969436) (lf 1140957195)) (node (lf 131403384971407) (lf 8043591149838238384156) (lf 131403384971407) (lf 131403384971407)) (node (lf 65426781003847) (lf 113263388508236) (lf 65426781003847) (lf 65426781003847)) (node (lf 1117027414004498612) (lf 8560036924712169029644) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1220629) (lf 1080971123422527516) (lf 1220629) (lf 1220629)) (node (lf 135801968418983) (lf 918836583665713192) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709890977949) (lf 860280996711710732) (lf 123709890977949) (lf 123709890977949)) (node (lf 16846250203) (lf 891794097328144404) (lf 16846250203) (lf 16846250203))) (node (node (lf 10477894764999764770828) (lf 107214866546746) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 516151) (lf 131953073193006) (lf 516151) (lf 516151)) (node (lf 958565) (lf 12348809272) (lf 958565) (lf 958565)) (node (lf 3285391) (lf 111062083518506) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630683653) (lf 3342663) (lf 990899677409542212) (lf 4630683653)) (node (lf 819750800901554310) (lf 7896017190651223769104) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 59928551710789) (lf 138550948364346) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040714415) (lf 6567806576947399835656) (lf 16040714415) (lf 16040714415))) (node (node (lf 918820095354028164) (lf 3277175) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 63225610018867) (lf 1134992876326420508) (lf 63225610018867) (lf 63225610018867)) (node (lf 53332287348809) (lf 131955220676686) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577650871) (lf 7453367388276404027404) (lf 16577650871) (lf 16577650871))) (node (node (lf 1237139) (lf 113262784528424) (lf 1237139) (lf 1237139)) (node (lf 66524816023605) (lf 117653516124200) (lf 66524816023605) (lf 66524816023605)) (node (lf 778319) (lf 122604942622732) (lf 778319) (lf 778319)) (node (lf 16980549853) (lf 6789167522324991524902) (lf 16980549853) (lf 16980549853))) (node (node (lf 14832345237) (lf 1335368) (lf 14832345237) (lf 14832345237)) (node (lf 565315) (lf 8265006135112823734324) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 1099000917779185732) (lf 16040911015) (lf 16040911015)) (node (lf 3326229) (lf 882803390747803698) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13355786375) (lf 3342675) (lf 115462277578826) (lf 13355786375)) (node (lf 1400875) (lf 1116971880478736400) (lf 1400875) (lf 1400875)) (node (lf 120960038027404) (lf 138551351017536) (lf 120960038027404) (lf 120960038027404)) (node (lf 7986896947) (lf 7969822176946659196936) (lf 7986896947) (lf 7986896947))) (node (node (lf 7600842263877932630150) (lf 3359103) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64325255864371) (lf 9298167905236374257692) (lf 64325255864371) (lf 64325255864371)) (node (lf 51133398212635) (lf 138555109113976) (lf 51133398212635) (lf 51133398212635)) (node (lf 136905775554745) (lf 127552744914956) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12416458901) (lf 918841538044854318) (lf 12416458901) (lf 12416458901)) (node (lf 11584834533905444192282) (lf 14362001448) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1153045214564941984) (lf 1099000914557960212) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2056383) (lf 108862791794726) (lf 2056383) (lf 2056383))) (node (node (lf 1826977) (lf 13826023502) (lf 1826977) (lf 1826977)) (node (lf 112163408068740) (lf 8855364995867386429492) (lf 112163408068740) (lf 112163408068740)) (node (lf 108807751456828358694338600) (lf 14966997074) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3211559) (lf 107764488110136) (lf 3211559) (lf 3211559)))) (node (node (node (lf 79174032212100) (lf 3318163) (lf 120960775323736) (lf 79174032212100)) (node (lf 892971) (lf 85766739132444) (lf 892971) (lf 892971)) (node (lf 1728595) (lf 14362001480) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250681444) (lf 120955406614536) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1543675923) (lf 13087408144) (lf 1543675923) (lf 1543675923)) (node (lf 16443187381) (lf 963869282075574312) (lf 16443187381) (lf 16443187381)) (node (lf 9224371956382669815962) (lf 1004403881100640264) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445854497302812229816) (lf 7231925398996240449556) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 3959660571) (lf 1080962877555081268) (lf 3959660571) (lf 3959660571)) (node (lf 16980123835) (lf 98967723868206) (lf 16980123835) (lf 16980123835)) (node (lf 1892515) (lf 1004403883919212594) (lf 1892515) (lf 1892515)) (node (lf 8657969217) (lf 6789203553321033809962) (lf 8657969217) (lf 8657969217))) (node (node (lf 6509830161) (lf 1117010368419266646) (lf 6509830161) (lf 6509830161)) (node (lf 8486466157489704943750) (lf 102266795671606) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943819) (lf 122610042896472) (lf 16040943819) (lf 16040943819)) (node (lf 3359031) (lf 127555697705016) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 155655) (lf 3522871) (lf 8117540271112959230008) (lf 155655)) (node (lf 1319057) (lf 1135026963804553306) (lf 1319057) (lf 1319057)) (node (lf 48933166964745) (lf 105565330604086) (lf 48933166964745) (lf 48933166964745)) (node (lf 1126030764498567338) (lf 6124949611188743929864) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 9597722763) (lf 3490145) (lf 14764834908) (lf 9597722763)) (node (lf 11142112669538808283150) (lf 1008892084880736284) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 102158438020456222074355730) (lf 16912449608) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13724936103172250566708) (lf 972852293551194120) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 5570453523) (lf 878301993364799516) (lf 5570453523) (lf 5570453523)) (node (lf 31339772796967) (lf 864791188308672552) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605901) (lf 9127583752) (lf 68725718605901) (lf 68725718605901)) (node (lf 8389615707) (lf 801722104780570644) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537361547) (lf 837769597188259894) (lf 10537361547) (lf 10537361547)) (node (lf 16980123829) (lf 105564793733166) (lf 16980123829) (lf 16980123829)) (node (lf 1990819) (lf 12819251250) (lf 1990819) (lf 1990819)) (node (lf 17249050817) (lf 8560118005998136262698) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1597587) (lf 3522881) (lf 115461874925636) (lf 1597587)) (node (lf 1368103) (lf 9664004112) (lf 1368103) (lf 1368103)) (node (lf 113813212455051) (lf 8265006138411358617658) (lf 113813212455051) (lf 113813212455051)) (node (lf 7449960527) (lf 6272640657369000624136) (lf 7449960527) (lf 7449960527))) (node (node (lf 86321394720907) (lf 3408241) (lf 86321394720907) (lf 86321394720907)) (node (lf 16174669969) (lf 100066027552796) (lf 16174669969) (lf 16174669969)) (node (lf 119311441748119) (lf 136353133035596) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147447) (lf 7305676342096147333132) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182836931262867980292) (lf 98966985670696) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9076653869361651925142) (lf 918839882200645672) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709890863261) (lf 882810539720867852) (lf 123709890863261) (lf 123709890863261)) (node (lf 68727329366109) (lf 120956211920916) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 86322065875085) (lf 1080971125435793466) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564847) (lf 7527091336166825705524) (lf 1564847) (lf 1564847)) (node (lf 134155989721284) (lf 122607895412792) (lf 134155989721284) (lf 134155989721284)) (node (lf 3293449) (lf 11409391658) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000375941) (lf 3162443) (lf 111063962566726) (lf 10000375941)) (node (lf 3825541159) (lf 7084369458605781860368) (lf 3825541159) (lf 3825541159)) (node (lf 59929625468997) (lf 112163071557696) (lf 59929625468997) (lf 59929625468997)) (node (lf 1657386792662171752) (lf 7969759126551875895304) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 5301739535) (lf 3506553) (lf 5301739535) (lf 5301739535)) (node (lf 102816619602099) (lf 113260167282716) (lf 102816619602099) (lf 102816619602099)) (node (lf 1549304248956297302) (lf 123159664394326) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 70926621122617) (lf 882782500026875916) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 14429642899) (lf 119857706909736) (lf 14429642899) (lf 14429642899)) (node (lf 12416639157) (lf 138546787188776) (lf 12416639157) (lf 12416639157)) (node (lf 1843297) (lf 1004403881905946644) (lf 1843297) (lf 1843297)) (node (lf 1007727) (lf 97867675353126) (lf 1007727) (lf 1007727))) (node (node (lf 270351) (lf 131954482479176) (lf 270351) (lf 270351)) (node (lf 1630403) (lf 981883680853655604) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 1004421477447696454) (lf 1908841) (lf 1908841)) (node (lf 3522845) (lf 118759201898546) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13356032135) (lf 3178841) (lf 134153975529546) (lf 13356032135)) (node (lf 58827831894059) (lf 131951059927056) (lf 58827831894059) (lf 58827831894059)) (node (lf 61028197556239) (lf 9298276011418640646208) (lf 61028197556239) (lf 61028197556239)) (node (lf 16443662515) (lf 107761266884616) (lf 16443662515) (lf 16443662515))) (node (node (lf 1224996691971784712) (lf 3539327) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 7852204085) (lf 864786790262095912) (lf 7852204085) (lf 7852204085)) (node (lf 121510733439131) (lf 9150666047623862812768) (lf 121510733439131) (lf 121510733439131)) (node (lf 141303956283609) (lf 9002983962463372509196) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12416458889) (lf 819754099167117364) (lf 12416458889) (lf 12416458889)) (node (lf 12550824091) (lf 16912449576) (lf 12550824091) (lf 12550824091)) (node (lf 942183) (lf 14966636582) (lf 942183) (lf 942183)) (node (lf 1958079) (lf 120957419880486) (lf 1958079) (lf 1958079))) (node (node (lf 1237135) (lf 14362632278) (lf 1237135) (lf 1237135)) (node (lf 47834058006599) (lf 131953475846196) (lf 47834058006599) (lf 47834058006599)) (node (lf 1117024664621465828) (lf 15570108511) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3359023) (lf 9002893914660080746552) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 990893080339775544) (lf 1138821)) (node (lf 15100813457) (lf 1135030264486920288) (lf 15100813457) (lf 15100813457)) (node (lf 57729259970569) (lf 12214403126) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742797) (lf 7453115184498247565320) (lf 7315742797) (lf 7315742797))) (node (node (lf 11476787339) (lf 3228003) (lf 16375513196) (lf 11476787339)) (node (lf 11745452175) (lf 95667980976156) (lf 11745452175) (lf 11745452175)) (node (lf 981902380672499858) (lf 1135026961187029064) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 139104933028069) (lf 81373255860236) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14161191059) (lf 927848736091652124) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 12214255656) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555702301) (lf 1004421473286946824) (lf 53332555702301) (lf 53332555702301)) (node (lf 8255135803) (lf 828743702544842772) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698111123) (lf 927841589735833654) (lf 14698111123) (lf 14698111123)) (node (lf 138551351525556) (lf 11677532206) (lf 138551351525556) (lf 138551351525556)) (node (lf 7852597349) (lf 1004421476105519154) (lf 7852597349) (lf 7852597349)) (node (lf 17248952545) (lf 107763548586026) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1409359877) (lf 3227973) (lf 13154222148) (lf 1409359877)) (node (lf 30239724199943) (lf 95667175669776) (lf 30239724199943) (lf 30239724199943)) (node (lf 8634058124478226456770) (lf 1080966172667084858) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16175194343) (lf 7305658325498614562824) (lf 16175194343) (lf 16175194343))) (node (node (lf 112709673787525) (lf 3506545) (lf 112709673787525) (lf 112709673787525)) (node (lf 16107552912) (lf 105563585773596) (lf 16107552912) (lf 16107552912)) (node (lf 135804116066455) (lf 8265123241897275113548) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130791) (lf 9002776796880513089548) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537312389) (lf 102265520603176) (lf 10537312389) (lf 10537312389)) (node (lf 35737953558581) (lf 1008911876090232872) (lf 35737953558581) (lf 35737953558581)) (node (lf 1008927827197264028) (lf 909832137485139980) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 14020102025499227553884) (lf 7969939277134040809492) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 14832345243) (lf 12886237248) (lf 14832345243) (lf 14832345243)) (node (lf 11806492703664705568800) (lf 102266661453876) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047274535) (lf 14966882372) (lf 7047274535) (lf 7047274535)) (node (lf 3440913) (lf 9002983978956046925866) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1105927) (lf 3457359) (lf 127556637229126) (lf 1105927)) (node (lf 57728185999399) (lf 102264245534736) (lf 57728185999399) (lf 57728185999399)) (node (lf 121509793849541) (lf 8265069192104676802624) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194345) (lf 9002776794681489833992) (lf 16175194345) (lf 16175194345))) (node (node (lf 11745239183) (lf 3375485) (lf 11745239183) (lf 11745239183)) (node (lf 8929061901273753084066) (lf 131951865233436) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16711885015) (lf 136354072559706) (lf 16711885015) (lf 16711885015)) (node (lf 66527500640313) (lf 891789699281633292) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10134659209) (lf 131952334995496) (lf 10134659209) (lf 10134659209)) (node (lf 16711622839) (lf 981896874993221672) (lf 16711622839) (lf 16711622839)) (node (lf 12987084341976450695200) (lf 1004413777510744084) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105591) (lf 8560118003799113007142) (lf 2105591) (lf 2105591))) (node (node (lf 778263) (lf 927853686511222860) (lf 778263) (lf 778263)) (node (lf 11953940561512800755778) (lf 112162266251316) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 66528037642313) (lf 14966931530) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178789) (lf 945853785531105330) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9740061023700435124228) (lf 3359067) (lf 1044946171472969802) (lf 9740061023700435124228)) (node (lf 129205167022219) (lf 9150593946049359642640) (lf 129205167022219) (lf 129205167022219)) (node (lf 131405532717255) (lf 1008918473160097864) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315699) (lf 108860778528776) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956873) (lf 810737552788455440) (lf 9731956873) (lf 9731956873)) (node (lf 12416622771) (lf 1008901980485435432) (lf 12416622771) (lf 12416622771)) (node (lf 138003407855819) (lf 666607518017028104) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905641107641) (lf 9003056020057410568204) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 828750302433935496) (lf 918841538447507508) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 16845856923) (lf 1080987063388209192) (lf 16845856923) (lf 16845856923)) (node (lf 1925349) (lf 882810541734133802) (lf 1925349) (lf 1925349)) (node (lf 8658067569) (lf 8560262118987189125158) (lf 8658067569) (lf 8658067569))) (node (node (lf 1826959) (lf 15033720928) (lf 1826959) (lf 1826959)) (node (lf 98531217821732469624815622) (lf 9298122882434240004148) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136355549880550) (lf 1826924) (lf 136355549880550) (lf 136355549880550)) (node (lf 3506479) (lf 111063023042616) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1138823) (lf 3506491) (lf 108864805060676) (lf 1138823)) (node (lf 1466531) (lf 6641530507245635469328) (lf 1466531) (lf 1466531)) (node (lf 1663051) (lf 9150503894947532996662) (lf 1663051) (lf 1663051)) (node (lf 7584194637) (lf 8559919828922833928200) (lf 7584194637) (lf 7584194637))) (node (node (lf 13624500363) (lf 3178857) (lf 1044953868054364248) (lf 13624500363)) (node (lf 16040452239) (lf 7527082315773431414812) (lf 16040452239) (lf 16040452239)) (node (lf 1761367) (lf 1117024657037197384) (lf 1761367) (lf 1761367)) (node (lf 1135043461982863588) (lf 7305658327697637818380) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161240211) (lf 1008895937198424092) (lf 14161240211) (lf 14161240211)) (node (lf 101717107859607) (lf 1135007169977434152) (lf 101717107859607) (lf 101717107859607)) (node (lf 12839492372788972978204) (lf 1099000913752653832) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 16980598971) (lf 9002893894868871446548) (lf 16980598971) (lf 16980598971))) (node (node (lf 8043618171440365453450) (lf 1008913531129298998) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138551351476380) (lf 117659421818926) (lf 138551351476380) (lf 138551351476380)) (node (lf 7315693637) (lf 1004410481391730744) (lf 7315693637) (lf 7315693637)) (node (lf 3162371) (lf 108863060230186) (lf 3162371) (lf 3162371)))) (node (node (node (lf 106501) (lf 3162439) (lf 8560262135479863541828) (lf 106501)) (node (lf 10847144907794660253702) (lf 7527082309176361648144) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8634058124478159274122) (lf 123157785346106) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943791) (lf 8560036922513145774088) (lf 16040943791) (lf 16040943791))) (node (node (lf 7526974222789667537028) (lf 3309941) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1466419) (lf 981870486714122268) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061472918) (lf 9150666036628746534988) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880247) (lf 8560117989505461846028) (lf 16577880247) (lf 16577880247))) (node (node (lf 1237015) (lf 112161125400616) (lf 1237015) (lf 1237015)) (node (lf 66524816023607) (lf 112155286896680) (lf 66524816023607) (lf 66524816023607)) (node (lf 794719) (lf 1004418175020449804) (lf 794719) (lf 794719)) (node (lf 141304224719069) (lf 1044916484659019796) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14832378013) (lf 1080969474624847936) (lf 14832378013) (lf 14832378013)) (node (lf 2105537) (lf 864790089333997620) (lf 2105537) (lf 2105537)) (node (lf 15638257863) (lf 107764958199876) (lf 15638257863) (lf 15638257863)) (node (lf 3178773) (lf 8560118010396182773810) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9597689991) (lf 3227987) (lf 972886378411655238) (lf 9597689991)) (node (lf 7046766601) (lf 9298023783451228373008) (lf 7046766601) (lf 7046766601)) (node (lf 120960038027460) (lf 123158187999296) (lf 120960038027460) (lf 120960038027460)) (node (lf 7986913395) (lf 7231952413996934955016) (lf 7986913395) (lf 7986913395))) (node (node (lf 11745222791) (lf 3473789) (lf 11745222791) (lf 11745222791)) (node (lf 1482805) (lf 9150566931048665137180) (lf 1482805) (lf 1482805)) (node (lf 51133398278219) (lf 138553498501216) (lf 51133398278219) (lf 51133398278219)) (node (lf 113643749955258445145505848) (lf 115458116829196) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14563860617) (lf 138551552344104) (lf 14563860617) (lf 14563860617)) (node (lf 16711688377) (lf 1135019264605519912) (lf 16711688377) (lf 16711688377)) (node (lf 1153045214564942040) (lf 1004418175557320724) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 2056439) (lf 107763280150566) (lf 2056439) (lf 2056439))) (node (node (lf 1319063) (lf 1008918479804039244) (lf 1319063) (lf 1319063)) (node (lf 11953940561512599404548) (lf 9298077846437966217268) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 108807751488355205487820872) (lf 14093533247) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3309861) (lf 9003056040948131495986) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9740205152083120300036) (lf 3244381) (lf 127557442535506) (lf 9740205152083120300036)) (node (lf 1053944578863022218) (lf 819740897712603164) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1071978770998050958) (lf 13825065032) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 68727597867123) (lf 111059801817096) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10805715081) (lf 107212047974416) (lf 10805715081) (lf 10805715081)) (node (lf 16443154611) (lf 918833285130780712) (lf 16443154611) (lf 16443154611)) (node (lf 8191345281055680184474) (lf 801715506838388744) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136904835801273) (lf 93468420816916) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 972878685320429704) (lf 981891933230809140) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 9224227823600260169882) (lf 1135039055815114792) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925351) (lf 1004418177033715754) (lf 1925351) (lf 1925351)) (node (lf 8658034785) (lf 1044926380263669798) (lf 8658034785) (lf 8658034785))) (node (node (lf 4362346525) (lf 16913031292) (lf 4362346525) (lf 4362346525)) (node (lf 963883583311200390) (lf 9298167918430513791028) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7315742795) (lf 1004421478253002834) (lf 7315742795) (lf 7315742795)) (node (lf 3277107) (lf 115461069619256) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1204363) (lf 3408193) (lf 111063828348996) (lf 1204363)) (node (lf 3557105669) (lf 819734300642836496) (lf 3557105669) (lf 3557105669)) (node (lf 99740291179273090748661770) (lf 131953610063926) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584211051) (lf 6789068426640514777096) (lf 7584211051) (lf 7584211051))) (node (node (lf 1946296333) (lf 3178861) (lf 1099005860212736104) (lf 1946296333)) (node (lf 131403384938639) (lf 8264952078723155656732) (lf 131403384938639) (lf 131403384938639)) (node (lf 103367511432038939215151126) (lf 117661435084876) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135041812513980596) (lf 747674511205515276) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 29139004465171) (lf 1116999920441557020) (lf 29139004465171) (lf 29139004465171)) (node (lf 135801968418967) (lf 12482723880) (lf 135801968418967) (lf 135801968418967)) (node (lf 139103053766861) (lf 860285394758287372) (lf 139103053766861) (lf 139103053766861)) (node (lf 16846250171) (lf 9002902902068126203924) (lf 16846250171) (lf 16846250171))) (node (node (lf 10478164982626875818004) (lf 918841538850160698) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 516143) (lf 136351119769646) (lf 516143) (lf 516143)) (node (lf 827461) (lf 14966784056) (lf 827461) (lf 827461)) (node (lf 3293443) (lf 115460130095146) (lf 3293443) (lf 3293443)))) (node (node (node (lf 565253) (lf 3424585) (lf 9003002007648207601732) (lf 565253)) (node (lf 1035927981531652258) (lf 8043591143241168617488) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 42336231399437) (lf 918839882200711232) (lf 42336231399437) (lf 42336231399437)) (node (lf 8855513644349823500462) (lf 6789167505832317108232) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 918820095555379332) (lf 3375481) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 32439284424723) (lf 112160655638556) (lf 32439284424723) (lf 32439284424723)) (node (lf 66526963769431) (lf 136353267253326) (lf 66526963769431) (lf 66526963769431)) (node (lf 9150697582724241866934) (lf 107761535320076) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1237127) (lf 1335336) (lf 1237127) (lf 1237127)) (node (lf 66524279119913) (lf 119852807815208) (lf 66524279119913) (lf 66524279119913)) (node (lf 1843423) (lf 1098983321835044876) (lf 1843423) (lf 1843423)) (node (lf 1153060609606975708) (lf 93469628776486) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14832345229) (lf 1597512) (lf 14832345229) (lf 14832345229)) (node (lf 581699) (lf 8855301945472603127860) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 13289119814) (lf 16577781959) (lf 16577781959)) (node (lf 3375389) (lf 9002893911361545863218) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208351879) (lf 3359063) (lf 118760812511306) (lf 11208351879)) (node (lf 3959808043) (lf 112159850332176) (lf 3959808043) (lf 3959808043)) (node (lf 990904631520952460) (lf 8855446067257749012544) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7718199347) (lf 8560117987306438590472) (lf 7718199347) (lf 7718199347))) (node (node (lf 1187857) (lf 3383707) (lf 1187857) (lf 1187857)) (node (lf 3557187605) (lf 9150666010240467468316) (lf 3557187605) (lf 3557187605)) (node (lf 104576584825608357357961290) (lf 9150593984532266614870) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 136905775456473) (lf 9396125708) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14563942549) (lf 11678277678) (lf 14563942549) (lf 14563942549)) (node (lf 11585104751532957909034) (lf 14630469672) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1153045214564909216) (lf 1004400584578973734) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2023663) (lf 8560181054193896308774) (lf 2023663) (lf 2023663))) (node (node (lf 1269911) (lf 963883583041880142) (lf 1269911) (lf 1269911)) (node (lf 1026932878448541828) (lf 9298086853637220974644) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 108807751488355205487591464) (lf 14496292952) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3309863) (lf 7969876246530466807864) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1138699) (lf 3375457) (lf 127557845188696) (lf 1138699)) (node (lf 7315218445) (lf 918820090991149084) (lf 7315218445) (lf 7315218445)) (node (lf 12470512453668972421186) (lf 14630469704) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 112434676557187077582389300) (lf 127552476479496) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1812111379) (lf 89620666974236) (lf 1812111379) (lf 1812111379)) (node (lf 134702591025301) (lf 981883680853491752) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810525) (lf 882810539452432392) (lf 1810525) (lf 1810525)) (node (lf 9187586568371679461560) (lf 7305712375291212873748) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 6107144219) (lf 1080971125033140276) (lf 6107144219) (lf 6107144219)) (node (lf 12550840477) (lf 7084369475098456277038) (lf 12550840477) (lf 12550840477)) (node (lf 1990891) (lf 882810542271004722) (lf 1990891) (lf 1990891)) (node (lf 8657838145) (lf 97867943788586) (lf 8657838145) (lf 8657838145))) (node (node (lf 6510092321) (lf 1008926174237950042) (lf 6510092321) (lf 6510092321)) (node (lf 48933166964805) (lf 8264979114614571089974) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040943787) (lf 1099000919121363032) (lf 16040943787) (lf 16040943787)) (node (lf 3408183) (lf 12348915768) (lf 3408183) (lf 3408183)))))))
set_option maxRecDepth 524288 in
private def p36607 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x85482a50fb8a8643ea898c2172261441e1d29106a1cf084c8735211807a0f528cdd19b07a9483e08191d48f7721f43dd8124a41b16842f4920b8af21a623f0c8c30fc1474e0a191d302e1219644488649003230c4005209a4061a0a903c683240b0f54901c833116d480608091d4a3ff0a3c0478274a3fb468445b51fb80be47cc12051f98b8216e437d429f8ed20a7c0f851f780ce170c1fe51f5842e1c5c38882d4a3e7035c069802887ab0ef41ea51f18af6007412051ef874a1acc0a08326a3db14dc3bf854c89230f2c248419f82fa067a8f5c193019607c28f4c1f91116067c3e3c8290f8d47460ff91d0a3cf081c0b745518a6e15421f0c04507c147962a1853f09a5478e2dc85eca3c318bc3168588a3bf0e940a08322a3bb220c460c8c31181476e1468272a3b30a5432782aca3af1d3c3ab873ea3ab0ef401e812523360f52248c6710921474e2a190b7238e1ae425b4491823212428e8c5370efe15348a190b2a39f0f243028588a39b011c87643e380920f8a8e5c1d503be05ba8e4c1dd03d605ba8e3c05b048547162a085430919470e2e085bd0ed14706100816ea37f0f2c0878490a26b1e0c89a51bd879612428ddc5ad00a617748dcc075236f226c3d3c87d0f4d46d61038176a3670504194514f878e16dc1fc50d3842616e411f47e7818a0e74312877b229e192c86987e6a363031414550558c0a025c13b50378b221772775c63b0c6e1622264c49909910f461de83d08abf1e3c2af4ed394b2027c5594ec39d8640dc20490189d87103c20190549d7b3af47698ec3087a3baa769cebd1da610ec7634ed5881e16441ea4ed388823af676a8ed3088e3af28d7c7570e9a1c028d6c143096940f61d186630cce0dda221c443087e40f28d5c039234d46a60ea81df02e1469e2cb83d6906721f441951a583aa077c0bb51a3a1ea04928d0c87d0f75467e328864f0ed1467639e869aa33720d43dec81b0f7946662bb85790e4542de2e190b688ef14fc0688476a32f1e4c2ae51958c4a0e7c062828887631dc41cc81ff0761464e31286150c9146463b983aea31f14dc3bd854ea31b196c080918b824a0b0c8c4c7f30f6d461e8b187810ed146161e385450a860ff28c0c79323011bce37086f30ed1460e150809101b610ca3f9c8cb0fe5460629f82110abd45fe06880f882f305e4817859b211d05e62ca8597206105d60ba81d702f145f608c8494861b0e74186407180660f4c038917b8f4a20b2850c399214145e601983d2a2ef40a42258ed8a2eb023421851738316061c2185171903a45be46f87e6a2db076c0f680f8a2d722043e0c8d30f8145a61049167828605da8b2d0d31095458e38987110b1102fe2fe863e817702ec00780be8483084c1205161811a10ca85bc213216d457e8ae902f22a6407a8aed15d087e10f476f515da0ca112c768515b9cce4566740843d1ced455e2d086ed0bd145560e580e4a2a7111421e8ebea2a31894325514f8c4a08a414550df8a8a036c86f514d811a10d28a5ce671d02112c7085149a29240bc2248edea293111c2268ebea28f3b6c843844b2055451629b81ff2142153c8a1c825110f22244435141873a0cd4850513f840e03e40b8808d227b011c0848028a2770504104834b02ed44e6387818306c144de1d1871f226b18b43b451338a820e8c3908768a26319c408c82d0a25f0b8c896c101024d44ae2c98224a25316c402a83eea24f081c07c512580e6448e3e887a5919a1e92890c10d223f011c0dc8134a23b014c03a47038e2e1da237fc7030e9e1bfa88dc7830e7d446638a873ea22f1e6441551158e4e1a12889c04101e602e2888c199024d443e1008172a21b02d40d381b103e1442e41788a191762282884c641055d03c60da80f101691e763ce88b50d09441e35e814d064d441600b800f00f9440e011800f07c144060ad814f03e143fe2cd803d07ad0f8e22a83e2a1fb040c09350fb8d7a053425a50f983f2074c2a687c911be21fa87bc12721eb1f543dcc8a30f7143ce36c86e50ed10f7e02483dea1e31ff446f88bea1df1c5427c50ed811602d2875c53f0abd43a636f86f10ed143861e490e0a1cf16e418b8063048543960ae90e382a207c2870c605012e10ca868c00521b5042e045828d04e90426085810903e11f6e86887daa1bf18f423b50dd8a8a18f423d43dd878a0f72857c21705f242ba86dc65b058543660a0834702dd435e2a28476a1ab1d2c32588dd21a7237c45248479196211a41bc3c507c51e663cc8836a1a3232c44b50cd878a4332867c14303e121663ce885887db16b41f648998bba1e6e3cd88988fef1e743fb48398f3620e23fac3c507c11f763ee88cd0fe943362d283e2a197043409a50c991961f6a863c10f0269431607490c3910a1ec645687b0a183051c0a58028a17f05240a28028a17b04fc09e8028a1771c540c584f8a173031407350b780ce090a85ac541084611da0e8c1d103961c241b1872f101e237c46750b387320ec2178c2f1021a0b42350c09f01c11a6e35085710d3542c6858833d065e0cec58a50b1a162302c1988b32a1630ccc19f8b06a15f043433382d0a15b08040a08176a157061c0c584349ce31004207840b1ce142a63aa8753214f017c03181f0a147012485150a5808e04d2702c031007600dc70250a388a20f8a850c1ff075d) (ReplayFast.packedGroup 6 0x4ab625e83e725571aa409d84a0a553050419352558c464952953c0c708da102432552a5a166497c07252a3a48e1922950c72f11b71f1c46d529f85023aa294ec1830e1e0d8a755ceab05023eb2910c1a12442039294dc18309c14a660958028a52f07640f38170a52b16e4949c05b04814a460f38172a51f1dc428686192437486c2a7515583fa1dc4288854f110222143e087b1013e45540d0528d8c66194a945c5b904814a2692f90b2a50f1dcc8595285a4420382941c18b09f54a06311846aa4ff01b4073527d8b860fea93dc1e101f149e638384e0a4ef095c7405275884613ea939c20b0ab9496e0fc925aa4e3072c937c27b06c549b621190dea4c31dbc930918ea4731c24472862504be22948b7880f24720a220e8c7090e5e0744467916f051149ae10285270ab949a6211864d832a1c8427d46478c9a1d0c323526783ee4992930c881110a228c4559260a4cb1df485952638a3a1572930c72f0e8e192292fc7b3104949062949240a4bb1dfc859525ba31e49668b581a0a4af1dfc85991430a9d4956063846aa4a716842f652519156192a927c17d0341493604680bca49706848b5854ea493188c1f3846ca48f209c4585245841e1572921d2310aa14906102855ca47f20fc91d523d837e157291dc3e7082548e60e58362a46f016403e52358c46192a919c54f2463221c457522f90961eaa916c3b3072d48ae315828aa45316e48e352278b4616dc2f6522581ce488e8d8864aa4431ec43e1521f90b220c290ec1e702ed486e3979219914622028fdc20b21d547ae05881c0a3b720cc3e551d3912221fa862c1fd014643142a7405980ae01640f8479f8f3e1f2a8ddc1d3112946ce072864923631ed445851ab8c6211e28d3c59b240d465e3188652a327031c0735191915619228c1c819111545e612e8362a28f046433882d2a28b003400c8134a27f0f2489f429f874e0a7a886c047221943e629b90f8a283084c8e95135874a46ca897c409237501c61de8070a22b0f248c14ed5842647ea473c02f024923963b7919291c7165488a48e18732451246fd149228d1a860fa86a091bb15048f54443888a110a469c44b235523460198ed48e271c4c89a48cd8426476a465c39f2361230e29f919691770e648c848ad877a469a444c3bd22f10fb61df83ec90fb1dfc8a040f1808203c2439c03d225d042e10a810a85130e7c144482983f642e22a7c5370a9d0fa61df83e887df0efc1f7430f873a0c3a145c39f05150a1e1cf8286883f0f0420f430b873a0c2a1afc39b06bd0ebe1cc83ae875b0e641d643ab87320eaa1e9c3bd07a50f3e1de83ce87af0ef41eb44838786120a1f5c3bf07d50fc61df83f088ff0f0c23f44878786121a240c3c30901138629c84e088d714f423544df8a72137a413c829104d20664148818900f20a440347f190521fc23dac8290f69074e44481d28f8b22243e2485191122142421c88910e51ece44487b290372224421400b9036002a3ecc81b0fb11ea640d87a88f3f21f43cf487b90fa21ea436c87d10d9216e43e885a915722b4455484f915a213a420c8ad10811fb645687ec8fc722b43f148619186218241fc8c3107d228e46988d090e3234c438481191a620423f2c8d30fc9224646f88908f43237c3d0486f91be21ba42fc8df10bd212e46f884a901f237c40747fd91be1ff2355c8a30d5522d645188b490f3228c43c486b914621aa406c8a3101921de45d8876909322ec4244869919a21a2405c8cd10152236465888c8f2f232c3cb48539196214a3a5c8e70e9522f6470874a912b23943a5489391c61d2a448c8dd0e951aae45e86aa8ad722442b5488f911e15aa446c88d0ad51f3644a856a8f97224c2b541d38f9a074a3e4c7cb03a51e863e481d280171e84005479f8f3e002a3cbc7970015485e230843486bb0e6c1ae436187360d821b1c39b06c5127e29d849e894314ec25044698a7a11a2236c53d08d910861e08420883b0f0420e4485878612122a6c5370a99152629b85488a9714dc2a551ff842a47fa8f6c1ff23d90f861e283e0a1df1504877455f8a7e157a8e3c213238d0f8e1e283e2a35b150c8d651cf842a473a8c7c1fd231d48563bf90a0a2e70f248b95175879245d28bec67122f945361e4914ca1ff0ef487f5139873644e28b0c3c922c144a61df912887bf0f141ef52138b461fd285dc52321750a861d382a088f7151423d4271842a09c213ac21504e909ce10a8272a1470f2485144f58a8213d21edc3c507b510de1e4843688630f24218442f879210ba178c21705e111d62a2847488e7151423944798a8a11e2192c3a506490ca61d2832886570e94195448d879612321bbc3a306ed090e1098242847f084c11f42458426091213bc21504ed0b3610b82cc85a3085c168449587961252247c3cb091d08f6109823c87f70f1c1fd44b98a8612e225bc543096d12d62a184b486470e941914327874a0c9a16ac21705a90b3e10b82ce85a7085c1694279842a09e21fec3c707f90fe61e383f887eb0f1c1fa43f7878e0fda219c3c9086510d61e4843489270f2c24944b18a8612c2259c5430965156e29f855aa16b18c485a44fd8a8213f227cc54109f113de2a084f689f7150427d50ab879242aa2acc53f0ab1155e29f85568abb14fc2ae51f7878e47da8f7c34f23dd47161e591c4a0ab)) (q (ReplayFast.packedGroup 6 0xe941d38d3b04fa34741778271003e0b326a4c66705e60b3a67ad3e51ac609240798cf499ff510c9f782b71ac6349c6d88d49007635fca039447044a092467f54478206468a67fc0f319fd5116028806e9aff0b5c1758d7ea8870e8c1d282f5268151069f28d72a77f20043d74d638ece1d546b193be9a2701cc8db85da99eb33d413e8d129adf35bc13e8db69a5f3474a0c8d2ea87f16b42ed543d8ca60acaa1dc00d0fe950e633291bca86f040c0925435844a4af41e95433880636faa18c2e7044950be3d3806ea85b00cc1ea917b00e550ae12c8033285320d43d48074a84f1e9c88e5425866a3082a11c4e309194bfe01f92ff0449508601d82532731507e2bf86988bb34b8c2ec52ff8fa21e6c81b4dbba5fe08926bfc3a3074a36ec9ee8d7ea83b00cc204941b80a65032a0cc3a3074e505e302809704f1505601882e12255504e9e388e2a8174b8c2ed4d63a816358aa08c7970f9e0892972c59325ca44aaa07c59d05c20892a06d12300e943d608082df21e9502e1d283a721a5502601d82e521e9501e1d383a10555501602381bb2499500e02583dca80316b41f453ff89c645329fec4a327f701741fd53f9810a17ec21053e983324fa21f1c5a507c54efe1d383a1277d19fe3ea88b50cfd4fde0f481db02dd4fd63328696a7e700ec09253f18b460f6a9f7c3a3074a4fb608c867105a94fae0228836a7d31c941c953e78b460f7a9f2c3a3074e4f5a9f1c65b0202462c19b93dea7c3196c080918b06724f7e09291fd0d054f7633382cea7b74f2411253d9837642929ebc08b04e143d609290f522554f5601d93d3824a43d41125037880216b481b53d1894646fa9e7c4a3279b16dc1fd53cb8cbe041c24153c98d064f1e45a87d4a78b12ec0b853c38b4a0f829e0c65b0d054efe32982aca77b168c9ddc04b0fe94ee657d833517754ede2d183e0a76b430c9bf53b3874a0e9c9d8c05b04794ebe3128648a75b0e6c3848890a75707ec95253a9904e1d2a245c57907f2122c25c52e98cde4ba2397c7090e5d4e9e78482eb20014e9605081f503414e8e3c79244a743083c2af539f8f2e1ede3db8124a5d70324975539d828605c2431c1cb01cd11ae0fe80c708d61542427c0c710c6217c427887f08da1d0c9bf539b8062094c2ce82e7273301d49cbd12304490f46028803300ea45ec1e85395832a1c8427c533b8ee24cea9c9c78b0df94e4606580cd005106160c38185271f01ec03c8028a71b082c985c7852615497e92f83aea71705f43848360a713084446153878ee2140c2a75385840a156a9c1c20f21d54e063bf937ea60307f4980537f83fa15429bec6a902760c3a9bdc25f25a94de628881a0a6ef20044095375902222f29b9c51116cd4dc62cf83d4a27b022c10a913ca6df142c66b536d83f205fc2829259a4b215329b5d36b20221b3484f536b8d921b3c80a53698b9e2de291ac5d124694d9e0a684b8a6cb1c1c90d506b8d4a1b52811cebd0886408c225906a8227045c08981f095b31434287850115b14d8e286850f15a54d861a8816ea6bf1dcc383850725994d761d1818903e14d6e3848ce4a63f09d431a931ea6b318f406d8478a66f04ec99b535784be4a72994c811103d4bc699483d2851345c4144525d83fe49728c8c80f06c51fa638787e88c27144c309876f03f24b5c8c8921a8be3224497845ef8bde15b42f85355818e07d49a9d2d726a3430c07252fd8ef607f497e47c98f9203929a7c04101694d269a4818f05994d268989349059d4d363018276a6971c1c39753498cde13e2235c46b268f213c442534586461adc1695343857244e29a0c10d05994cfe0a684b6a67b050c25b533b8a9a486439641d184be074290dc77124354ce61e583c909ed1fa612f91950fd20d8a99bc6a906194cd6215819309f54cbe211932ea6671dbc0fa8615258f027c8d9484da58e2132998c18f03e14cbe3a6875109f6078486b48db91b60682996c7c5102d1fa640887e8a54305f438492a10341498630a9260a32322143a39190a657011c05a53298bba4c9e3cd882ca64b08149685323808601640145321808a0f7298fc60521ad4c762df83faa4eb1c5493a531b8f1e49ca98cc14102e54c5e2b7857f0d394c5630b8edea62739fc1258e30a623168434e530fa0aa115a986c4ff0f0a49ca985c5250ab94c264388880a60f210c2705305840a149c9685303a16606843e28824a603031c07252ffa57a0f5297ec623018e46ca920c78524814bee20b90dea5f3050c25c4845830a061c01447b58f6a211297bc665237d4bd62e9806d0c8e46c407452f383e20c6c15047c98f621f22978c8a50c9148962e9806d24494b2e3b992caa5df212c23552ed8d6a1da2975c62b08d54ba63358768a5cf18ac14452e58bba4b8e3cd87d0a5c320944438550a5bf180c13c52dd910620fc20952db818a039296cc75f05414b5e28887710a9d4b560be92d38e120d8a968c78f0ab94b3e2d287f4a19f150c86752cda1661cbc451881ea59707ec05192a4908321044425299825e4a62964c25f06c54b1e43084a0a58b13348b3525783fe495a921d2430c914b0e02483dca5831e142929244a57f089495ec7d910694aee8618550a573079c0b752b78e1e106427052b5a17e0ca2959c511255d4ac639084fca55f07e404f918f24b622140e587b101c9) (q (ReplayFast.packedGroup 6 0xfc1ea882d0f3652342ee53b9a7722ea2a68c3650729533e2a18541238a123c2b880110fe9533600083d4a9970c44a64c3b306b1531e9e1816d1b2d53162a285431ace47dc6e154c3a8760fdaa60c31106b14f6e12b859305ca50240039420a78b07740f593c4a57f06e499552078082357e079807c8b9b150c2a28d5e8b97095c11245c98ac2159c2e4920707aa172c95f45c98ac2159c2e485cd27b54f1e9e38224a97f20bc450c8a10c3552f60dd852e9b7700fc2058dba9abf360c8fb8d5e9ad3150c2a28d6923ee3712a5dc255044916a62d685a91b8652e62a1854507e9505612b94148f4743243d14cf38496095c67954b7807e36eaa5ac08b04e952ce0dc9494a2430b5ca2681651b420b648908d8ca73301449cc54b186220b3aa57c5410a8a023421b54ad80921fd2a55c5410a8a11448ba54a9880a10046da54a785a20ddaa52c50b2947144466554a18cb21a0aa4fc10705894c9e99383d48baf175c416549d881e2222a4dc1990a6108de2d7805104a208daa4cc5430a8a014c0288dc923ee35aaa4bc2811bdd519e0de853f0a82519aa15c40f285552561d982fb072d524e20784011b8651cc68445fb8bf62232a48c1ff0efe0ebc8a191eca91f0ecc15a54798ea61d84a3c548d8d824792a45c1631a19522606381fd25774aec073548784ae4472a42c10d05a5520e684825116bd520626b87cc8baf1e6c2eb547f8cce043417c82d2a8fb1b44449c8c1112547f632c91fd21f9215e8ee86d6800710f42fb885710b221244188421000622b28c2c05d230951ee29f854108aa06fc297547982ca1bec8f25477a8ea472437791e4a8eb16949dd54738a8615149e9479d8f3a20c221fc43f07ad51c6008848ea8df14fc2a08ad319a2141466b546d8a821514a35c0970c0a10daa34c66705a5519e39e8530a8cb005c05a54638a821514218842f001e15bc41b546186ca0e3aa2fc5430a8245f2a2ec3650719516e12483d0a3fb47f4342545985fa1cfa952c1fd018e4a92973c0c925cd515e0fc92310a9d21a62628869105942863bf90a1051303243158288a8ab49441d754538ef6463c918d2310c954dd63879375268551463be83aca4a34944411544d8a861504a26544f8cca4712a26c10f091d45f61e5917ca8230bac11253d380ba0fda9c2c7850a524e129cfcad326cf140c56552cd8ee61c1c966527d80ce49f28c4c7890e011c0e3c18702824b040432d82e3024a4624162527ba64e176a837c1d524f53bbe02a82369c9b16e4693481190220d8270ec27b1c99385617082eb1c39383e2bf82769aff216c3fc4d6f81060f6a6adc7890df234fe3af86529a771c5427a4d3584ea15dc12043d98c0a10d2041c049008a012c2d283d90b46020a695c28d048121760b5815903e1162e00380748107020c2c58e8f05023caa306c2e11e01162e2b7858b0ada00ac007800d1a4634ac32c810307860bac6978e190c1a120c242849709aa0fec21a8e0d1c1e16b42fb84d70ad6385445a87b90d0a43f439281990a651836175885d10b2214c3ec88b322561a1434185cb0c1a15aa697c2811d0134ae2c5810305d6095c9e94d278622090a691cee10502423a041cf290106427c1408eee8107040c2b7856d005634ac7458eed05d6348c32c81030056003c0068483090a125c26a83fb086a416c83780530106349a695c2811db9349e175810307864e7a691cd7f10b9347e0a184b29a3b1af49b34d19806e00c47054cff808e04d467ac01f01792ff690f83d6845f08bc1304baf8b3a196c11282c304c71fcc3e742619a4e4f946b7423184c60984115422f99fe358c0f481db007e167c67a8d1f1a320b7c080822f1a3a08c46918307048e08943e790c90fe60b0c2b386550cbe08e469a804f00aa34ac0b983a3074e128c1fd91bd0aee007c13c426585fa1a6a118ccff1a3e08bc68e810105be167c01f83bd1ac60e8c1d283a704ca34fc17e8ba9175e2df41608229044a1f3c3ec823084cb33fc68f822f1a3a5064697810105be167c01f83bd1ac60e8c1d283a70cb6356c112827104e601fc2f98d3b045610f422d8c14845708ac116879e845f040416f822f17fa348c17e82651a7d2ff66b1830717f908be6b183a3074a0e9c5d48baf045e2df29f4c2fd0dde46728d1c1f70ef24c0a6c8c1f7260533d667a94409ab70e8c1d087d70faa468445a812727d21a12132c1010b3e00fc1de8d6307460e9c32d91a3044a2ff4115822d04522e0c13082630f3d08be132859f007e0ef4114822f28212ff61d183a5074e2ff412f8b8099eb09f46ad8d910b3e00fc1d383a105be33d48d1c10123451f36083865f090908c66b183a3074e08c411787cd0f2e17cc03f8278a8970c1c1a14cf5844a33d415554498dde1a6a464c82711914ffe22993fea8871de41d75407906a1ef409053ef8d0a1eec45b518b8ade15fc34b4df189ae12126ecc101007a462a6d8c8351aff1ef40924cff99fe167c2cc8db699ff33fca034d518022007c05c4d49802e02e2685c5790ae217b267fd4431aa2358c6a4824701be33fc01f82e5044a1f5c8d087a7288a35fc9f780f3286e342a6bfcd63007e091c17282250fae46849f794371a69352667f94431afe00fc9f78d511b3635246d88dd89a9335246f84db185d6511c1124d7f99ea35fc6914d4987460e946a44d7f8746) (ReplayFast.packedGroup 6 0x55d628f873eaae706541bb557180ce0902aaac0632aa955be30a861716ad55b62d782370fb6176aab5c3af11921b5aab4cc59236e334a738c67b19b539a67428e711cd1559e0ca818b072912ae03284ab07f555961b382d2991f2af4a698c8eaac71db433d86d4aac31bbc2d35465801a5192aafc36526bd557634d85a6aab70034aa85559835602d2aabc43d1111555618b8242aaa705b40aa84b6a36f07fc8db5551811206ac05e484190821542aa7c36b04ed55360fc8856aa970f9c2505549821a0b42aa3c1bf01755516204840f203946de3bf92e1242901ce8db8072a1331b2c84c55439ffe1b2c84755418e1e474aa9fc01f0169215e26188570aa154f635386d6aa7300cca9c51dba3b643faa9dc05d229d54e6039917b111147768ee85509127224c36b429b853618fa67fc1bb19fd1e8e019840f00a208dc3d18072aa6f2d4c30c8b76aa6b01741fc55338cb60404162527ba4f60f4aa98c10121b554be00b8274aa5b024c13a48d98ee623629f0c2e927c14f8e17493e2a9ef17f490b45c9807e17226ddc5911b7551161269444975f0b845d7448b8032122a9b2c50326c943d601d90f4a8130964a0452ff8b224bfaa10c2e528414de60fc9378a47b081491e518d85c6463288ac3a7222953d6a7b94f4a9e30454a7854eb83f253aa2e5c5930b9554ae079934ea91700eca45443f807210fa264c59109911c0e1d18702a6df14149b7536184124d8295bc183256d4b5e2cf83ce9a3300fc68c5263840a498a943c1f7250d4b160fc92d6a4eb147c93a48d384164b12468c3bd11a5230e1de88d0841b0834461552981a246aa85dc5412175549e1c783972a4b06241bb549d8b225272926c04908a24932a91c59b2a4310341ea551f89c610d2a8ec109026952ee2c8803f29754cfe35e933eaa37168437591e2aa3316cc2da876885e7199c179869ca897091c16c944a9a5716e469555178b464faaa8ac6a70619544e28e9324aa23062c27c550f840a1562a86c75f0eb219cc8f0550b8af615cc2f3550980ca0fdaa83c1df03ae07020a3c019028e122aa82c5fd086d540e2dd83f8aa031d9c3af8543029612dca7fc06103e153f610180cd03e153eea7d94fd29ee102481654fda9ea399aa7dd4fb29ea3992a7dd4f7202d53e6829840121193f5e6978e109f87040487b460d8c1a0b7c1758fcc8c1b18347964f1f9f860b8416f8f1e9f873bfc1758fc29e733ce47eb82eb1e093ce617082df1e7153de2078403209d53d673f84011cdd3d7e20784031ebd53ce8e190a7048553c60f281e329df4ba416954ed8a8a03440f854eb8a0a15326f8c4bf1be1337e29b853b19bd0bb615c82eca54f188c063882510461ecc42888ab254e039aa74c6350b114cbe28c8423265e15740ea81d909f61d6486b530383f21dfc98148e18efe2382a73c6150ede1922a72c0c70c4611b2a71c2110f26156aa70c6670d2d536e04a84eb08694d7e0458276a6631d443ac873ea60f1e0437c48dd840e23749c7854126612366283870726964d7c46c81c3260d514e3119452a98f42f40b753cb86aa05ca8fec1f9034144860fb924e9be31ddc8354dd580760bac8fe4c899baa51b46bd44c98802484208fcd33023e513c26494c507c652ac6f28c891bba135c6e74c899bba150c2a08499198913268908de0892b040c6f8411fa24253141df85a90a821514a5494c70b22047ca4b8d55289a132424a8d391bfa37dc6c7803f0cbe3224446882b07a610e421e91751ba132262f985f7295e374224ac4c9023e3554a269121298e3554a6294a9092a05842c8803f07aa20ac41a88530f52521c6868cf909324f2a264d4c52242047c6aa8d67215e0c44a2684958ec2171c3a98701295237842a18d9f0d9e322424c8ddc823f531c2c89121298a52a46b3803d07aa20d43de87d929c61254a2f8667099203ec08194db023e44ac12a8da106220bcc16844c9a8be164401e83d5106221ac08e8d67298a475416b94e109923772a70c1eb03ba538224ad4c52242531ca548591092a475416f8d8a892b03ec24a94dea9c7531c2c89121298a52a4a7194dd1b1d538e6b394c722425314a548591007a0f54416879b28be37dc08191d505ae0b946d294cb0d82086481b54e18d82532c0b954df820604046c654dd82020b7c8ea54db8252048416b80fb020212546c6866705a20b941888da0a9b3141453154d7869605caa6acb5d097e2d8224ac5430a82199424a54c7a98e513c6d954c7a98a44846da84992952150c63e53db8cce1a6287bc03b21ee0892890d12127b636baa46c1b923994f6ea468d67298a531c20494d5005e4f6c6cf86ef29ae43d46c554d5a8ea3552a63d3c31a114e7e9cf8acca91b09548908257298e3422890d1211a67525c699541d851a0d94949857704e54486a6284010b225234890803d07aa20d43ec941d04aa522e1728224a83b5314a469121007a10042c883d5106a1f646b3944f1b421bbca0e85cb05ae0b7ca658d8ca83b36840b68d0ca24316446aa944d02ca368401f912104aa0894a0e948aa9a71ddc9b6548da91a05946aa803d298a10042c883d5106a1ef46b394d529a5535e17994caa9ab531401e84010b220f5441a87a9290d534e0b681651aaa040c37793f305ae0b7ca658cf8a91b523412a8d9e9abf010402d8d5ea91b531420085910b52)))) (q (q (ReplayFast.packedGroup 6 0xe7cb15569d8ea203d42ae9383258603b4b48863b0c7a57aca7d969b89a217bab4ac2471c6154067ee8e5b081e3ff2244c9bf2d29052e31e863b078e0fd4a81814b00360064a808eeb09125a661c08196ad2f0d54b315695937a3baab49c2952d230e1c1565313ad1a4c4a8eec16502a604c48ee48b1964a2d0cb3388af1162221c41391ed24ce2d049208a7cabd71d9c3b284ab2a0657ac0f84cb78baa174c65b568f84ae09247a0568d84ae09247b455c5ab8a3912704c27d1c115a2e13e8e929f6309ec7d84e1d9c3a3862755c27d1d555a262cc9125806244941125687a17a05dab42c05300a23d82b41c03d234d5a061039676ac9b19c4b26567f8b32089203bc03100ed58b62c994209f0309f47a04c9784fa38fa63cc27d1f0130be02980511eb9308e1cc8c97184631e46388c8d2c5a30bab3ec2f52c1d51663ac875128b156363bd9230a4a31df49289266ab17562c13e958cacf714146505605840e03e4b149604acf31de40be8d90ac8f07dcb2355d58ece433c27395d4acef05bc0ba96758286134ab39c2812021205640a87ed25cd59c63b387652cdf044c247566d8026008405e566bab56173c918414b8ebe16ec0a59632ac1f1d643af960eacd31df41d756678efa1922b32c4031d99490e3bd9242a28707fc3bf855122864972322c77d0c89598e3a8875f2cc31a4437d562983ae079c07c51dd82de58a409980bca3074b148c192d49be31ddc25f91dd1be1597e1688585217959760f88019032d596e0ef81e7013242f23ffc7ff2a29201e1cd86a706660ae43a588071032492ea8a902583920d82811c3030ae20b5275ec1fd2495110e75e9023088611342249024a4970284287924a9023015411c47ff90221ffab2cc51d2505595e3de889c98c71de4631506b8fda200a464c8c920d559562668172aca73ff43649000aca33fe484186cb20fd593e0ff85508e53228c394564d8232124ab25c51b0e7d592609891c0ac8f1a9c19b963cab3b0154ace564583fa215aaa6c7772a993b2e76584091dc5527e32d949eabab1d643af95d4ab431004a1f4c638eda318aab2c7670eca1d7c19581f12aca1d9c3b281112b4121064208412ac8716ec1fe56418cce0b42b1fc0d108e9317e3bb877918bd58f63bc956aac770334034504b9cf6412c204907e98471a943538c22ac7339ec8148403209558de2828c7eac6b39ec814840f20fd58ce2dd83f48c7f15b431f49fd93fa58ccb1a84bf138127f64fe8a0cac6b130cb1949fd93fa12f44e4563393f613044e2463f8ade18fa657c5130a1632ba5d5c6a5175558c62cb9538ac5f17f4219562d8ef221c2b15c6a710e158a63b387652c4f022404381f0ac4b012405a5623801a003c06e5621822a0d9c16655a980c20fe2250c6a507ce56a4250561f8bfe09d2b0ec2b9266d586e2878b4a96d72dc425e8b6aaaa754d4aa95619812607c2b01d0bd2c0600a2b0bc1a7017958562c3849286bb4cb41ae55f7801a005c05e41478c621d9c3b2875f23c243040a395f68a5314a49d155bb802e0fe2aa0c5372a8253aa9bcc5112b764de2b09c5ff04e5584630a861717ad583e3468672ac1b085c195560b89a24e82b04c5b30bd5581e00d83f8ac0b05bc09681332721580e096816eabcb0d1caf256018af215fc31f48718a7a4adc3878870abff0c9c1928149048157f63ac875f05960cac0ef8376abf7084c10b8324abf317fca5a48bda75a1c24467872c90e321c445e55f7a72207c2a74c63929d157d600a8023017957ce344873eabe3149c92253758efa4dd20a5c4b50962052c1fc55ef87960f1c25855ed842e0f2c3388588abd7003400b81ad017957a619b953cabcf05041a791b4abcb0b24954484d818e2132af1c6650d3957763b895dca243029489055e183160702aefc0dd03e157762868548abb719ec5b351fda3fa152aaecc08f04e9575e83f90290802412aaeac4fd03be12e2ae9c0c9109b04ec42655d18cf62bea426c3e70d5221327adcf5f1eb5573e7fe8fe908023f7220ac5d5082957360c5852109f5148e2919282ab970d9413955c98eee1542ae3c4091db957167d2840f1f1d570e0a6832aab83084498555bf8276127a9bac39d26e947a68f4854eab7b0d3437d55bba2d615328fed16b23f956e61bc82d5060556de76e86cb1dc156d67088edd081e3afaad9c37d070e0b4a426c84d08d956c62889490a9f353e481855af892213f2ad6c1f9249d56ae3bd8550ab5307342364ec387ce3c7a734cec31cd1569e0a58244a72f4e5c03755a5807e0f5a039c05300e650faac6d58d1d01568e1b881f0ab4304540f8559f81a2022404694ed095611d2a63c5750ae6531aacec5b107e1566e01f80371d8d56660a68328ab2f00fc1125595806200dc70c55939d02422c2049050ab23022c722558f9d164104201905aab1b40bc20190509ddf16c4777558b9f1e3e5c2018e44aac30454ab2505783ee22ea80ec6f72ac1236e0bf88db2695395672a8e871cea0ffc7364e559caa407420390389cab100c20690569c4b1bdc2f74e159c2a389416f8e54ab13559c27d41a586ca0c0a0d1c1a303860692ac3c6c10bdd56161b28392aa87550c845558380c6090aac0c3570bdd55fe22a83dcaab30224aac557d837e115aabdd35f06f643b2abccca50c2a32a242bc77710ad55de30a861718e9) (q (ReplayFast.packedGroup 6 0x5a8e0498fa6ab1b0ce46014c8dab1a56aa609d6a31803304c19c834118012da65b48b3a9827304c19a8c44957717442ea8c91191a141455d56b19ffa092c7a556af9d6609fc7c156ad9ffe3acc2258fdcad571ddc2a656a98c36442c1e756a7848e3da2b40c24b1ea559e62248eb2828f03cc7d34083810618ccb3c81471f4d020e041838701e65a047d356939902321425f8c7c9f4f4a7c7d3827b1dbd3a96140827d1d49598e3f088209f633ec4776562b84963b72b02d605202e1014816560588160ffc827550380ba540aa2cc15503e150d662b8aaf0a0a315243bc05b25f120be1eb851510ee20ba890c5090a1e332a7d6caa704522a3a755c59f007e50d273ccf57049640b2577c59b007a481434349ad93ae52444d6414781e6020e04181472c522bbc8da4b219d563eb2577c1472c52020c17d820702e1020e0a395eb0c9e18cc318862f0c3a1d7c57783872cc62c8410792c12746146c07c84ff2c520334ad492f907020ca42668083049a58aa590c1472bd6193c57796630c6618c4317875f040e03e406695a909164be41e5824d127e5812577c1472bd6193c31986310c5e1874a2c84ff15de083c960851b01f20e0415480cd2b524be4b0584cd068e020c989962a81075a4c1ee83db002215c404191bd163341dc82484091cf12bbe1c595eb0c66051c327832d28b213fc1a396a52cf20e041c384bb2d4e4c4c27f8b1903ee52441d59121103a147c4078aee96332b9c58c825f1f4d2bbe5908aef26ae2db2890d1d1075620943e2967116a2448459056a7ad4e59c6b388e8a9f4f4a7c7d356a7950e524453d4f75866e2c3a71ace3504ae09247ba56a58b7a08fa919c77b24661922b51cb25168a0cdc58456a18d9e2d9214dc5bd05355a7613e8f86a53f09f494f569381f245fcb4994faace359c47045697964a23845a05693819a540ab48c5930812014c892568b96aa2c9c19b8b0aad030a441564e39ad02094c1238e38ad0339841248f509f133ae413d8f88ace30a04b38567d9d0a092c71956798702584a704c2811c1159c6124968aa4cb3dac1248e809f5b3eb413d8ee49d1749947bb82491d15499612b824b1c713a267449264accf2cbc589833716e1597670684011c2d491e2ea85d319b13a2692396669c6b38d41258e88abd70e1caf5560f84923a72af5c1472bd60ab23cfc0550f3d381e703824b1c2d57ae0679126abab42f48f34f4d8b36483a126c24d1e9a09541238e369e9b3d3472f53078b2616642cf9040a5f316f412051fd8b7a0a541204f4d849638aa67ac5af1567092c97247a384a21e8a4fecf5104fa3cf24e4c65b0d09270e0088cf48d2b392c1258e268a53196434244898a1e052e0fc91fc828f052c3ac875f0ece1d948cf969701ea14a496087590ea2051c39f94590911051e07680f50a524b04058814b0eb21d7c3b38765233e0e04317862d015e02a404d851f08aa1cf42d3814729f61a5499e9671137a27f4b4389c9138a270c48549fd85de2ad4b078589139227144e1c9fd29a6270a458ce5d04923d3234ac7670eca1d7c269848b219e044c0cb41478c620f1cb199503003600640cb814689174be4269414b81ea14a4b4980af015202c407687590ea21d7c34a814b0bde16cc2f586910ae615d439f83811161052e559869501ea14a405480b1258203b41c382ad2d2e052c17e8489860259da0a5c3810eb21d443af873f0a3e11542d3848b02964c1c99e81752ce259f424453078ebe0bbc99e96712c1e1222245c7670ebe134c8678143032e009c012848b1dd52ace34a8529015e02a405880f501da1d643a8875f07020e1c156863b052a2acc2f785eb0d2215cc2ba873f1163147cad786f71162580c85e806891631d9c3b288b1229d2ace1c08529015202c496080f501da2acc17e83010d225a02559c63b0ece1d643b287510e7e147c22a85a729f6052ca8188b18956597234ac63d2d2114a6458838b2cda57d4294868d8d2a1a32294c8b10eb21d7c3b38765233e14a4318862d22c218bc07a80ed2baa598c5599306abab22c415487590ebe1d9c3b2919f054e18bcaea838b2bee090404d83810ea21cfc27f93132bd514a6aea88b1054e0aa43ac875f0ece1d948cf80f501da4e8429493a32cda57d427f851b25861cf4b3c84cb2cc659c4177901d2a1959e61c087590ebe1d9c3b2919f013657ac31795f704824c4aaf5cb45164a29f4b3c8b1a8d1b1a348f055d5916218c43ac875f0ece1d948cf838b2bee540c8eed2c329f522c63a8875f1162477434895af86aa1bf25b5ce7b04923d925b4cb6b0982130c5b451ddad220a541c592c30bde18f4afb950329f6308e9898b3a916322c41c382ad0c6e18ec31e91611845456eb4a96a2984703d407687590ea22acc8ee816f23965a040a1869107161cfc29795af06052ace3b3876528b257ac1aa815909a607c4aea81ad0a5d22c607a80ed0ea218741c593830aba4b0c25d84ff0a365a74b4882a30c6e18f414a914d2cda57d41c0873d1162477426684d12ce217bcb5091e70282308c559915b049b5a9412c824d1ed15a967fe82511e952ace6398c0d156630fc2e89646ad430bbcb50569584a65a52b51cf4b0492396a458cb371686185c45856a1ac1e169c775569f9ffa3d2c1288e5a9847308c621562b966e2d145748b2516722c6c5848b3f0ef2) (ReplayFast.packedGroup 6 0x1d3c03d91730eaa14fc0a18fbea59b18549664fbfabde12d425b805d29c63e4e08b961510893c5e7c98fbf05be3c5a84fc5970b22166c84f4cb7996e2d542e78b52aac7420482f84451db1236620c88d8aa1f185c30c8cdaa9c703bc0f8517381e6543c293820521d61d543a8918127425e3429f94e307b2558c2189173085e032c0f88577055a05048e382a0aac746049d080d108f249f415082aca9e315dc2b785e6a9c74e84a8785272642081487587512d6a11dc8af85ef27a64c846358c9f194e1304aeb4f95842a5b72752cea51f2a09ec7634db7860e2bc2130c261050236da9e3c5af0bb5492e3759252a40705041d28769226a0cac1a3837329e1409631595d291771a44ad74807957e32a42888ca28ff7150c2a2978e8e5716e42f5467ba76e37a2321c049259d14a621f92030a5112162ce93c70a510d7e081830b8cb21212176c451009202da090c33305721c243b6867b2496233c3958121102609f41af41218cf61c243b682b90666492c467872b0e5a13fc35388bf0da616342e387fb05da558c25d803b023a4094b5e88bb05ae0c1436088010616545412585af026e073c09c88070c3a190c090979329c60d6410581728243144426181212cae176abc9cb6f165e1e4432956bd86660ae4b5e524b8ffa203c925533b8a2207e499d463b874e18ec3b4579186020bf40b9525983f24962bc7c5b707e95e3628e950e831f064c0c7573f80825cfabc5c1432f1308040b8578784020702bc2c5a50d2d15661078558aedb5db423c578388ae52b422e57818b6e4feabbfc5a507b55df62d08696831f063c01455af8f0256babb5c4292ed55dee3189608aef317b43295777896612c40f3875f08f15dd6105855eaee71e148fd5771871614babb7c47308ea1d7cbb6c1e709715dae28f8456aed31c5427e52b1832a4ac2bb3c3e108b51c6638c871d0b115d9631890d6aec7034423c5761870e0aaa35ac5b50d6a1622bafc4a309c6547c2bf848caebb0a34ab8478b8f16155abadc78527055d663c2855690eb107443a9746aeaf18c4baac7890ca55d4e0469112aea30124abf574f8f1e194aba6c4712b5150c612a9430ae9706640915749811a02e2ba3c5390a6e1452ba2c5390a76196423f574385d659faba0c05b1a555cfe0468028ae7b0224880573b803246f2b9cc5390a761964b9c88ac8a2b1c9c28a5739a43e11fab9bc087011a435a20ec53d0a7217dc20e54018a7a14eca005735808a01f2b99c25529155cc690f972f8a7214ec081848090eb211c43a572d821e00a2b95c78f0aad5ca63c79196ae4f00cca14d42907a50b0e32f82c2ae4b1b3c20885e0ae47139c249848f0d6a4cf2b90c07923695c7e2fb8420a8570144a15571d899e5baaa0bd613282e435ab8dc51b27115c66344868f29d15c5e1d286b30ed10f6604b83d8ae1b019cb86571584161562b89c5e50bc61622b88c78f0c6215740ec8478ae1f004c01080b8a14f429c1224f9385d60b8477e4f8d9f1a3e4c2048e40ae1b170c1fc534d86da4d329d2c5770ade17b2996d2e9059d4b560be92d5265a4e92b85cc87178619ec642570993ee27d433d8974ae0f19b43348768ae0b1ad43b4866d09715c0e17590f6ae0332a45e7867b194d23266358c9d07ce327a331c5b90485198633186610ed10ebe0fd877911920ebab7fc1f5013e0682963c71706ed49fe0fa92c6a45707ec93f4da5819248aa6d1cda51b4607c2b7ec6af0d5a1622b7dc6230c91497e0fd925ea727050410586b323de0d3c0b9947f27255be61aa85eeadef0d3c89a525fa4be039ab7ac2bb06195b5615880db0c7a5b5486f56f38ef64dfab78c7810e7d1b463ba937f1106221446088ab0da25bbe3a4864aaddb070404d822eadd71ac425b56e98c4a031491256e78092484ab5fd6bf16755b961fa96332dc716fc3b456e1aa32179aaedd5db16c95b7e8d481c0adb7130445456d78f1613442ad56c3825e04ac1d391f303e2061c94c55f18b9e2c0a4e5d6c30a4e081429f89cb2dae033caf880f92d9e1d442ac816302ae07049ae8187030a5b6cb6ec21305415b5e29393892dad5b6e82a82770ade0f8422f56d98026006c03e56d7a60a0ad2b6ad05505414b6696c832aada315b43fa406180c20fda4e5c527260a272c10682aca16707ec85949cba60a0aba4cec95b133a48e44e548a98c461dd42e7864b115222bc43096d0ada705040b74f199e323ca2b68c85109414a260fd928901c15b3e1e483c508ad5b362bc85e6ac0f15f4b0356cb8d4a1304aa556c9a51203a2b63c62325455b1603e805700ba11e2b61d3050162149c9c482b4acbf085c09e81412cbd5b0602e807cad7f2d942e78b62ad7b07140e187fea04b208440e8801101e409418656bb8eb25ae63a68652acd71dd4b3552e18ef207fc90a84c325c14bae2f285e322c51fbe97392eb10a21fba144c28924b9047e08f8de8ad6f082c26896b58f1643aa951c77d25460eb2094c59f02064f52091c129000a048ab59d58105695a2e2db85eaa8af1deca2b4f199e22100478c55e58ba6191aa90c02f2a4137562ce8dd4a88b00bca22429b8bfe0a6a631c77718c5317e3ba8c5eaa4700cca9145cb8062172aaccc6b72bc9148e38a8522ab1b1af4acc55718b8655c23ddc1030f754bce1d392f2982f5a2c60b958d1895305e19a8341182d))) (q (ReplayFast.packedGroup 6 0xade76191d48447572415b85850ae60f141e382d70442086411182df05c2156c791918f0e7a3c4c7858f1b0d321bb47998401264e40da791d2811f6a058479a455b85be088c11095c92502156c0b08bfd878a0f241e58fdf20063fc45fe90068ab70f241e58f231e5e3cc426b855a97fb10ec5fe9480ab932504ae482471ec957264a095c9003a15ec12182b70ae647bc2f655978b3e565a9e4d3c92b2d606e3598324b0271eb44b153e3806a4f8ac07d80f2de53b0ec098ec31ff1604e1e283c72bad3b0e9408015003a3b0c03e57c1820643da243c53b0a72121a942c1a303ea4a12bb4c07d2501156e1e483cb13da605c99c980909ea27dc0ea874d0ab66042aabc2a723e13b0e1e383cb2502055425981610b0a009c2b9857b0bd617b4a9483550dda0d3c168897513d23b0c4ee4fb59f6a0b848065379a30214c29a8c34f05a14cce3b89378a5030f141e39639137d3dbe1248f6ea31f009c00a97c094231cf434f4a058b2e555a4f2c2e1234d278e88b83d493bf1d5c3a686fc902316c440849a987520ad24d3c51f302d26161e383c92c7d25fe1e483cb2ed125ce0fe93510a9d25be29396ce91b7050c46d4923878a0f24afa915e914f0f1c1e498048f5b1eb415189b09147146cc0b47ad88f626c450888fd0f5a228c1528913114e25cc4bf896f115e25fc4b986230046160400a94e7124626124b7c0c709fe221c428918f250225ec293851d302625ba453c219002a008c2c088a712470e0c295827701723e9a453c8a711fa254427f895724c22532453c023002a149c05c94e313a1228e152838709fe0e1423d890f12462474311876f29ce229c4518379303224224d0c3851361247e18c8242920f241c1c4891e920f16140138389120e56cc8f747ad93622844c0d87ac92ef0f1c1e585370a7614f44f089df099a347a46dc3c70796133425947ad854a23f404f81f509fe11ec1e483cb11b6278c06380e50f5a1f04b7f924f02fe269c9588a0491b723f404f81f509fe11ec4bb88db134227944d480c702fa48824d0c09f03ea1dbc30a92a1266626824bbc93d2666255a46dc3cb07924ac447e8379013e07d410c898512ee1dbc30a88dab037606c4d8560f84ae583ac0dc199004600542c0837d04ee5e72a71c3c929c5606630a872eb00f1744a2b4a1193626064c034a0db03628343bd8a10b0371dd43bb8a0ab0330e144a0821912e9418621e9060b00f008c00a80b5300d24564838d1d1229605e1e483cb1a7560563119242b02710644bb5333818e188c9995811922614444f8580f910a1ec498056d780460f1400a83c9016a1162b35c51d301157be261966aa8a7082cb6b44cb8d62132caf752ad8ba2514a23dc63d08f5213e1f392ad097a213a23dc3c70792036c23d580da68e27eac05c6eb262160260c59338b00f0f141e48459078a0f2422189d0b00b18c423950dd81b64372294c59b0a51600e4c88d1d13d16006a349147022a43babffc6b3064a47e4aff57fda586500c0e057fb869e4c62bfcc20126b9578610095e0afef2cec5b084c316c94f2e0a184cf27955fd6008800f035e065a277c76909de5e8abf9c6930dfd5fc62618be4aacf559c1b79198afdf4fec266855eafdb56c453e57eb8b7e1af49fd57e984523d3abf3c34b23bd49660be850f014a4962bf2d10103815f8e58d8121168d5f862669180a3d307e428291e89083130c2ea8840afbf14042878acaa43714440fc921aafbb025421b57db8b7e1ac49fd57d98a1a2d9aa81c6312a055f5e10796b4abbf589caef4f039e6a0b8478155a38636568abeac7810e01507e2b7941eafa7046487d57d1887a3fbabe7c2e5296d5f363c0869eaf97199424957c98ebe1d4438057c78d121a3c2c45099a132425ab2bc78d2cad5f1610096c302e55f0e1d380d3012a07c2be0c1bd02695efe2df86b107f945ce8b98edca40b481434257bd8d6212d2bddc0392f7316442d7927aaf6f288419b8a1ea96f167ca5b56438c62590a6b7cd6f07b95ed60689764a68f050c35884cf0969492606384bd24924d1cb7957b383f214142a757b18b725eaabd7c6170a1e48cabd6c52b08c1572612a907e974b0ce45d252dda5ba56aa89fc1fd2b9111de31e80db1f2a0e9c2a2847726b2019c93e84cd219e050c8758095227e1d3c9c7811709695eae0a09582a337466c09155c38d7a570a9bbc2092da54d0e15c934326ee4cdabd4c60109d210d2bd3c5e52df95e9604b860504e95e8eb8384928bcf15e42b885e6af430d6c1c9579f89c6124ab7bc6b32ded5b260fd809f2d914e4e9c982c723dd236e28588da87e718c41f98478af3b02d47d3541784e20354a0b579b8ade15fc34f579981f6124a119c7f30cb6040444687970466436a6d8c03d1b614bb62a192ecae5b4ba416a53df8cb2040c9ef559f852609029c1c36705a9071e107808d08ee1d443b386392b3e4e0a074c0432e59038e07181c701d15bbe3ba88211046230445596ef0dad4c263b9817f0a163642270c54f26121382bcbc4ff27115e56207942caf2715b42bc869eaf1b08fc11e85772a5d5b7604d92fcac3309c40479618ad7b0d0490a5657869a1acc38052318ef648c4b7944e589ca1232ae8d5d116095856b268d1cab5f174412d54e3878a457a161c107058545ce816844b21153efe3af887706510816bc6820521d6) (q (ReplayFast.packedGroup 6 0x67c07e41cf818e4b2a0cfc913037e538a07ec5850ae61c9434b83cb079200d44d192b113da141c48981cf06fe5c2201ac19f01fa186407e819f006a08cc43889f50eda244cb3589ed0a0e1c24133929b10de233c9a54267922659ac4f685390e120e6c20c89dd08f6229c4b189f30c4a17c2119c035122603f44fa819f0eda16142b982790d2e3ad44f8850d04665c2430c89a10e5e48648f6423393e20f141198619208908ce3848eb5046618641e490708467143421e87292bb9073e1e283c920da40fc21e909c81fb274407e896f039d03f607e81cf806a244a07ec9f101fa60240cf89f51d6a27b428182671322048480689a112e903f64e884ff13ea067c3b6870907363ad4290826710e227c44c88537039e27741198825112a18ac07e896284cf27d40cf876d0e120e6c75a83c7079634744fc887113e2073c4ee8233112a18ac4b191d10f5908ce4438548839f3ad423d8985114e258c47e89f32de618948e9419f84f227da07ec7ad066e485201ac279006a27da040c51909e900d60cc83c9079600d427f98110a1627b499c84f503aa1d342ae403593ea1db4384827906b63ad42c2802710e200d4b8482d312ea1cb409088d51322230436a833d17fa26c201ac9f51d6a0b5c01a89dd010207e40fb81f513e226c447e88db055227a44df88a913e5020601a897713ba21c44fa876d110202044b187ad01fa188c4f987ad13ea1db40be82a7056e23f207ec76d0e1205f41cd874b117a1f1c41388190cf206840cf905727c64e2a040c70902fa0e6c1e283c90c561d2c3e38fdf034100d643889f50eda1c24440817d07360eec23d8985114e258c47e89f303ea031431288a3039e1d2c45e87c70fe2206433c81a1033e4654145938b010200d407e826704661eda451ceb5078e0f241e590f913e24cbcbb7847313f218748dd488193a21f060cc8ec284f323e44fa82791146269c4bf817b302e13fc3e088811202261450683cb217657d41e283c912160a8c8af89d7139e25744ed862b300d242e75a89b10682364405289ac92033ad415489b10ef2240247cc88104f2269c45188f913e924066c891d1014a275a47cceb5127225343bb925891031f0413c981709fe0f2c85d88a313ea24644808777122a3ad42a48883110a23044558881123a242c2ea8f310dad220648a8eb50ba21b5c8a883411eb11f0613c83cb21761f04489484392b225a411489288f8309e44bf817b134e228c4fa89f113a223f43bb8ebc84f309e43c2927304f211643e081830e1e27d427f88431102276c45389cf11f2257412f881506c523e69208459121a1eb41538779056e23e2440c27908b24904491484389fe09e422c92410f8227d41e383c90eea21c4421861d0c4611cc4ee487193ea0f1c1e590069087274438785390736008c1e28015078e0f2444a889110e2210c45289dd253611ecb1f8963016e454c9d747c184f2008c1e280150792490422c89d3017a457a22cc3c5079214947da845884f327b44f889f51e161f043bb88811e261eb44d8802306b6160413c801513a2258c12f82a911fa02e44a091f1218a028c1248e929e27220475a91ed10fe21bc4e892b7114e2772440c50113a11f0678589f50f8210e40c183c50792115c22d84ff1e26026c8d183c9078a115c295845b004600544d882a901691f064fa8eb5078a0f247f889131ee6141444087c108b6026cad64f0b93e627b44f88a0d1e1623f44c290030c462772806c3372921400e50689f5078e0f2c80190078d4a1a9cc0150038e1e14e41cd8eb51122550443f89132c9e0e244d84f0b8e1e14e41cd89f51d6a5bcc43f90030d4a3c2a801ceb52de621fc29c89f5078e0f2c4f48d1d13221a9c785c8910c46189478589dc9fe314acb674fdf8136116a7dac023002a490496080b49f23175419c964488d321fc425888310c25b2c1f381cd08d13dce3bb94ea9eb31eb44814f2f87920f2c44893ad0e0e3cba798c341055226c24fcc53b0a7227e2761c439124524561e383cb0d4a1a9c48a42239d6a4a0401182228e531ca44404eb59d6a27a47988ec29e6b0f141e380f329f53b0e76189f09e67077c0b94f31897a26fa797ca0125622692791c77d0c953c6e311862513c211ec4b24ec39e3626fc2608ec29e3712ec2ad89e89e27246429589d69e1711ec4b14ec3ad6e27d275ac4bb0ab52ff61a583a90f5a47c48ef45fb8ee60eb22adc3c70796347a162c45b0a650ade04f8d90844754ac590408583ca1da2005c3c52b92088c0058085056e3f7c2cf803f17f90ade17e8974810b088c2ad89f506aa25d2005c3cb056e3ad41119281004616041dd83c50af60f1c1e4800b20324084819903b020e167434188b30fe60b0c162830506b6471c13b8f591f2216c42fd400b8b3e00fc1e58eb504464a04011858107760f142bd83c70792021480c9021206640ec0838683116622e43f982c3058a0c141ad91c704ee3d640058f90810b0f2c75a95c91d860f5441588350fe6021275ac65f0cb64242042c2232502008c2c083bb0af60f1c1e483cb234e41a48489059020e0b0c162830506b6471c13b8f731f5e002e02a80850015156e11195c9078a0f2c7ef9003201a00fc32f8ec3234d0ade15b8301231d0adeae483cb0ab6400c08382231e160f147ef859f056d28461408eb48ab716142b982fd1421) (ReplayFast.packedGroup 6 0x2c44588270446499c4d895b323de0df4441880107964d1c22c89e9134658744c8400b806a5adc00589f1002a3ad40fc95aa8017005401a8eb5079e1dbc30a841b0016134448c98110a91002e16b8459006a1b0475a8585004e002c80593511fa5106e20d84650432253220dc015079e1dbc75a854909fe140cc04821912910f3e1118573002a190422c80351d6a15ec2328a0f236e1eb44d883570bd647c4b5889568447005422c80351d6a088c1e7890308f61eb448791b70c46246495184d10f16149430b890c879f088c01a84591d6a0f24291841b071226c48db8383006a161416b802705a647bc1e5934713f2005478d896513f628044d289970f5a1aa49ba4223802a116401a8eb5004616041e4828504ea0f3c4d8877d236e0eb440e880f0446148c1c1841b14024d5c4d2441b89a24e12111c0351232134411143cf80461604142827508b200d43608585004e0d5c483838906fa56cc484825f05723df21a9c4091fb100764298494802b0f3c1a9841b087e0074250801509be132c32283c72a520a9c314867908d2265a33cc6d5045219e236ac46912c919e6234896508b200d41e589e11b4a1fac400937d301918a6b0580348997116401a83c7131a23dca9482a71376256c064862b04520a2c3f5916f100220749be887d1382132c4e244df9362137c15488f689bf26c43d6801d0af6090c01a8eb5078a00541e382a911e601f447692810c5208a437b8e2f1c6e100471643cf8af6116401a8573078a0f1c4e385eb079e26c41ab95ce879f00d423496b714150d4e06f843f003a128400a807d06a6137c4c64353802a007406f807d083610fc250857b0486116433c83531c5608a44ad83cf0f590d4e75a8015003a037c03e92810af6090c01a8585004e1bbc1e787ad1362256c1a9822905a225b471d82e11c510f3e75a8015003a037c03e9281006a0f3c26889c48cf310fc00a801d01be191603e84df9d6a4a0422c8035078a0f1ca7d86f71cb5106e21f801d094200544a8892d09be01f401a841b129a11a44d883570c51137e1538925126a0f1ca94893d0c5600d475a83cb268e574c4a2443f894200d475a83c7079601ac940934709a2137c4a88935125a25144a6843f2a520a9c49e9025124910fe49a843f11d5137e26f89bf00da23f226fc645006a0aa44d88eb500d64a0426884de8c8b0074250857b048615cc1e283c7138e17ac1248f5b1ebe10247aa462988b2396a2adce590802397a2a6c403081e3faa293cc971cc1128601a8eb5003a0054b7b89f309424a04aab807c894300d4b7b84d10942137e22c8eb5236e27c2250c7ad23e11276268939288b3128422c89f1083700d475a801d002a582c20d445988ca127422c84a1141d116623285730af617ac2508459065a00d44a6833b066a25ec4cb86b308311276250846508b21dcc2b9857b137e17ac1cc8035078e0f2c4a68a0b268e174c78d861513f6424c3228e0120b6229424e8f2e89431164234ceb522851196b5b803488b315cc22c857b137e17ac3d6801d0046160400a846500fa3cd4233c2751f4d11962b984590af626fc2f583c5078e53ea22cc9b10f5a007400a82a900fa47c422c969511d5116675a8015006a26c4154801d137e01f494087ad23e20f2c9a384d12dee5a544a2894d125a10fe42788a712790f3e47b81fb1d6a1dfc2a883cf110a26ec3d8847b1052256a20dc07d09a24a0220cc7812cc10f3e06392ba8777382470e439f90161f4213cc40f1f31099e3c68789056108ce8618828820b1acc19440fd8ee2153201ac233137e03f401a81052a160f141e48f3508b5041613c80230b020f1c1e581050ebe18cc2458275044504160828783073d03f61338035820a03f401a83bb0706267a1ddcff10209099e07e89d104f23ad400e801504ce134cbb442678ab65b5c27f83bb2a1609e44fa801d078a00541e3807d29f6099c4e288f7138e4ab449a43bb878e0f2c0a184b90ebe1d3c1cfc5730af65de213cc10508b208ce07e89d0833f093c7b64105806a27d41e483cb10e2268c4fb92b10eda27b429c870704f204144ee847b114e258c4f9862521aa173c4df4105937e0f3c1e485730af60f1c0829047080217b48314105879e27d44fb876d07960f2401a89a3256227b4383810504f214e443880fd13a216142b9869707760f1c20d84190cf219dc119904909ae41342938913033e188c314862b08ce27cc446839f12c60a9c41588fd07ae10fc0199284833f09e41e583c9006a268c95889ed0e0e14e44fa876d10e23ad444a886510a212840cf44199d6a0f1c8298465080251f21e7c105078a0f1c80b89bf04670f9c0cfc8db13d104161e483c50832407c20c8eb513ea27dc1e583c9006a268c95889ed13e2140c119887f10de49e438384df020a14e43b6887104f22244314862701fa0eec0cf86790cee22343e5882b10b60f3c2348482833f16142b98697033d10664f88eb513ea27dc1e583c9006a268c95889ed0a0608cc29c876d10fe1c1c4388279112218ac4b186290c4e16142b98697078e119420c90530f5a07fc4fa876d01fa0eec33c8677111a20ac1e783d7006621044a04419878a0f1c80b439f8cf219dc8ed427987320e7cc094267878e0f241e584d32ede26ea119c7770a91067e1e4906681fb03f44fb803513460e0c76140fd8f82))))) (q (q (q (ReplayFast.packedGroup 6 0x85410b92c70f0615f48cb865320de1d7c0b69553164212544de49258a0a4c0a491c9870702266a490c989120a4c244c9491d8872008c10b8213042a09f47138e3d1c36393c11481010cb6436c3fc87f3106622cc87f88e31c821154724491b8426085471c827d1232092412989fc9233084c10a8e3f048e389a3e0c2150f82245e10982151e8609ec74f469584260854b478694922b020c2c149138046084c10a8229066a27f2488c5d52a99216e42d845a921f27bc8e889ae921b084c10a890d04aa091c74e827b1e8124361098215121609ec79e824b1f0d242e74a824b1d6d02160f18084921315d42be85ec920f084c10a9670920707e499945c586821712480c6a71f2123f601d974291f7164ca1848f982725bd247bc0c7245523ce25e902489cb19b427243f381b20fca477c115270523b61a5937691d7164cb9948e5827e5c82176c08d05d9236e045934c91ab002c142802323e5233e12b9690917b1de4af448a984fa391a42dc4610a4210da3a5c74b0162008410982152226216c453c27d114b3cfc1248e449147165c30d47e983061fa2068c0d121ad2246051861723650a2e92e9171051522060118285055521f600d857d07f521c60a0832a90a31fc421947b7842e084cbf347ad868e085c10991de8ee7050cb8e41f78ef6188c9119300804707dc011895f042a1dcc3db88e9054e033c7ca8931129e18743ac81ff0f5a3a2430b929f0c2a24dc07980b112aa57ac1c647ad87921eb44a388ff0a0a495a3dbc2a311d11dce3db81f70046257c3b9893b1262031c152894f0ef6188c428838901be008410a8013016a23fc94f927e90a3253c49d89550e961854b6e47b792be008c0fb87b7018e21c23dbc773127507de01181f71295008e0fb895f042e084c10a80230c660a8415280c103ce1edc42889b303f621f43d8882307560cb419a8323132921f610a80e501363e9a428c7b712be008c4288213042a18cc15080c110e31dfc10a8fa701364eaa428c95f10a2008a42fd08704fa3e8a428c2a5135d210eb158e988f6f257c01182a711f517a6963838c8b071e0c329402392be17a401182130afa160c0678f9510a21d2c079966d2626216c0df915726621eda2c1c5830ee6008421982132e1e0ad48af83b322b6545c421479f8882113476840238bd207dc4af89d50f3e27643b989cd0c46084c15189ab10a21d2c0ff832d01e6008c2e3931290b7084c93248518426456c079874a9087210c10996b104265a9a421c2130b8e0954b5847cb818e497a2f4c5e910861f2c0108215002621441c4979c90a307dc4af8773004208540098fa7013602d41c2821911de25e44c089710c2a4bf2421c7cb0bd2008410a80131f4e02d41c2821912f91f2e15a85e992be0e9c15180cf1f2a1d942f483c910860e4c05882030a421f2a421c5e90a3e257c0678f9501060f243b282a3074e0e3405882030f97062cbf280f88f5b085c10a95248bd3257c15181f70bd2026c05887c70f5a26ba3e3c9ef122214144f547ad83ee1eb4504891b140605fc98147ad83ee1df492b89ff10a2245a2f4c0210b06257c3b9843708b615d400987f483ef257c3b985750042160c3d687c70f960a8c960820f019e3e543a8924524d643ac27f8519086e07dc42180f90bd2026c42d89b70c2a26e242dc85b1236284c9848a0290b71df430a8921140e21460bf8d90908703ccbb341f791fe253c4988955128e07dc966401583f61df400a481983f659a23e5c95f0f961eb2405d18105691f2e3e385750afa17ac3e547f18a3210da3e5c7732c0e15d410980130fea5b64a7d931312651f1e3b985750042160c109821500260a9c319878f260a0a8405a81d90aba146421b87f508b51f061238f888f6f185c30c8a128bd315d4109857d1d1638e437b85e88f5b257c3cf80cf1f2a1d443a5923d2cd91e7eb87874a8ee7036c31e8f948e9708547d3472f9f0e09f48084707899e1c1a396c76f30310f260ca83c88c6f18dc15047298ef2497a383c6b1267a050c10482a906ae45a40b980432d8117162e885c488db002c975919e87cf0f9c425885f08da1d24aa5423384664e0236ac40300660c1c40894270fbd19e6251927c8c8b00f42cd93e08c53180ca5a45c583fe188c0114585851a0ab22c0c6db0dce1da22b2c565297d15ee64a8ab90a16322a2b9d7eb226915263198fbe8a4716bc2c9824b0bb9128601e84a089bf1abc2e244cb807a040c250d40707a912564f784bd13cd10feb1c841b887e106c1ff8e6e88f71dfc92f44698a222382232c00b0e361c7cb8944598b621e7a21fce670837101c2069016879f07e40fb81f514a50f2610b82150e420dda1e3c0db06ae034415543c589fa13dc38a8534806b2d845418b2b2b622d9a011c77d28a9005695396688017002c011803509a227c2005c00b002a190422c80350ae615ec2f584690f5a26c48f883572dee0f14494884312da174c7a743c5802a190401a83570ae615ec2f58459078a0f1c1c383792b9e2672111c59b07a9008e01a8eb52502005432083c50792008c3d683a9056a03dc07996b52ac6116c23489d68047008c2c0827504460054320803507970d5c15642239d6a1164013d00b04fa3e12005c2230f5a002c44288ab002a009c4fb88e512c5088e005888b104e005422c9450804f00d42c28027002a) (ReplayFast.packedGroup 6 0x4ca41d5428b8eca14fc4e3828b17c9271e3b285410a06271a4e6c0c70c4618548d949c797c608645af49c58a82151465d8a6319a2031c1c48c550efe4eaa3b2c76503d60774bc889ad0eca0bdc16b8199135e37a46aa811f138a164c12590f6936700ec55949af8dd647923b2c9ad0eca355245bc59b241256923b2c8b70eca0b5c0ee89ad0332113421c81eb0ea614fc2a187610a82134c3608355024605bc37d87b9276e20c418189c721fe45f432c8db2916f1d944d6844d087207ac3a9853f0a8607743b088b70f7220c401d84d306aa05bc37d93b713a122de16b974a8ecb113427f81e503ba26b40e080b1002602cc05582d713660bbc4e68987070a0e2c0cc853f0a82273c09187b9106222dc6ff89af0a8614fc21c87650ea6535410e95a5056a36f49db8652916f066416b8123234222dc4e089c711c637f429f85432d26130c4e9c4c1198d273e4d68d54939b26b46aa86c10332113421c89c5139a00ec09387b91062273c4e8cdbd0b3e0f5a4e7c7530ec21be422684ff03ca07744d681c10166484a4e6c9c5033227044e3803b024d271e8d088b70b3a1a0a4e2c5430a8203ec24794de9383195432c865b238a36324d9c1dd135a07ac0b949af99aa333c2818cdc935b06e4699428b84322d82064c0c90c560a2a4cacd8d0932360a226c9af0a7e11344d68bd313660e2c4ca49ad8a7e11344d789ac937f36140dc82df1a9d26f66e884d71bed26be2268541132a269c1c5844d135e2f3a4ddc0f3137301046a4807c936f2d5c2818b4e9367113429f85411363269c65149af84322d2a4d6c21916a126ae4d28ac50a062b024d3cca90a0632824d2c5050a2232c24d1c2eb1bf526864cf8d5d05c235124cfc2eb05be36524cac44d0a8226544ced67b157d266e0288053298926660068d48932f196432d8db328be3602226c44d1bde11046e7444d8a8215148ba9463132e36e42268d28932f111c2248d3c932b14fc566853f0a824484651499387ba0f6c006856d07f1255628d9244928f1a2c37e49318d5256fa497c6910f024462349c09302ce5162345c6930d161622474c1b521d9120e08184829103167c01f92048f3b166c22387270f3a22b23d6c4532a8d004e09280128793027c9a940139102249c01182851262220449387ad1256251c4aa88e90046085c0108213042a004c0cc809f016a0f241bc8351125e097c7508e93060e3a8a4a3c881124e008c1429760926323fc1c282aa87930664392893107264c241e489469323143492b498f85d63bea4c6c7152ae925f635886fc9103008c10b82151102049447480c512fa097c49783c906fa0dec4a3895511fe05fc28581f5013e48824c5c77b0c9524fe092893e902b097c40a937a9313078c0ed96ec930f1d2c0b849758a42062c4ba49858b421a7a4c0c06529fd25fe04f93aa92fb3dfc16c83b31f0525ee42281c092f31d343ac84650ca525de072874325de1eaa4bac20323d525c606c802892df0d1c98c496d814e02b43a5496baae2437cb86496982fe07e427049678b46428a4b2c1251261258e2f284650e32065a4afc0892c2d25760fc97ae8bc31d7c3a886fa8bbf17842b085de92b700bc03a49598b765b8a005c00b2f89255e00597c692a3002cbd3494d80163e4a074c00b01d111de00584769293002cb9f471980161c6235ac00b0d69063e005818e908b002c422494580164baa4a0c00b2df924f600596c29273002c95a493780165c6249ac00b2e2524b600596869253002caea468d80161a32491c00b2cb524860059602923b002ca7448dd8016237248dc00b2a192466005938e830b002c0c2491780164e42489c00b2531243e005913c921b002c775490580164c8a478c00b1da9207e00591e08fcb002c8c347c18016458a3dbc00b217d1d2e00590bc8d2b002c8604029801600a22c4c00b0b11125635893cb099e0c0437e420d8a320832141c24b2115049601180210026125416b87b70f820cb41aa83b305f60bf41a3874b120a026c07980bd024a08a4478899913121de41d6881f0fca0a0c124891c824b008c2ba857d024a097c2f68694824b085c10982150436243413e8f3b1de204947a2490d842e084c77a8f49024a3dea482c023050a1f041d982ad0f6e12544828229042608544868916920b0d1c1aa832d040e008c2be821511e226644c48779075a20748b792e7131e45fca94816d2fde262c59084c313291f0601187c10452243c10987b701e6456a478c8f100451f0610b821323be125401187c111e3097c13d898712460dfc1e4837912411f063db8213042a1f0479e8253123203cc48747c18f6e085412482471c7e03cc3e082811d451ede24a8023050a008410a801305560de41d983850f6e02d4489822911e2261c482825f013e091c75149138042004c24a8023050a0aac1c280b50766243e10982150f82243613e82811d25125624a890d0036004c03e891a921b086410b8213092a477c4b3891312d60aa4483824d01e62432483c5750afa17aa24ac215042e0ecc011828505560ab43a5838d072e4b1c0f28717074615d42be84950c9e1bcc2f64495842a085c1d98023050a0aac3a5838d072e4b1c0f281e103be0f241d182070042004c24a80f3017a4e3448384bb0f8e243a483d51d02e112561d98023050a0aac156874b072e0e34483816d2742)) (q (ReplayFast.packedGroup 6 0x27ac4d181271bca07ac0ee8171037a04744cf899493471d4c29f85430ec21be4b49499587ca150429f81271bca14c439283d1141e150c6ca89ed1b0226544e0859d2a4633146638ac9106205fc45a91e90eee19f24cfc9eb0a8214fc0938de503d607740b881bd0a5e10e44e382d7021a4f6409a800d1c9a267c1408ced1a36516c694499f9a2a36e4a2d8d6a8c93283c16b81271bca363c4cf8d59021a4f646fe82811a7101d6018807526e10bfe4e381611aaa26841e885451346267c17f953b0c9212644d6c2eb1b9519262a18c7d0a8614fc66389c71402049c26188e119920d5c62942ff933e0f443a987610df2192417f499f87a20bac6ff46498ea60f443b086f9133e271c16b89ad2996359a2eec53f0a865a4a1e8c9c7024e37949f48a0d1bd2177432483d113c2102c2078d0e8c9317740938de50e7a519c4e393e9141e0b5c2d2869f0cce4f146c743d18bba283408f8de9149e284c0938de5138e4fa4507859313b20f446768d392a4201d68bd807487a3092c2c9828113a23454a4c9795099602841e845dd949e19242ee89d99a520a046dc45dd938e049c6f293e9141a37a432489db023e092c2c985a90e7a519ca278a0f05ae46742d294730d821a7c2ee8667112e36346c789e90f3227624edd3c313c119265068de9138e049c6f293e9079a276ca54840b0c91276e52781271bca1cf44e393e9141e0b5c4ed8d8f1a7209ec1d994611af1276e506811f1bd2164c5278a130076049c6f2873d289e0b5c1ea882b105a1e643cd85230d822ae49ed856d230a276c1408d3713b234b255cca4f141e2ace69082811b25293e0938de50a821cf429f81bf0a61284e0938de528ce3552506ca0d138d27ee02d8e4c80eb00c4028824900e9268623e944f289a26824e3ca01138e36a45078d7d05ae049c6f282eb1a8e525c08693d91a49271e5008a0f1afa0b5c0f587610cce271c08f822706520b3c1b28d6d04fa369a4e3c9fb03d607744e34a0f85be355417081271bca519c6fa4a0d85ae282e3768d0b2621281e68b8dbd0806372a501d42b118528065008a03140e043416b82e7024e37949ec8a099c060a046a04a0785b20b9c6ca4a019402047c4d7832d03d607744fd8172940328041728d5494070b941738d5c94030cb43b081eb044e0ca416b89fb05b20b9c6ca934106ca380c13e8d7a93ff010c09a49fb824e519c6f249f987ee340a4fbc2e3240127d618382c293e7150c2a289f18b6e0ff24e7c59f05ca273a4f5c9eb1a1e100c6da49ef87120ad24f6cd1705c233e24f5c40707fe34024f4cd4d05be360a4f3cdaf080634224f0d4a90a8615146da8dab08224f4c68049dda8fe07024edcdf91b92276624c9128934315042a189a122fa268c6ab430bae3e002418549c98b3a0b844e449d78cb61e724e8c5430a82364c8be8df8939f569495e9596937f173c2e98a8a937b36c487f4649a8e6371a093c9bd0c92049c08f89ad849637a2226d5970b3e4af4ad2428b86825092093c1270c921134145830123910a2e2268127051607ac0ee89bf02ed113632485a10dda26b417e869c824f13fc226828b024e118422b808d2a55271e4d78172935b0a2c22684ff13590a2e0f581dd139e0a2c0b88649276e37a408f824b137b049c29f8541138d0bfe29f854316d10a2e4e786490b4a049c22684ff0ea61d842a0854500960a2c9db81610e020c0409a869d003e15fc21b952b08b90a2e02589cf0c921694a27812703d614fc2a181dd0a8215140bb82ff026a007c4e889d70d3a15fc21b89bd05162b3456484bf15a10a2e4e78649289e27442a28541024e012c0f581dd02ee0bfc09a801f0b4a275c34e857f086e26f4145853f0a86141466a821929a9275e32481270a7e1bb46f4811f13aa2a0c2828b6093a3049c32489cf03d607740bb832d0a7e15046658acb03f227443768de92906047a4eac22719e527462a08543198a14fc66586751be2333a4e7c9c50c91271e5418b610a0a2d7a4e2d3c328ed26fe324844d09fe1684375869d135b15fc23094af08ad1d966f4811f0eb750aca4e46498c9213fc3ad87530e7d1926093946f024e14fc2a0864926ce2b32324c53f0a82529226ec6230ef649548b286488517049c29f854117ca2f8c2828a9a824f0a2c6e784dd0516273c22684ff03ca07744d681c1033210e4a3694af295615fc8e28765024e040c6bb827d1bf1049e01e859f2b4a20d43de812705d6322413e8e028ecb36f46d98db90e4e375226ec4ff03ca07744d681c10516273c3b2844d016202cc04d854509ba26fc4e289d51bde026c4e2854504fa271cbcd8c5d295e55ec6b849c787060e246128a51189a1c3c0c189d906c526fe4e78765089a13fc0f281dd135a0704058853f0a82332c66b8383186e1c3c0c189d089bb13fc0f281dd135a070414587650a7e1c94bcd94af1ba6271c13e8be51ae2557c4df428b889a13fc0f281dd135a0704058809b0a7e150414584dd138a332a26ec28b139e1d9422684ff03ca07744d681c10162026c29f854509b613744e889d513ae0dec1c48beb198229ac61e82df06c2276640b87b32601275e5dd8219165527563bf89d517b24a9451d49d585ca0b7c90a8825103a1ecc407913913aa4c045358383149d27566608383186527465328be519ae0b9416f8383071230dc62b836103f6) (q (ReplayFast.packedGroup 6 0x33c0f74c9984b6598c90a4c97aec65b1264ac3472c9132268e7845a98bb0d948a34c558416050cb2a4c538b3e569261ec8d5054130de14697a493eb0b744fa4c3380c6017c0f74c25881e095ca5b44838cb2120a608c0f703dd2ff62cf94dc978b56342484b918b3648425a7c2e32a612bbe4d581a7834e07ba2e6c3a7074a17346b146d38eea0ce42e8933721e21b4a56cc6b1099e1bf2565c09303dd2b1635995bc95831c2499d4ab9818e188c9124ab3aaee31c430c8c989173167416f803b27824f8445c87d92915293eb668696930342c45788be9066e2bca03ac0751301256603a89588d2701d4349446d80ea11b22c0c0750b01284e03a932c941f01d4be14a0d80ea577a504c0752fc913be03a84ee940f01d4bd14a0180ea5fe2005c075001527e603a95a293ef01d4874485d80ea21724f9c0752c3127b603a972c8c7701d431d49eb80ea480a4f4c0752e79279e03a966e93c301d4b8249db80ea53ba4ecc0752dc124f603a893c93ab01d4b1349d180ea5c1a330c0750cc1271e03a96e4938b01d485349c180ea48da4d7c0752e2d26ae03a951c933701d4880499780ea53ca487c07529f9241603a9518917701d48cf470380ea1c0a440c07525d11f9603a935c8ed301d4487411380ea044a3b0c07512091d4e03a92f280b301d402c429f80ea0a7a389c07522191bce03a87128cfb01d48e1467b80ea1bca2eec0750fc9150e03a90f28a8301d489b453f80ea439224cc07521c5042603a810883e301d43b441ef80ea07c20f5c9410df9079686f931e83bb01d44c083f8824f2b644d5411f8b6e4ff203ac075024e22040f2407583ca07bc6aa81dd023e05b44d78df50b3600f46cf807503d61d848f286c127be3774a2f8d8b064e27046ec9229060e359a0f7c1dd02c6047a0eec1ef1bc1049e0f7853f0a86049c2698de0824f07bc08f812702da3782093c1e5079a047c3a9876103ba1bf40b1812708fa19f2093c11f0ec21d4c0ee86fd02c61b042a18541024e123432a8d5503ca01d4b418df4824f079403a81271bca14fc2a08dfb1aae166c577803d0e4a526c8cd41dd83ca047c3a9876103ba37a4380859102c6271a0eec0750dd607745e141ef83de177424c8ddd03de07941ff944f289a517c6fa8d8b133e35520f7c1ef1bd253140f2840b03ca01d412594b68bbb19ec0f283ff0bb919ee0f283ff097601d42a18bc503bb049c6f281eb0a7e07743b0854111760d54298813102e507966d781e51bc219eca678ddc83cb36bc0f2811f0ea614fc2a1876109a64edc0b686fa8cf736bc08f94731b86126433d84bb03ca37d43a985430ec2171c36486f9199126560df952a8ff715e42b885ea8c932f2425f8bc48b9b30441148b908b5312f466443d18b6222320f2cdaf2786047e2e6853f0a86134c36087fb0c92079419691c9289a343408f86eb277a345c680865907a1047e36087fb0c92079419680750ea61d846f486fb023e16a44e292e5007e34023fdc6490a7e150c3fd85cd09a627143758d011103524c6f447fb83ca0cb40f581dd02ee079419687530a7e1d843fd8995299e122c37d93bd23911fee324899b28f21fec4f38d028c9322042e6864903ca094c018832d00ea1d4c29f85430ec2134c36086fb23921feca2693bd140e167411287d5116a1a0c4cb865908063712440c1e5065a049c6f2853f0a82220429781bd239122060f2825300ea10e47558daf0c9226546fa81e504a600c403a859d044a1f5c3d3911d1b851d9632c88808c9319246f0899b0eca27546994765887207944cd9475135e1d946d7499b83ba07ac0f2832d02dd192625d85cd83ca0cb432441e59a6634242e681271bca51ec0f2807513a237a44cd8daf007e103c12b940d0b9527560938de50a7e1504a5e49d1824e3794a3d8daf0ff627442018dc293a3167c0b289c79aaa01d49078ddd289e517c6fa899f1b1517366f085cd1a110f4601f83d0823f37a44ea811e935b00c497245cd8b9a079403a853f0a865a4c1aa8bc2934311549f345cd8822101c6f481ef8ff6370a0f2c1eb03ba079408e816e83cb33f40f781eb0a7e150c0ee81e50b9a368c4d084d2934700c412493989343351ca268da1006201d436089a10dd61fec9de8da91b32365c32c8403234d26860188075024e37946f494970b52095c69292e528f6103c6cb499f8b3627da33ec0751aaa37d46ee8f4d1b5d19260f581dd02ed17360f581dd097605da2a2c5790d390f4603a8d01234e345a17fc2d7245901d64e382ff02ca01d41758d5480eb01d41f282ff13420f444e3853f0ec2357401d85451bd2164c24586c102da192412b912e8a8b14fc2a186f709a501d62a185450cfa47dc3fd94731ace37a432489950b9a103c03a49958a861514a5c856d298519f61e889ad1a9919261e88d1705d633c22e6c3d11b7a0bac6a542ff824e37940f581dd05fe05c40de864913420f444e382d70a7e1504298852f0e4a10e44ca899f0b9a04349ec8135001a27644d1867d1411268e2a18545081a27e233ec67d0cb23434a2d8d688cfb167496b8831116a19f43648de913e63934681945b1ac1173632482ff07a2283c4f68d810b9a1034a2d499f824e37940de8a0f05ae012ca3d8135021a2aca4cac1271bca07ac0ee82ff02e206f432489a1141e0b5c4ca804b026a04346c5499587a2) (ReplayFast.packedGroup 6 0x5bdc606422f842a17942f18fbd0dbe058c6ee82730c0627dc140822e9f7b34a41408ebf07fe3b227c2cf851f4d3ee67a182530775326664c8c0c9f0b3e1410380f9274a47fa7dacbd329222ee222cc3bf08b13ebe5938b51169242845754f9b84923a627c9c60303e13e461298e869f1b094c7404f859f0a0a9c07b80ef19764e94a964f899d663e1e1408ffe9f0b0a9c9d295d9224e0a9c9d2827304ea06441d195d91a16194432780f7219e3cdc7bece3f03e13dee8a7955b03b93dce36f8789042a4f941e089f70c064d7a7afcc41228632027adcb2522862d02144cb2516822ce41448ae89eb3024c0144f5595fa2bc45718b0111e62be2703d60f1c0d3d3e5b9914316693d361d183650a8619ec18144f183be12e427884929e932d448a18b26974b26045f4834117492c5e58b8b35066e2de27a2c9ed06053d0eb578f88942328448054f4182861afa79ece3f1e620e8c4ac8f3106d6077279dd5fd2ac93cde2da86be9e6b08ec0144f3184e609c42bb95ba9e5f164c03948d98c32236278dcbe92fe22f0a78ac2e505ce3cb2789c9d5257d385667e8f17081a3852787d0d72e1936e66dc92a88d331e441d0924b0d321ccc6804f0b83b2079c06b817702e6010c03e4f038126553a780c4610a3251aa77dc365059e15fc9af4ebda3965b4c75e4ef584120e8489d91a51d793bc630385889cb30e5c72c83928407080c1c94eeb812609da6bec203035602b44878d7c9dcf0f042ee83949dab011c0ba4cc98bc60f042ee83929313029c0df81b9015a2624494874b19913b2e3ba86d699d31ddc3b68ce884c7098c9ea812902023f3a38fc0af015224a238dc3770e361c7a34cc5a10cc21a62761cf1f1e2e100c70a4ebd8b722712490c1331241257e023895e9d770b1c1c94eb58c2a4d92753c2e71d553a8e3af87510df93a8671f89f69d2b5f4c8834ddd874607c42a08ddc84c73ef48229035281e098ca4f4e93a1023a04206902e9c9b1d5c7264da39b4627ca744c1571aaa0dac4f94e6f9fba1b2c81844ed86de13b4bfa4e5985de0dda241cf091fee40047ee90ff243e120a727d1f90df61acc1224e3f8c0638fa726c6071b71392e0888d209c931c84ab94e4781160dec1384e419c0626ba05ec9d5017938fe1b682729c7b27448de4e3b86ee0e4a71bc42721ad38be257847103dd38b677186cb1dcd25d64ba8722958b1e345624e2b80ea0fea714cb9b151e2e7ca698b989c47007c06e4e1d8cc21a742b686be9c3730cc11e4e0b8406070239dc7350e7538266dc81f09c071d5c1b483269c03017c1214dff8726020c1c64de59bca597420796649bfb2da46fdcb25168e5fb45a04df9964a46dc5a04df7850a008c0d580ad1b3d36ae6d58f0e88333a1c81c840f212d0d263598349083137d63c089ae9be329fc8c18b1c9bdf0d1c9544de98cfa090a6f2cebb1d8a10247054de1863207c26eec71b0b111ae697686b90b112a5e2888a969bb33b2c7094a6394c6140c5354dd592ae178238fc71f0b11374e10489aa9ba309dc374c5770dd1373e84786cb2115372e9b590989b933cdc78a840f1c451236252848c9b8f27446e2c11323791cee39d81f099bb0dac0d5839295a3335466e851115a1370e4ac83f89b7b396c7fe84091fd136e635d86b70b1136d61428023074e09a41b5874b03dd36ce39981f09b6309f472544fb831e13ea6d7c60103e136ae16f8fb88dd315fc35f46dd8dba1ba40f84a09840228226d4cec91d7e100476e4da785c23ac26d2c36b0719368e1b581ee9b431b8c37a81f09b3f0e9c3a58ca89b3307640f38cb102dd12be03284ae9b2f023c06e4039807235726cad58f2a8a39b42008e7484f33e346ca82791c85365620084031c95286605280a31431364e0a9815f03dd363eadb8eb29b1b435cb8694fa9b1743848af4d85811202d248fc5c1123d360e1e2852e9b031b2c7d74d7d848621143db81ee9af71d5c3a686fa894354842508835000e1ea44ad4d7982065c0a6bbc2eb296d35c610090ce9adb23ec97185de9ad716b46ae4d69928217726b3c74b1401358601f8593287e226ea13889a9abb164493d4d5982ce05544ea4d5782ce05540f74d1380a216bc6894d5582ae05a40f740b993aa02e26a7c0f501da07ba6a6c5930b323bb26a5c1e103ce046a3e0c7c10e7d352638c8d0e9a8f1d2c8874d45866e2fa26a0c3972b0a0c0a69ec18f09f134e63ac86738ce6243269bc59d00765042699c7630eaa1bf2324c64917d134b684182e11f8d34a676c8d2585024202690c88105a1258e89a96f70b6a17b200dc0190036005c2f189629a3713cc6874d179a2e3b3c13d8f9a9a2f09f41408ea69a2b193cb044d0f8c0210da686c4f1010927aeb7b8cbb0bda16d44f54d0989e610da64cc335045232625f6c71909f5223e38a819687830e8c23281f0861716542fb83c109ae1964447856b1092216418546498c92130c2608bec8857063c21580989a070d5c3c686fc9a030e843c8890499fb3c0c17582df1fa933e667c82e505b23c0267ccf0905be3eca679c42b09ed33c674c82471d652ade2888503156d33b60c88ccf831a00a2257c4af2639332eb0295d6929b062c4a64cc9840201e40c281ef019603ac48981c0998f245c07c4cc583b24ae265dc3a5028207ba420c77703fa01b44204cb1825a04cc46a4ca9840e)))) (q (q (ReplayFast.packedGroup 6 0xc40398eac9fd358a47c48f6384060c9c609420386ca080c4f94ccf842a01e40aa81ef13e6024c6674e6d804a0a9c15487550f1208bc73680f701de3d8c022815503de1e0c15485fb00f206147efcced07253f566d18fa69ec71d3c3aa822f1dab3e246098045226a5b449494e6d804a19041538755007308bc01c4d73865a44d46094d198ada15e434b43b1a5ce45c41d8403981be346401c93072b3641447408e89211500e668c80f701de3e9c76f9051205e422cbd2915d0b5a00e412a824b1f1235cc7b54d19a60e037c7368d1905023efc7088edd1d13095c0394e6d81ee03bc6f54e43886e13ac2304deb85023e9c7df8ebf1dba5e942d6803f22ba357412a824b1f123a646b9d29300b608f42bb831719933c0c0f74c2f812a063c21b4b8da0a240bc200908a921315bc3fa48fd851209d2117cfa711fa03bc07b822e91fb564c3f7c2811f7e571c70847eb81ee03bc7d3822f845e01be828806f211508be140822f1f4d0a260498d54845f3b747df806f880a3a2469440639daa24b2012c06f054e018cab88289045e037c6f58f6b01e60aa432780f51d02499402887eb2f6a259c81780250b3e3a4ca1647eb8c9e37ac2f285e30f120fd4b0381dd0d621fba303c2e7296d018ea94828900de0a9c2f285e30f1208bc06f90511bd603cc154864f1d02014c3f58b8d0bf6018c04689671a9240bc48489af0cf6167c9328b091ffe2c94197912480c70a2403780df045e0a9c82880f30c9e1fac5c685fb01ea0aa40768deb0bca178c3c4806327ce02c466487570c0e2542031cdeb01be30bc869928b18661acc4d7800d002e018c47e4c2f9cda3f525c6c22f01e63d8c03747eb9d02014c6f58789296a3dcc3019081135e150c33d840721a6423c71c8fff0b3a2e32144c06f054e30bcbd2822f0512259cab8827d01be1fac7c78f3f1ae603cc154864f01ea3a841248051004a4e847218b252c622d0464cc44724ad009604685e50bc61e2436f89f7095653b41b781ab09e633240128196985f0a2413e97b50fd701bc2f183f50d62453cb0382a70bca1e2411782a90c9e03d43f58d7300ea1fbe0d58cc8851301bc15385e50bc608bca9482890fde0234109822721a635246b186b3117524263c490d30c9e26ba3f7c22f0512259c64c952901be0a9cbd2958b0b3209f47cb8ea11e7e3e3c02982490fdd0a2613e806f0f1208bc153864f01ea510414490d3251626bc61981ab00350a26327806f045e24241448f73185d3d8e2f294ad2b1530be13e96e71f1d0a26484822f05520a9c64c952900de17949d08c2f1ec60a24a568f569ec752b47334c2f845e326403785e5295a10fa484c64f193201bc11780df079a30bc37586f71ee6562c13e8fa91f063e5c7508053121130be1e6864f05520a9c64c952900de08bc06f93a1087e30bc8ac82891ec530be1e6843f25ae20d43ec803f0b3209f47ef8289185e3cfc3f788db0cf6456a7efcea127ae236c1b285430cf63944741915b281d2c7612f8b1c9fb334dc7954e6d9cda5a1481792650b3e50b2736d1591cd93f56817905124ca3dac740859f00aa54e27e9c0af00513e160578f849f9f03cc7134f639eae10f47b1406f80de168ca56822e9f0b02a43a5428984fa09241444f7b872e0e4c1778e489afb1ccc1c94d098b2e1c9cb544b8d85ce4492484c25305ce5a2247ec2271ac635f447e955080df08bc07a80ed01e60a9c0378b8d205e3a04484804f00a24a2c7b549098b3e3a046f5890901be34242dc90d32516003400b81491afa02f421c80709a13167c740926528592e361178b8d01e60a9c0378909274a037c750827d0b323e3c68495711e7e0144124942c9a1309f47c78d730b3208bc0798ea101ea194432782a901da0a9c06f95291f2e014c3f7825304923e0c79f90e70b72434c945831913aa353c6be95f703e2342447ec36f08ae1cec1c947ef96722ba4a9c843d0fdd01be11796e700dd1e96177956080df2e347de8f85045e2e3464c958b0b6e17b42d082a72ae24e9406f87a51d26423c6f58e811ed6499401f805111fa10e40b2806f1e561ea441a90fe8f4b16dc2f685a1054e55c406f8e431d4200cc3d248fd8b6e12ac6a781ab01ea2754328864f1ef657dcbda83fb086a12a427981f08f4b09f47d48f3f00a209240b2806f1dee1e943e888fc9f0b2e3464c958b0b6e17b42d082a72ae23e147decf8f1f5f09f48174f85a2b6037c7d78fff211e3a047b5803f1f093ebe8ad80df1d4200cc13e8f831f523cfc7c2c2e700a2565ca1787d69d4309f47224e4384fa39142068fa09bbb09f47214c9981e608ba5c6d3a5045e0a9ca5a45fb824a24ca2e6c74b005204240b9422f9f4e0a9c32786511f0a5e94bda87eb04ba08542f285e30552171c117832d0dee1b849d08ddd04e6180c4d781f122da4edc035845b22be3ebc2fd85cd171a326461f45fb9f7a17ea117c2a70c9e19447c297a52f6a0aa4117962922da3a848da4fbf85023b22750c2150bca178c36f89f71bba31a630182728fd708542f18f3107ea1ac41e0422faf4a19443279295276e116c8af822f0fd62cdc7df8f888fd7178ca9a85fba05e41446f583ff1d4234a2117d7a522be116c2f19535252a01ac12e85c7045e31a459b8b8d187e4b9c3f5916f0fc220747df825b0bf608a463a8e3f1bea30327dfcc3f066a) (q (ReplayFast.packedGroup 6 0x242603980250eaa353c0d5924d2f6a00e4b198582857701cc012875500ca353c0d5890913fa0cb43cb817b0fca1fbc07982a7007255c407b82bb04fa5a3a15dc2bb049636c207bc07301360aa407b8dfd09fe4e8a4fec073004a1d540328d4f055224243cb8e0700ee0a9c01c957106561f94079864113f9242603980250eaa01946a781ab0fca1e5c0798077054e00e4ab882a90c82037c3c1889d0ca644d4126890901062602032c7e50fde1e5c012807301e60a9c01c95710552190403296430ca61d343c18abd00922b4260dc1b91c760e5a568c5fb2a125cdc3a54abd828227f42fd8f2e93fb037c6098909a60e149c4fe8c7912125a723f2c7ef0f2e00943aa807301e600e43f287eb1a9e01240d5924d2f6a5b441fa47ef8f2e00943aa807301ea03b407982a7007255c415481430fde433c0d58767113a27e6196814329663dec0b884bb099a14c46fd8e35122b15ec55b963715791d9e1268b3a8eab1d543b386528fdf01cc01280f30f2e1fac03780490fca03d404d8077054e00e4ab882a91a9e06acaa884550fde0cb444e8e0729663dec1958171097600d47148e3515a217547c08fad04524dbc60d489d804a01cc07a80ed054e00e4ab882a90b0624546ff8f3b06b11fbe012807301e61e5c3f580490fca353caa88455035600e407a80ed00ee0a9cab882a9226a09348f389ab0602245413e8f831f523e8c3938b168fd709f4ae247e58f2e009403980f501e600e415482a703be07a40328141028604f4715964307ee15f4329973700521d343c180491e5e018c73695008f2f01cc07a80ed054e00e49f283fd811652d498f85771b4608be032814307f9080e29389fd202200c42c98d1281ef2d1459291a314f901de3a78d3e80e701cc3b3862f0c6201dc8378039040e077203bc0732a0600e2039c0250ca601cc7d380250ca61d5415380392f4a5ed4103906f01f207742bb91fe80e71d547d3803900ba03bc07b82a72f4a5ed4a9a83f70aee09d404990ce807301cc8288025007203cc03995930c823772039c02500e6194c15380392bf2080c3208025007203cc0398653054e08bcafc80770f2e037c4fc4797abf23a8215dc27d1f9d08beafc8f6280df0124abf93a28073009401c806f2b2601cc32982a70c82037c117905b1d9e39d468b802d0b26587c689801725f23d82117c025007201bcac980730ca618b4153864101be08bc97c80172c3e0eec7f48fb0845f564c845822f1fd20eea117d593045d01be01c802500e6194c153864101be1fbc0378d172c3e005c97c82bb0b1a0a0474b8d351c190aee1408ecc80df190401280390fde037c1408d4d1dba385c7084039804a01cc329862d0ece0a9c3208877007201bc15d905b1d9e3d8468b85af0496164c01b85db113a572c3ec8fc122560b7c16c8f1d02c23fb215dc2bb1f4d0ec65b48b208577190401282a700e6194c43b80390ece18b4037822fac3e01fc1df8edf21163dac2c980370496572c02a943f1f96225c44e90c90f2e1f6440882bb225501be07780f700de3e9a064c03f0b5e0ec201cc0c9004a01cc32980ef01ee0aa411780390ebe37ac3f5838f072e05543f247eb86aa37aa117c025054e01cc3298767055208bc01c87eb1f4d333e13e82811d591fae02280ef01ee1d9c3af8ccf1da900e63208025054e01cc32987670071032601282a700e6194c3b3862d0fd603bc07b862f055219040648d730ebe37ac2fd895702da1be26f5d3c30df535ce3b38dea8763092c6ae40c98ece020c3f588770ebe032443b80ef01ee1d7c1ac8155197617ec195818506ce37fa064cd731f1101cea94802505520a9c320878f00e603cc1d88e891cea416cac980df0062164c12b8d1316722ba459280c916813a26ac98ddd81be3a0484589f98b26385a1d8c02500e603cc3c787830eaa1d3ca9482a9054e3a241d849098066344a1d8c9f91bba242413e83b104ae3e62744c641004a0a9c15495290e9e1d543c1878f00e603cc4fc89091d42037c13e85991d113d8e13e8fa49e5f077c4b68e589d13385c7d24e6d83be386c12681530e3e2c5c30c8c1692cb259409289532bf60cdc4954e0783560d9c1c949f9921203d40768e0713f1385e0188e889c0f52d42bb80f501da09741d893132aaa368a4fcd4b50aee4f5c12e89f9049a0ec269ac0311a250ec659c8ae9164a2d041d88b4693f308fc4fc95fe921353ec0248077121252d203bc077040709f47cb407784fa3a842048fa480e71d5401282a70c8208bc73680731f4e41bc3aa80df00ee416c73a85932b2a344c1018f6080ef41bc3aa80df04063a2c7408f2f211501ce0398e6d004a0a9c15487830f1219047d3906f0eaa08bc03b8d349a2709446894d358eaa037c2cc82811c1a3b3401882571a263a5c101cd35040e386a03bd06f2c521d5411780770eaa1d3c101832b1a6b081c65d90a9011e34d203bd06f2c52037c1ac820705ae27cc70d837f0502385c703859900ee59fa70bd4951c0901de3eb87d10f4e1e6c03b943f1c2d01ce7368025054e0aa43a787550f061e24117864101be01cc7f58f631f62345c1dd82531e5f56547974f6381be3facb148f629fd73fb473090111fd3164caca8e8880e739b401282a705521d3c3aa87830f1208bc32080df1fd2345c1dd8f4304a60a046a680729c770bd471d407384fa) (ReplayFast.packedGroup 6 0x36be2fe8daea0b3343ca8289aea0af2f94a488bbaa093138c24744e589ca046a823d3d327f618e4068503f935e37a281dc6030bfe1b72810d0212f4901be3af875100dd2cce2ea8b3318c92cc65998b309c130e947045037a6b2362a81ad7a903e132262bb856f0afe3222560cb4716362d045608a7ca06715dc2b785eaa0434d648704ebb9d760c0a56fc6e903e11fc63f8846095132944a488a64937f26fc56f85d51511406648e847898e32cdc63985d118e12cce2e985cf16653bd628c85530d2f466433e4325864a1adc34b45d78b22175c1ea4e4ba52a3bd2250c40d09410f063c483c08da71aa436949ad84ae26b24b4c50512d112561aa849493d3021c4f4493d840224f26fbc1e91c9526960538df688ef143c4d2420f841e11da806c51325a9214630288509d9b19bc7664ce98eea33a2679c19319e532a61d38ca8992b050464a49558f0a2552805c03f26e14026271844f0ade10d400f8571092519f6113867ca00f17040f850038eea48d27f9c50f28ad3fc612c97249fdb045cb914feb84025b7a7f4c2512ad926ce2d789b29edf3cec7b78acc9b1710e46c54fdfafa23ffa3f8c7f108b53bc601280131de10a2e1458c070672316a349c08f0d25214604b88509f9f3c549d34e439c86116a7e0d15f182d35fe5b08b6712062a0a477c8ef06052ac65588b5085871f346bf82c298cf318c3b88c669f5b3eb47e0833d1cea2d527e0cb27067e312a7d6caf71cea2ee27ccc577002e090249cd5fb127135165d38d451771300e19e8333180531266598bd3067a31227c0cfff1fba111c7fd4f7596ca3dd45954d339ad2255c6994f7996a246dc5934df1887a3fca615c11503dd24ae03191671256008a606c9f92d2d2ac66f88b56928f178c3c48951128d274e4e98cd4954b007c0c894a692871e2437d493b95620ce4552492b929624cc495893b11e6250a090cbc118e630ac63a812118193dbe2898cd69ec315fc3018f3703e13bc640f8ef098172e2c1148c0a9e77151c9b188068b53130c2d44f2f8d2a128c03441138226281a78fc81f03e11ae635c81f09e3b251433d4f17af56081c6198ca904813b5678f83ff1e2d3b3e181838105a93b361b482ce9d2f02542184e9398660902744c661262139d619d834117d139b638a81f09cbb59f412b8f6e9c7732ec08a91de9c6b35244d74e33826604b40144e298226124a70bc18d123138363c497c90ca537f665d956123bd17a62f483969b93358c1238dc89bf74be43294deb9976025448c4989874626226eed177210137266b1824919f536c680482571cb935ce2b688369a9b21147ef496d82de25b4b144d3f84a6091c7194d358f12194c689c62d0c5e1a2c2f04ced8d7a134a64dc227047e19f66b1867c991f15dc2bf86bf0a812e9679b872311752b460d58d4e957b25647154ab78f12193c37083c093fb13a429648fdabb223f24fccb471682144453e499d841e03e24c4cced1aa926069b98a8292eb5cdc03142a7854e364a3dbc19303221c8a195c3a50f6e00a40f781150655259605896292c91257e2ec912a9213311c8a18ca2913b0e5c1c987ef858e37ba3cbcca30df35f7c4ce44bfac362a0a1fec4bb22ce2da215dc97507250aa63308696854f257c837426399965a4a07acc6d01ea31ca117c2471ef1080eb3c8ffa813302644228191072503de319887681eb12fc637407392820f0201cc3a303dd00d68588ba4804b009401a87890ca618bc8cb875500e603d407680f300ee00e41178d4f035603dc0b8806f00c903de267963280df1be417e97c880cb011c4d54035804a1d5403980f501da00e407b8049006a029c0d58d4f219e1d2c2be8e2a806b01cc07b924d2f6a080c01282a9057652cc19682a700721d54ab880f300ca3a2c0378263235212ec01a43df80624e5a15dc07301ee012407a80f30576029c05881b9298e0f7a15dc07301ee4934bda802500ee0a9c01c9571226a080c3aa80f300ca3a2c04d82a900de098c0bd91a509763ffc58b87e51206599a131c0f501da353c8679508840701cc0248025054e00e407680f50eaa0ff40798783232e194c3178083045e353c0d5889d1356479a07bc025054e00e403980ed0eaa55c407980651d160aa415d820304c603dc05380ad0356353c2fd874a81ef0094154803900e603cc0768065054e55c474580f50eaa0ff415d820304c60cb44fc879702f603da3cbc75500ea3964b2196b884c752cc98387551d26372442e81ab1c0e0e5c1c982d705fa0d6c1b7826309a61e3c3f742638076128c1314203804a0a9c01c807301da03d43aa83fd2ae203cc03280770552190406f91350f2e304c1014797804a01dc15380392ae244d415d807301e60194745875501360aa47ff8e9312ca2c5c25d898907261e5c6a7817b06de1f9448196670f1e13343f7d197138d1f965458a77066e29ea3cbc02500e603cc7498039028654242bdd1970f1e134a15dc025054e00e403980ed01ea1d541fe957101e60194745807705521e0c8cb86530c5e020c1178d4f0356227489a89811ffd0196012875500e603d4079809b00ee0a9c01c957105521e5c3f787e500ca353c0bd81ab05760124aa88455274624247038393065639244fe832d296605c425d80f71c6a15ec55b8c8f193527f60bd802500e603cc15380392ae20aa41268c1301ed))) (q (ReplayFast.packedGroup 6 0x1ccc97b830120aa13da454c713028645a48da82b483d3076c0f481768e2700940098e7502ea0ab432787132dee44ec622823b05551c4e0ba82631dca39d44548fa71cea05d41318ee51152193c15680250026178c5a48c01188a560c00b8712969305d41318ee51cea22a432782ad004a004c2f185e50f120824031808d161611b4681866106022612585c7570d5a3bc2454c64f055a009400985e50f1222a47b891710c06181486293bb15b226bc8af90d7166e2d345858a2516a2213c5a44f71842a011c04593e50e961c4a73ace750bdd3c2e3b480f89d2b0edc7be4e759dca098c012864f1cea3c2c15582a10b725eac0bb820123c6168c7b88e9524fa2da421f8f5a9d2b193c32882ad1d2a1af487d933f09de25aa7b8d1e30b46198c85b9465087e304c7a14f0b9dca193c8d282ad22d2082445884792276342c79b826316d205d473a80251642026c02381b9257e02ec04692131e153c5e5a28b0906662bd2785c457087e1cec8dd4ee583b2487276ac26316d139d6012801302ea098c73a8201025e0ff4496808b1a5139d6012817504c647346b9d7f71a512546bdb8a2a9153251c4a8426384c60ab46b986ff235e09344548db182ea46948568201026205dc4cb8ed52b0522a645482ab1ae605d413186ff049a0a348d797c9055a46946d882b52bce2394857903f06ee1e041c94db191520aac6b98263049a0a348d797c9055a00943c4903f28ca3ee26b9c17511520aac0928263055a46948ad85b923b20a3478b97ab056a05dc1008c4528ca3e9a622c7890cc640fc8f789df08ca51fa4a8c7890bca178c4a8910f0df930066008025083645f2600c2ab056a3c2c32782a09153098c15691a5041244ec3c688a9235e265c12648b18b6e38aa454c20902ee04fc89d866322b5106e75185a12c11098e20d8263055622a414a828d024a0ab40ba91a51162012c7dc8c4518020ad485680770b062272600c1751162012c13188a90556049415691a5188a3004100892d0156500a622cf171b3e02a46b94c0180965194b6882429163098c4588141236a0aac454841b1b620a3414982ad02ea3ee4389808d12d64cfcb49827984f209f46ca4bb79cea311419f8bb69163106c13188a9216e332c600915684c7106c104913b22d205dc4549195216e560c2b68fb9295a098c6d848a9849a106e2f78d0b055a22c4155915b051a3e9c20d915b0b725eac8f185a3055a05d468585ef11620aac14680251e161c4c046896b267e10fcb4988a91ff1106e8ad85b92f5605dc10091e30b460ab468585ef11620aac14680251ee242dc331841b28ca30047a14e4b85ea5172458c64f02ea082489d9169054a3cdc72588bb116238fc7dc8ee5008e484cbc7841b2d253dc615588b1051a198ca328b2084db09b415044f78e460e540de84f69dcb04940bb81e721ae5e944ba8fb89dc73d841394ec18f0240fc8be4e9b8b6e10fa743c11303dd036623c80d9251534fe4828588916334fc4584e13837202ea2dfd58d07ea54242df83289113384c7718ec11d3616444444d81814a028c50a47a39b023eaa20cc419212e3a1c81c8ee51ee2164444480a30f452226a1588889c5b0a0471649f99686288c5a089f924c22d1a454c8a91f21470e26a97989d0b18f48e14db19b62095474251c5a10209f47d051c381b60a828ddca7d14462d045a393551671403612f900c9f330a34155837904e63e6413851b385420aaa8d1c457233f02346874e27848e09f4713519b8a62115c05d50c5a776116a135c2ab04d643128cac28d2f19463e0f889590d7d461e00b819718651ede3db81f0a30b34ac146952ea3070de415193d6a2fb0aac15a80cf054145eeaff90d2a2ef4d641574e1f806600f470f51758c9a59327dbcf0d1fc6404c4cf8fb6a2e317fc3018542978b2f149f6516582220b528b1c19700e91a1e1b881968d031a1c2b18680a2b30a94ab851579ffa095c72d4e8584a63a128a9d1af2f921c044d786af1282560c1358636a2a309ac155513d85420aba89bc08b224f0a44b0f51259f0609f47ff512185c24002454c2531151034648e80d0a21f1b9436c910ea23b06a461944b3a4fa12c687d90b7096212cc2e09582a21f17743308984855b0e84156510d8c4a490a880c78d0f120ad287cc11105a543ceab795368407080c7ee42ad874e0aae15682aaa1e3415486f50eb8e2e065a874cee30502425a274c46108b613a46874ec59d8a0a048204c43988a17446214c6f98de524461f50e585be3f2284cd09907f53c06780845a85070a0c7b550e38ca6465cb1750c591aa18da860d08504963d9a85fd121159942f676e828121153b2ead785d10fc6231476549b393663caa858c577238e18da854c36d071d429eb218652a1470aac94682b4855b009415650a186260d9c0f7509d8ef61dbc66b4baf820e00dc5d75099a3322562849c3d921bd3d667ac81ee836f06dc0d781eea123063c27e50718e662412836c1b5035607ba726c75f1c9930ae2b6920a82230444615506996125f8c5a24ed58ada15e4be64b339daa33f2598cb331661343657991b7160132dea8f857f2f3d044e6868112822b59043338039822a044401c82ce97972fa465b8af50ba22f2a65bc5d52be131c665b8c708c0336bc21a45fd8bfa180433d94f09cdb1e0437d47878f0e39b282dd6010cc1) (q (ReplayFast.packedGroup 6 0x193c0128dcb09a659dc0a18f131bb21a6450c837d1ba9376615283791bab09cc7a14dcba74a009c10482a5074200946e5837d04e6134cb3b81431e263d0a6e5cd0b004e082415283a1004a372c269967702863c4c22d84612f4a06f41ca85312a9239226e9c1531b85372e9d2802704120a941d08025070a0de413984d32cee050c7a18dc393aa4caa50cd6ad2e024002501c10d13b51fc650c8ed28eab5aec8cb8755138e53ea2adce9f1c323bb45018ec68a9b1e3c22d919700ee1d545db8daf002e1fc21a9c3530a9a156a451c727114536c625284ee9b0301b48a54d739e6e0da445d4d5d920a492a69ac4170182435a699c02521452c76560870295d71ccc2c04ac1804a004c316862f1ba92ac65758b1d156129fe01280131a2619d42c0824d1c7e2d243978527081e2b02512cd8114fe027c5124ce1804a004c69a48ad8f12009400983c113b503f60fe80fc9147228c4564cdf944246dc5144c79a7ca3e4c9af491b859a246a1a9cfe306a6395a622c091086930061568653176e005c8938fa6976f5aeca7d91971b852d5632095012d5a2d525bcc64116a92dd67fe8fdd1e96396c2c88fe894f329cc12f8a7896e31c5c1c64b6fa0263d4c1288e6296ab5a7c7fe8fdd1e965eec7594b0b96aa2c2c2238df096b740447f28f511c3e5ee25aacfe5201e10ec7fa456587a615946ae48a3a216228a5a9c50b19c12d3671c82531c4d2d2663c8fe49647078403445dba372176a58ace611ea209448084b0b9fc211047ed40b793aa02da545cf37117528ae330977c94232d3459d49f9801a0fea4cecbb7164a2bd419e8b4492eb3f7c7ee492b8032461a444c30123390e7e1a2839f044913de27b80a50146286a27bcabf013e297a013c02709ee3b9444448e59b6a0e3a444d1812eea267415a47a39446027c53e463b968618545a346138cfa3a4a2dfd6731d6d12b62568dc489ef009c8c082ab050a008c8d28175125647ec3a687851835106e0dd80ba88335c342df43fd85560ec63c7928c86bb44847d9432f809626aa131cb1316e20ccc580402789ee0cbc15a81e904c6106c27b8027215a3b948d28d7102ea04c419781b9076246bc37f8db12f9204bc10082ab22fa3e546da8d9f04da0d741c743b196d223921aed7d50d1e1abc699432f804e08040ba8ee5065e06e407c432f804e0e240ba81311dca07a48d28d7109ee106c13181b9037a0dec19786ff2f9246bc3c68db10cc20abc150869f20aa1694221845f16950cbe34d8b6912ea2d920cecb0f16560cbc57d4027833a05d420d80270dfe46d409e82071dca0c0485280f8833b13dc15a82af0026106c01397c91dca07a48d2913b235e1e341048997054224ac37f81750602042427b8263033a0df439e9055026a2d84025844308be2d4c5128a7f097e4aba0cec0130836009cbe48ee503d2469489d91af0f1a08244cb82a1125605dc0ba86ff06020a148b484f704c60e548a985a5033a0d7420c90f308720a044448abd1bb10d7610489f9157a18ec205840505731044732419d942206745b78a2916e6185475c809f150d06765a489f8804f009c27b82b5040e098c0ce83fd2389067601382ab050a008c27b82b5040e3b9449580f880c736d41c6402784123b9415c80f9004e0e1c0ba81e904123b940324027833a45a413183b104120ae40ce916909ee098c0138b7112a62a2c5ba8b7900c6184c0548b54804f05d420d8ed515be009a15cc19d041245a413182b9070e0ec40ba8ee503d20192013c0271b9609f43d142b989ee098c5ad819d22d2098c1d8817504c6106c8b48b6905720e541809650857305d41048ee503d204241bc90a4833b08544958ee5041205d413181e9083613dc89d916902ee04dc07c825d076e04741578291161630041c3837d20aa43746228cdf16e22a2c58a8a2b17d22c8c0fe809f02fa0ae41ae819c99bf2da44ba4c458e6619848c74c0195be2da44ba8b5b96e22a2c5ba8a2b25662de2585cb0b16e22a2c5ba8b1519be28ac5ad81f9013e4acc1ce80c716f21f241be817d16452c2e5b4897506022b7c3998e1d03e12b7e180869a92eb28447168dca92573b940ba8f710116081c03144f789ee106c70648e5806a2842389c2a50f220dec71f82732c262b7a27bc4f704c635ca27bc025002605d427b86310e2608044ba47138c620094b9b932a89ef05d477280251ee2106c0f484f7037246243578789235e5f24023802528ca4cac81f808d05422c2c15597f31ba513de0ba81b9004a05d4a328ee51ee2026c20d8263234a5aec27b90a30f06306a27bc025041245a43c890a707fa412c5a08b4514462ce43bb93b52601106e38984f711ca24ac8da8143040e39d40f48ee5234a106c4f8c8b108f124ae77282b5055e082431e81772f620a82472cc011dca081c07c81750372300447291b5028627c41038e752bce1c4c2e38263125602a49f3843f16722d045a18a7d166e188c7f94c0189ee1c4c73a8ee5056a0abc104913b02ee04fc331841b054113de0f48ee502ea13dc47282071e1522a610a91710d16443a27bc8a90e2639d40ba85c703d23b9413191a5056a3dc41578209052222c427b85a30c760dec0de905508be110c21f8b36969b2d845a4c4bd16b918ee21f847914462ce45a08b4314fa027c0fb44f78ff640cc3c682150bd6250431d8d0306da) (ReplayFast.packedGroup 6 0x6940de88ed070a01a42ad87e5849a3c5a2adc1a5037e01a45aa43cf8ab61f92145c28b1ee9069649d88d3079e06940348783232e2542545c0692a01234e03483cf120601a41e788d3049a0e1c03b91351e2d176e02885af0bb524ee1e782ab0f0601a494648d3834a01a4b568b788ab724ec1a083351555153684c80170032458a1e7c0690a9a0f3c469878f0ea9153603481a5165a0934012854d0fe22d1c59b86190ab515360d2806915160f3c2a68b3a92a308241528951162e3cf475283bb081e0a047d84b17850236524a8cde51e7a3a941dd840f1d5a09f477643c983fa0f221e7ca8b165a06940348077226a2cfc5a68025004e1f944a88b170976027c1e74b4d8f22300259fc06900ee44d45458b2d182600943c891970f4646ea596c069034a2d52545c0690499069601281a5008e4cac6c28087004e28661568d92834b01a450c81a512071e0c69943cf8fca2544b3383cf079221460e58902834b28640ba84bb004a02ec04d806900ee428c15591350ed61e3c12681a524da2144a8087e52cce4db48a18b2c834b01a404d802523760694a80485190a22d12515c047004a36149958027010e364a0d2c02500d2519403b9135198a428c155803518261d443c182a129f60e4c1fc8d190349286603493f7004a51943c88bb70ecd214653e8b4129a62cfa389c64105560a145ba46d592ea2cda34cccb3098232aa342d071249514ce30c86848a37082cb6943a788b63f02130c5b72495076e181837f13d901a6130865103b649cc034851b19fe3e9c0ed88d300d2146c32891fb074e49040a9820b0c9e14cca2e838d23be0e8c6648e0c874f0e9c13081db0ca249cc034851b19fe1a6c50c820b11a61a648af902107b213aca0c88b08d33076c105865123f6146c0a9853304c201a47d6453387420a949d28df08a37146c1d3cfa703b6194413083a724e5146e32793f70ca2076c469820b02de5b4c0348df71d12228413080250a36490405d8d8b0c1a2f3a28dc64f03b6234c10593f711421944939885102de04f471e96d300d237dc7448261074e362c50c86991dc64ac429987130c1a35121d3c0252a8d01a632786d5070e37540ed865124e61b5428d838711a6082c8fd83a702a60094327826100260f6415682ab00d2437cbc749f187260bd472446d583b6234c105865123f649cc1d38261026214cc01289f11f4e0ab49d291ff1b26024c0ca8276874f194432793f72da605bc09e83a714561cc433086d493e3551c93948a1a39633144f846d5a7ee5b4c545426183b64c14469826118061b548a293cd16991b566018ba50c9e076c469826118061b546cc865124e614649c688a08dab116c10586d4980709840ed820b11a6472c9fb88b1169b300c7d3426183b64e34982865123f6082c012826102a6370c1d083a3072509860ed88d30ca200949828d5d28ca4f34130938d0416193c9fb96d314560e9c34c8c492b162d3478b4c4981163d8413a4699854a00d2130c26103b64c1410588d30d325b4c62481db04161a64b698ba585ea477a34cc26103b64c144698699174a31268a293cd1e86300e22d8f0126b25e925d2c2610d32116c0ed865124e614649c6820b11a6193c36a8d9911430aac15693a51a160de45d246d582665e9482a8cb11b691a6622d81db0ca249cc28c820b11a6193c8e58cc527ee22c423c946b1e8509860ed93050ca247ec10588d3004a51949e682612da61a62130c43902a622846e182d704c2372467d94331d551a660ed88d30ca200949828d5d271a193c9fb8a2b074e0e5c1ca82a5191e52d489243a78ca2193c18188811ae60b520f4c74b2381076e70e8fa703b6372c70e81e90d320e9c269958d097638648af8f891892450c6258c03177107a60f491a522ce22c421f96931a510e9e70e8dcb03b61a6471681310d32076c6e58e1d1c5a387c0a984d32b1a3e9c71383a70746358c1308dc9282e3cc417a8dbf1b0e366c36a8d049c4f00940098e2707e62484565c08f159538b6327816f2396436466293f7028622c423c8fa71c4f3e246c58c169c3f00940f491a522ce22c421f87f12d263b6270ecdcb004a387405d4dcb83b6372cb3b8e1f037a118270fcdcb1c3b076c0dc96769b97076c6e5845b1f4e3866a0c97a50c0a41541478e1d004d372e70c864f0d3200946e588a1198a46ca6e5c1db1b9538660ed8e19026259da70cc0271c32116c7d381db28325e943029055051e38767818db51b26013270cc1db0d32193c6e58dd5855636666cc82a09b9700948e696769afb09f477b48a19aba42923e9c8a10fa53576008953e83b708040ed81d90d3219443278027055612ec0af82a11aba0e341cb945d1afa0db488d91df09fe00d430690569abb193c0ec869905560a84013815f274a08040ed86511aba35f401384bb034a415422d915f22b63d226bed24b120a0db46be4d5da6be236c6ae81a499933d841478cc880d332c4096813300d23d641504699804e37549d28dcb004e082415283a10c9e009470e86991c32387c0a98df11f4d387e6858209074205bc8e58cc5028622c479b84791d2a3ee478b8fcf1ea938769d2802704120a941d0802506f209cc7d38e1989a6050c78996769c1b3d846f8d5d91b45308619f83311841376605980ab0e95372e0138dcb1bab56342694dcba74a009c10482a50742)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x365e0c88e169b2b174c6494d87830e42ac37486009647142c2888b6c89fb13f459190909ae709f47574d618ca236ba690c7710aa1300621c853495bb3b841758e8e8237004c014811b01692b566008d208eab02ec023875495873f245fe8f2888ef28cca488a40848b19f4122412788ee049c5618add0a0e2b526a5c23f2d4a46648034d458a1a144c54f4d1b97ca2f3c2868bea85330a646cb4d13a2ae094c12a8e7e96b70a846a58c3c8b171e9c2c54b53901a0d0a577c5010a1a334208dc845023501ce2f28072939b4a545a9430b88820c2a3c3c40115dd1dbe3b789cc88ef11dc5ad426d87421e1a069c0d304d90a762ff829c9a13025468d494f802600944a74099802e0262682c00d1e5d0a9e0b182a699ff07d491040738f1201ca278c75709e133ee1038dea96a74fdc75e4aef84ae3582570c04715dd24be28f892e8513023c1444763888e3422310c7631c5d187e30f8621111926064c08be495b722d43404ad796a62b6c570850315ad074631281d099eb384412b8edc99cb449c0f84b5396a614442828ce499d70e1c15a4ce7a1263a12664cc5b236e3352294cff720023fbc7ee85291d6532d606d82b0962f18f406d8b169967028c50b429d853a5762658c29705611ade2bc86b72bfd319667391b718c9240e3a78902995f5944b2986cd0d9e4232655ce6f2059323e3af8c3c98eb04441664b5b995e2d6a637d0d708ea18e41fd4c6da2ea451a634c05b2e69312e01d80371d1d31260d981a900b130fe25384a51d0d045e08b802898070c541b481f098030e8c1664bb7805225c471b4bab990617446424ba58b764fea5bcc78524892dde3538baa96eb24ac1204b6f9e223ca42078e208d6b1ad499e4b5b996a14246714b5396a633aa5aad1451356388c09a4b4d8aa640d24e9c9d3190d27861138d630af2569c4f04b3f8946124211ec227047a358c88e9144965b58d4596840b0822399a596d02d081a39fa58bc373010a07ba4b8c0d512e12c5674182491ed92c2e08889ec90e321c41ac4aeb9eae09247334ac1916a2722555c6c919e9298e5318a4086e707bc1b990f89517427c2ce859320851a5e34b824094ff321c55a850b18fd29664e891be94574da45bb498197d6140c5f1479793022d8237cc6f9217e1e5a4e9c50318fd25e69a390fb06b11ae60a184b50e9e1ae2403cf6f100d25465b091b716551ae63ab875f0d710bc617882d1027a05c22d4c5a92d2524ee05080e292071d5c3af87630d7100e601c82d091434d6485b8e848b5316a44e9488f9d0a42dc86e47e5922647023aac1b10171069611f867d0e2e069237dc56d0aee15e4a428db8834b089c6b1823f047a386c33e80170032223a034c069034a009c26787890eaa1d9a0edc1a92395069603480250026009c36f864f0782076c0d284d10976456c7d3905508b6457c7a441db80d2009c36f83a1117600940098465054a31a47d381a580d20694013802500260ab4155893b03b2079c66280d301ae244c6e141a580d2009c36f84d1099e17942f181a5004a004c1d08209054a22ec23686290e32076c0d588b12b165a5459d41db8c9e08241d080251456466c450919e834b076c0d28b5483b701a401386df0bc617940128013055a076c37d864f078217741c98131071d076e37d802500d20ab401386df0bc6492c2f287892dee004c3f291c1027a193c1e085dd03b60e3a3f2c6fb004a01a415680270dbe004c3f246fb80d20ab401386df034a0a943278e951e85069637d81b9004a004c37d91c11bb2069412681bf2a023e0459b46fb80d2069415687891a6628ac0128d5d00d20694126878904120a940b7890312a21bec2578353167525468e58069004e0ab44a88ac115d525460128d5d00d25bdcb208013072a5e6ca5a897906ed240e1528069004e134425d8025055a1e24b7b80131a260e1c1bc8a7f1e8906960d281b9034a01a41568027099e178c9258cc5120624ee32782ab1ee60a82481c025002647046ec813d00d208048e588b10f125bdc1c2837b0c9e06fc4f68f8118d63b0c5e741a5804a0ab401381a502be374a0d2c069004e1b7c9fb81a50bca178c3c480250026193c77341a5a7ee00946ae8069004e1b7c2f1924b0f125bdc0098303034a1f9623680270dbe00940098393074f193c1e041a586f2193c4f64121abb657445f4406980d2069409083891205080e46a82aa8243048410187e5074d04860d2812111a704ac098911e8fcb0694090820107420a941bd80270372054c389c9f31f4d156e25594fa8243069409093f70402470409f80692cee1e3c5db4203951604860d280690242080c0988077226a1f92101c1a5024204c434d812f0ab601a4012820308725c2c389420391a6080cba48b0a91a71a6cb80871396de40547f390131ea6398c2c6803300a250a2090c1a5040201a4b6981210fca04840d282012da60e1460941218ab6234c0128013034a470410091cb03823764b698f810e260dec09048d3834a156c1c28712839f31046358a5b190e073c63b4713804a004c0d291c10402472c0e08dd927ee33148678175097601a432093251f0231b452c8c75187e31cc63783af0e4e2c545ad455b8ab6234c38983a7834a01a4012807721460aac89a8751074e00d46cc837f20a9234e2ad81a5040206ecb698c130e27156c03487128ab7) (ReplayFast.packedGroup 6 0x6441b795f713864b0ca7d84f1055a1e144aa808321d637a21b7c0af06a200ac0ee84cd01da0aac0c8836f09a20ab442e817b01360d44103930b29f613c67bd8c41190a1de4278436f840e00ac0ee930b099a03b4057835105560644156885d02f6134404d924d295a5d442b885a50aba37143b5874d09ea0d441b784f198822ad453f8d9086df00941b79247137d0dbeac98025137e217c0ca8727145509b65ae8b6516c65b6c5ac40af855a00ac26884cd03ba03b41038025015e57dc961836f2da605bc8e584f105461e4c1368e1b29f61d9a278d6d325860aac01a819126b25404b6992c3199215fc8b084f086df00ac0ee82ad09a203b40ac885d07660ab41558359072e0e343c2836f0bc102be0ee802b09a2081c05480af26161a6c293816f0e3e597c092860d124d149e0158207261648b2278cd051882303c642833712e900ae0ee802b2dce03b410384f102ca19cc3e382d712220e8415182a705ea47bc869915b0a4d244610381dd01da00acb7384f102ca19cc26787c70dbe054c02382ad055602f46c989d5050a06449ac8023124258ec8ec89f71a12317c22b45279f7a10e422640718a4e01c45a447c7855a0192339ce37005513c60158207004a19ccb69816f027a04fc27886630f8e1bac3fd95b91f9e456c57d47c7840e59d40b744f1840e19cc0b78143027e4fdc8e596d303ba00ac07680250ff640cc33182ab1b8a3a1414280230e3e458427846738056009471245e186ce17822e2cc411902321464185c518ed17866cd92d88b77084c033802889e30f1429786f910bd065613e8fa8805713c4156819503ba03b4103802b02825b4c8f782f515c100ae27882ad032a0774076809b0976081c015815315c204b41538d93060205ec2f08d7b0b761f1c151878d193624422ddc2ad040e00943c08381010626348c38e0e805713c426786c1032a077407684bb0ce627c415583a92396081c1568e1b03ba27840b7813f01da156c983824d05ae16eca7d95012a1212ac1a28c6f0afa203404687d5125200ac11249f193c2009414288a10322008ca7d871f156638e47ff8e8104b2422a339c9e10ce60e1c2ad49e1a58652b42ba871e8ce703b415582850322008c38f92c329f63872278c2ad032a077407682072cee134c0a98ae109e20bd488344f1855a07740768195040e59dc6c9815315c219cc15183872cee04b426983b713e255c4b528c9b13c213c24f8c09b02f612ec488c24d1afd19ce0ee82ad01da0654103967702a62b8433987c793e214c4689879710bd19ce0ca82072cee0ab40a981dd01da2b8425d8083216e38742d3c28b1b7906560ee80ed040e05642d384cf069e0d5c1aa82ad0556353c14280230dde1bd43718aaf2c420e5c1c697510e761cd40ca901d0ce5169e48881dd02b20ab410389d509a6059419680ed004a0ecc6da87c7068e0bf417788a10b4e34e4a7d84bb1eb63ef46328ac29a730a1401184a32e1a12a469c82a08f8f36d41d982ad1a9e03b40c6838d001a004405781950a5e1f1c42f4911876607740248159055a353c07684bb122124564df891510bd2446155832d031a0d1c01289108f8f1f1c7e986f883bb081c07c80cf22da00940ee8fa72bb20a7430189f729e107766f0962923ce081c07c80cf1f4e5764bd285770ade081c8bf916d20de4eec0ee90c51b1653ec6354e3994fa2d0c59c8b4103f2605271bc0250bdd18fe31f96089a0b31ac64e8ca5193e5b6c653492f81260dac6d28197125e0e4a38ec093042a0dac6d28393032e248428f8d050e3927161138d632da6472c4e24e2f89e610d2716c3bb1d4a103c55d4e27ab1a5bdc2694e2398d6185c6414083804a0e1c041917c9c3f2e3c6168c832472321a707c2ad070e3b026fec57f086515162b6854499935b4c8e580390bd1317e39d89f10a610636142802303192abe1cb838d06de1cfa488ccc918be33247af95690b9e5bbc1d68b2b18ae301c55786a7122137861d98dcb840e2b5a6cdc2951bc10dc604983711c1e43e2484c443121119ce4f38672977f2efc8e88bf49207240c25c4d459b960612195d60d0655324e6328df8952f0d2c8ef91350cd637f24aed3131bf11c863908d451b351c865eb8a9717a516ee012893312ba1c7c59b455ba3ce04fc0ba91cb198a0e84103802505460edc70d824d0b761c7c2be855b126516ee13694fb192509b61d084af2a1212ac55e8c6f0b760234300826d0e420e5270ecd131eb5323e64791349c33345c59083ff1d49385e0778d549c1b3aec1cb4df198de025c4504c9392ba2cda591cb411646324a6f5c3bb1d4a100c68b4de59fc6404c8028f0d020626f26eac38d0556365c6e5c285004525765748a7d168625745a04dc989d63a5a0c6c18d06b11a1e2bf918e832349f41508e852c6506361c6836b031a06441b38f3525b10e961d28cbb02221a1a6dfc6ff1b7e3f3c3244dbf8dfe34b45e5907e9b732aec1dd84091a2d018e15580630bd136d61d982aa9b372a8c2878bf6817b0ab405e468781261a1a6cacd951dd11c769ca905504ee1c7427a4d958502426a667cbcb137d32462e796ee98cb31948db8c4295af2b5c07c4c439662310a632cb231b2a3192591c5d50ba2324256bc0cf05552aee6678fb092bb18944ae49bf9ec6422a48ac91515ae2aec5158b23137d366676d827b1f45)) (q (ReplayFast.packedGroup 6 0x3a2c59d4071ad26324c03840ed8056081c2d385bb165a012496194ad015215d44c380ed065d16ee1d982070b4e0e341cb87170ab600ac1038171235205041ac8781132e308a2d3c3b315ad156e076806489e3050c05e97bc84df077c1cb838d0bd21a3cbea8215128209bc2e644b98dfe5f5434f43cf8bde1fec36c85a10dca2614b048db287734e748d48e15116239545f38617179d0e965e1821916750dd6196802509e10dbe4ac83fa869331044708c808677179c98842a7879e2382136c26d1675021604a8e2f01090a2e9dc833b0662301a092cc0f066a3102027c6f918e23652015c02b01de00ac15680f302ae081c145804e815f0cc4607404f80560ab402784cf09761344079812500f601e44c48d55004a0aac05793b70dbe40ccbc09359185e35346ff873b1e06110c22f88c91a2d02be25d802b009e13440798125055a01ec03c8989015d049610a8023024a252c4a788ff03f24a7c886428b85463f52057cd551a9a00ac1568d55009e058c0b68781055a081c6ea8dff0d220c0c1a48b0a809f00ac15680ef009e055c03d8079015e084c4c488dd05160a8c3c9938925261a5c39a867c851702bc015807b00f203bc10982ad1aaa3534012802b00f217bc02780f3055a03bc6aa80af0b0a2aec266927d23fa5d8c9c68b7926420a2a0eecdc922bd02be057802b040e0ab40ab80ef0546051e6d18146838f0774b5f40af80560ab4077815702da01ec10382ab050a008c46e80af064638ec1d28c8e815f009425d802b02da01ec03c80ef05560a140118989009e13340e893d3038e02ba145cdc922be31c2057c5ef0516573c59d81dd00e1013e015816d02ae134c05780ef2766084c03c88dd009e090c85b85790b8202f425c404fa766084c1039107009e044467d896a815f02bc0f2c023024a253c4a588ff126618944a981f92bdd02be0f280ae841b3d0c12a8aba83cb00ac1568157040e03cc151807b00f203bc4c4871283bb491c5d540af805605b471384bb004a17bc14580ae83a343c445040afad6202ba0e3c02b00f603bc1568d5502c605b49e187f50ae223bc6ea40bd840e237471440af96c2450c595404fac2a441a015c20703ba03b401593e5009e01946c98109054e0dbc02781dd00564f94076820700ca3e640b280bd1c6e1d9a027c0bd005612ec012804f028613348f38e25076600947ad85852625013e0ee802b0116449c9f28215040e013cb698929009202bc15193d7296a18a40e384d106f227dc2ad41c78afe15dc35f81f10f26134a057c02b009e02f425d8025015e13442c2915b1eb502be0ee802b011608540278929009202bc38f9021040e5b4c05e80251c6e1614609824d0da9013e0ee802b0116449c9f280ed10ba071c027834b0546178437494b4809f0774015808b224e03b49f2885d038e081c02793e51b4a3c0c86c85770afe371435f81d0815f02f40ee802b27ca03b425d8207004a02bc0a184cd219e12a48f38e250bc20cb4bae895c83a34f940458cdd041a169a057c1dd0056022c893821501da081c057816f0e3e0742057c1dd0056022c89393e501da21740e380af06960a8c1dc94b50c521a1a057c1dd0056022c89380ed27ca21740e3820709a602bc66e40bd83ba00ac9f280ed040e02f40a9876900ca07947cc963a83cb081c0ee80ed00564f9405e80652306081c0ee802b27ca03b405e8d930212022c02385bb02ca079438e82a683cb0774076820700564f9405e810900ca364c15381e506df460c49741e583ba03b4103802b27ca02f40328d9309a602bc8c18cdc817b0774015808b224e4f9410a80ed040e013c05e816f0e3e0744a7d8e3711b627da0e8c143027e04f49f2808b24fa542425584af06ea0794673857920aa46f49ca9133169a134c3c08534817b0774015808b224e03b49f2885d038e013c0128e2529f6074426684a90bc20dbc3ca80bd01091786045912705460ee4314808486df013c0ee80251c4a53ec0e884a3095200ac045912701da4f9442e836f0b4f270c1b5873b20aa34ec0cb4375811652d498f857707f10dbe02781dd004a3894a7d81d1095200ac045912701da4f9442e820d86d61cec98741d183ba00ac045912701da4f9442e81c7009e009471294fb040e134c0578cdd05460ee4314931f138d071e9f286e30dea368405ec37518f102be98589552bee0f640e3404f83ba00ac9f280ed295a27842b78f0310b900ae012802b09a217bc02740719882303c55a96471909013e0ee80ed0056133410380af02a6011c05e82ad00ca4c2c1b7843913aa04240b284d101be0744a7d85fb005258ec02782a327120de41068ef516e9013e02782ab0476304c983807086df0ab4103819105561e4c1bc820d0a99074605781dd01da0ab4103802b02a6011c4ea810902ca13442668025295a5d442ba855d271200a43a882ab22fa064411d85a71a262cea0e3cc6f07ed02be01584d103ba02bc1b789e1038e53ec2fd871f29f6472c10390d9055a00942f082a327120e1c1bc8e1b09fe2acc1268b4516862ba45a38b1b0eea07422f0d4fb040e436401282ab26b2149e60984f19882388c64196c718ed071e103816f027e0ab426680ed0322542425584af0556071c31c8c6f0afa4e2438f8b4c86df081c05790d9055a00ac26884cd03ba03b404d815910ba0d444ea817b0556) (q (ReplayFast.packedGroup 6 0xe1407782ab050a008c0c28d9f1aaa32ec867801f1be208149e980b1278602bc665806f031e16145908f43024a2842058c6ff015e408c1f0403580c6081c0158095004a00d41f093c3264215c42ba89cb030a03bc6aa8cbb219e00e46df403580c601e4103802b00f602540778035016206144bd8d551976433c39e81152f264fec66580a8816315d42c380230d3e0a14041c389055500d603180ef00f2081c015807b012a00940588173040a04f40a18141006a0dec1668dbe806b05cc0a081430dfe0aac01a8285004617346f895091996020a058c0630056355449f8184812b018c0aa802b040e02541a880ef055635140f7409580c601e4103802b00f605540b680ef076607bc0c2894d0afa15d42fd897907c24fec66540638056025409880b12c92018c4b2826d23ba58a2058c09506a200ac0498dca812b00ac1038095016203b4031c02b238205d4031857d095502c604a802b040e02c4076c12f0256447c8bf9607198d02c6103802b1bc202b404a80a7031a03b204ac02b028e02c496194fb012a0794136c5fb00c502560158147012a0796095911e812b02540158147031b056456841478056081c07c9629019603346f08cc50fca04bc2ba87f529f617ea076c987273a21f2067c2ab069608fa04cc56d13890256015820702ea05c4b148093934a36d2032c36518e9018e015820712d9013e76684e480570ab40158207004a013c04a8285019e008c032807900f61fec81985ef00c605844cd89ab0b9a024c2d086d90dca1a44b0487b681270254067820700ca01ec03c802b050a008c03181610b9a266c4d58093009e00942f78d9705463a8c4ef8e0f0725018e04a804f00ca00ac0678285004600942f787fb09e2081c6e297d7276e01ec03c97fb245202642e682a302e6077c07980630b421b6437285eb2c1207c41508269012e116c1e287332331018e0b981df003e5fec75182a104d20b5418180628133013c0328025012a0a1401181552b025be46548d970719019604a82850046033c027802b040e009407c80270ff617bcb7c95e70dda0bc403281711f0a4fc41dc83a4812b081c04c8095029e03bc0a34095813203cc0278099012a00ac10381730286009403d81e7252a17bcb7b97d720660aac05e837904e63e9a05ed7810ff617bc9db8039079e3a8c64b80a916662f845d48b7d17ca23cc5ec40a999f22f0a04ac04f004a025204cc02b004e013c04c80252df2081cac0855b15ad0266015802502ea0256ac082aa80e3091c7b3404f8056081c038807900f606340278285019e008c2e68095264202a404c96a31335026602780cf040e01c403c807b0056063414280230b9a025499080a905464f0c37f83e10ae2007c0128173028202f47678d41013210ac2278559122902f6015820702e605040ef85710072018a04ac02b031a025413681e5005601c4136814f009e033c103807900f6063414280230b9a283c86f80bd199627a446e82a300560094076975b058a5c52136c04f012a0a8c103807100f2033c03d802b031a0a1401185cd003e00940b9896f028637c49e980f3015e5f5cbe491af0dfe1a44a1c818f0b0a42c449185c51a7a1184217418f850a008c26f80d30d1502be9e98ccb182602bc33a81c704da320c6428c0f18fa3f8c7868bfd0da502be60982d70606149c24881c70872379204ac20700e201e402780cf00f600ac0c68285004617344d58173028605046f893d3199603cc15180950dfe045413740958056081c0b98141004a00d404185452b061782041c1730282007c0c782cd04d2071c55d404f80e201ec01580af085a053c096804f26420f842b685752526245c48c88dd1336022404a809308ba0aac0419378809f10b4057818d0056013c0f2c3010dfd013e057807100560aac1c39181085a03bc4cd80f3025a053c01281e51232237404a853108ba110c027442d815e0634038802b040e05cc4b7813d085a0f849e1857106060b541bc82aa885b01c40578207005606340b98143027a079c03d80790b76332c07982ab07f6411c9e98ba523020e1c2be97a5176e17342e2842d0df236622ddc071015e081c015818d004a16ec37f869105560de470f45bb92de4ec459d8c85181e0ce42dd40af80e201ec10385e700e206340158207004a05cc0f38143028218940c6802b040e05cc0a0814303ce02bc0388079004a332c1fd9047095e15b42bc97a5007212e42a2860d199d02be2f480ae8c4b0f849e1857100720aac8c08dbe8bd301c403d82070bcf03bc4d540af80e20634015820702e605049d885e1167602bc5e145e1ad622cea2e2c531085614d22ddcb3b171e071cbf48c0e831f071c7db418d80e200ac0aa818f031a0d1c1a88db5050a033c65480231b2e074405e8ccb07c215b42b791c71dd637fc15045a79dd60a820c7c02500e206341aa834706a205546da8ca900f601e41428023031e365c0e88ab51906071c6428c0f188231fc6168c7724ce1df46f3839d0d4e1c3c31193a886eb0d44155418d80e236d40c6815519520a140118d9706ae0e320c6c07102aa36d4654807b019e0a8c0c6420f86ae0aaa05ed5350ada4f4ca9a96070aee15e405e86b881db171459d40718056009c10380ed06a22b5c1a38355065a00ac01282fb273a05c4155828500463e149618b2d00e25d6c1ba8ab3041e) (ReplayFast.packedGroup 6 0x228a0f6c1e7095907662d088a881ab18c43c7847308f25c440ec81ed01aa157c4e88601094a508a40cc7152c951f9657b8a37174e24045e947c78096431a3dbd06915e905de03581768f4345bc1434795840225ea3b4c0e72362262a093c4ff08ba049a0cac195211d1d9e018803b1c41018e4c080628ea309f47c5471f946a027c54a471d8b46478a2fecd610bf91c4e015948e8dc7016c03e46b793ee19ec013469780825d22222c2d91f99029e70880a71db90f062229062874707848558c6e84eb2524034419b9d66066c784419183ce0c9c7004061a4fa3a14030819084cf1e4415286968293052419141718f121bf208ac2b5055618cc1504073994230c460a9343193d018e0318bd280df080401583a303121adc03786e300e605c4500817300b20d5c370831300260f043188633220a0372039c6e30d6e01bc015801300e605d455b806f0d6e01cc101817480e71adc1bf86e300de079c08a82012ff6062401581552452277c751807306ee0a841338df680e71adc08a815506f63a8c371802b00260ad48a88072822b0dfc371806f04021adc376817302ea5fec0f385a103120e8c0158013022a0e0cbcd97930d3e1c6c88787fb220a18cc13a46f9851e36d237ac28f0555141e532925714a10dc61b88b730a0e2d421b8c501136d080e1ab831280df04ac097806f06ae05441018a0080df04bc09586b703120e8c100802b00261ba400b871306e201bcb7b86b3252a099c380406f87460624389899b04021adc095812f0dd20dec015801312e2005c1b886f5070604c437c871d13be1194037471d954a549c333866b04ce1bf2389c6b7004d1be637f91af207a2a9237ac2010746062435b812b025e1ba40de808b011e282401346e98056004c3b0892c88eb00ac158429d88e60a7423a46e380560dec36a85e705691b561bd82aa8da755f422d46b786f600ac00983130f1234cc1d3c6df074d1a2e88281848d0f0d5c01596f723de23b402d89cd1c9e199c0c682d28cff077c0f18da28ce70ecc013463f85c22aaa315c2d729a1034e2c4890d01a518a639e8e6c85930b2435b40ed8eae1d3c33e80ec8c4b1de41a0956a8bf71ddc261806d257517a68d797c9207d06ee0dd811a8bcf1e2494643cf83b2079c1e745e183b24a422ebd7750b51173600f800f04d230f205bc02b02be054c05b45c9a1fe0ba456d88308b8b094c17281288b7717bc8f180688b4f0ba44de45878b3a00c417382530449161601782eb04ae12122adc02b2d81084e2d185ec8237057c2ad411780b6084c02080f302c205540b38d590236045c0f745758d6639b22adc02b1ba5156601582ae869b0d34155407d805601f2077c0ef182114c60209559220a03c44e04527837205740a88dc289e30d6468e91472b8513963a7879110e10a2e6198662833b0a2c0ce44df8e6e1cc43308d3e819b03345e044d98026004400c8d5112f5129e1ed83dd0ada27e224cc4a9157911f62bb856f262e1f02225c62b109910be48682b0885b35ec39f442b8b3a0b9c33f822485e71bbc17943cf808605ca1e2c34913a632021dcc1fd21710e960f081890b4d0dc60a7893c869744c49ca93488633009400986e11e3a0f041c7431380560ad2178cc9110310b8e4ab96f081d703ac0f842c5865a091c678844b1ead0aee9a68ce485473a3413e8e9084df40bc80f8441205509b6223906084671684527417b960228740fe8af100d609b457180c50466039c0bd8af30f622bf4442913f2b562fa43838b0284db09b45808a1d03fa01ac581877b2b56522457c93591106218441f8af100d60f9420992ab0b8e2f2c57e97db099e0ad43c683570e0109b658082a522862bca11cc0e7018211e20bdc13b0a6e0e740fe80e70f5e1eac3d888610f422214498817b0a96348423e84ff09b22c148778afe840f111c226420583e20c5450941e585ea432a0c7c2e32a650636008801900f9061602b80dc824b1034092414783ea1dba092c3ff1ce503e62e485d681db0c6411f40eb8c0609d2066cba7179a2f448128b7a81971d2442b40bd8a0a2f8a057cf2905d64232056d50f2af102a684382811db5029e2048ec881272aec20883ba80f70c4c1b881ee80f3129c6e2404f8b5e08e201ac98d1a1e1cfa015c2ad0056013c469807b00f200ac02780a7015a00d401289071a8d01ee027802b035601ec0758d5480f700ac0278079006a029c0568025120e24a203cc02b0126013e01a802b040e009448387fb206617bc0578079276e0614066804f0196266c86781ef19765e0409e922900f60dfc1c2838b05aa0aac18185a10d161b94b04890522fa0aec81b8f89012b2d2c678824705023daa03dc02b015e00d40128907030a01e4066804f0196266c1038cbb24521fec867978114124edc03d85ef2d6e0f3c01c80bd1d460a8c15080a9012a2ccc2959037179d032e015820703ce032c4898172809f00ac0128035120e02bc0c2807b0bde081c0b081552df20d3c70581ef195253b448b863f2a7619ec3b9804e819b00ac0128035120e02bc0c28e16815f009401a89070056081cb1480f920de243c06580af1c4a1f92058c1a9093102be01580cb019a244c94b409591ca0aaa037d20d130a1b9482d4063a4ae2ee201ac06301e6018c0158035035203bc4cd4035812a018c03d80790056081c012803506fe)))) (q (q (ReplayFast.packedGroup 6 0x3c72144c2ad051126de1568da285530ab415449ab855a2af247ec2ad11f91cee156873a934f0ab471549a5855a35524cdc2ad1bd11b7615686dc932f0ab470d498b855a35c24c4c2ad1ad1261e1568c32930b0ab46a74075855a01d24acc2ad12b11a4e156869288db0ab42364581855a160249ac2ad142524961568a0889df0ab42774909855a281a483c2ad13ed2176156885c920b0ab44f948bb855a27b244ec2ad13cd220615689da90ef0ab44ec47ef855a2752330c2ad0cc11d8615689c68eb30ab44e046f3855a433a343c2ad133519ee15689048cdf0ab445d4635855a220202cc2ad00b1184e15686f28bbb0ab433d45bd855a17722a1c2ad0a8514fe156853e82130ab408441f1855a07c20f7c2ad03dd15d614796228a830a5443b4531855a371a089c2ad268e1ac40898d708a3305fc49244d98f1e146493943ed855a1e0c38a890486e7017490343679a165df2171d39f26de528c66842cba31609da14fc51103f24b148b5924e83b70b641728f051dfa100477f41b197ce2f84b6d8bd8817f0a54155406f87da5bdc037878d017e076c4d7867d03620a5494988ed228a4be20edc2090f1a0504b7b91ef0cde0dcc149854083630ab4104878d2dee0d3c4d7867d052a4a4c0ed8612817f0ab403782090f1a0504b7b91ef069e0d9c70181ef0cfa1632037c4d902825bdc8f7834f0d6600ac14f806f0596380c44e8df5017e47642ba40bf8b7a004c39e868f126e06c448680bf2f050a7e15683ed02825bdc8f7834f00560e3c1c687810a56080429881e100be0a7c3ac890713b60634b69429f855a1e043598013135e19f414f873f05c618d450689dc8a630ab43c090f906e657ca26cc2ad07da0504b7b91ef069e1fbc33395610a621b9c26c820919760a4c2a08e030c25150610491ef290a1a1a26cd1ef0cce0fb401584d90dd60d3c359802b00de227458e82b48a630fb41a786b30a625f54b2b89088a630ab41f691ef0fde199cab0802b00261b942a082090a6244ec08691050ec115068f787ef0cce0fb4015854109b30e3c1c682d3290a1cf426c45418d661fbc37296f70b7247bc333802b002616842c4854105691fbe1f6834f0d6615d43f78d030dfa1e04484457587da0d3c3598575158a242644e806f071d1fbeb7b83ed028247bc1a786b300561bc43f7810d120e22b414a82ae920f0ab47208a028fdf1bc41f696f70a62476415683ed23de1acc01589af06d20e3c1c689db0e76136610084d88a635bdc2dc814123de0d3c10489cd0b1a0a541b989ae87db0ab40a096f723de00ac1f682f526c250742988fa6893b102cbe743ed855a47bc17b86b30fde566424e81412dee0d3c0158013056a1e240b8894308da24d48fc8ad9055612ec1c98daf0b1a49f49ac8c95036e41b49db83ed12110dc6483837116d914b6268852c92f7310c5988b248d6f0ab435b4975855a056c3b0496d855a0ecc17d86f912da0574a6480b11b4a32ea4b6c2ad05f60ecc18c8312915b0ab432788ac819757bc2e780ca92c74c84aae443b855a14c2022c0450ab509b613690650876421a2d8c57f128e342a1f6c7890bc61794015910512c605042a48d5f07da116a1f7d35905550a769ac97a505390366318935901b10fb62f28e3482771144ba440ed849616c402a803f0b2e0ef496b80c912823aac415860b04fa1e64864888d07da0fbc777881125ce0ccc15e813b20d65452075c2ad1a560a3400b80ed01d525961568e8892bb1c0c63c4915855a24523f8c02b0fe11efe156828d1c7e0aac1da83b70cfe184a350c02b0f7e1a8451747bf854a5dd426684bb2d6e272c01587bf158e32e45ac8c77197e313453081f50d4a18962ea86248f7f0ab410592d10a325dd4266878f271a272c9ac854d00c2465c1b588b08d43082c968851909fe4e344e58a8f17422e545cc8b8f15da05fc318806d2dfe1efc3e1886f0f6249e469a86a092b70ecc7594923924610824aac8eb0faa22d417286cb0e4e1a024a9c7d5116a52824a7d3bb0ae24f424a6c59d0b170bac2c5494b8b32268a41bc44f106d25062c892f08ccb19949e8493d8b7245ea499c9050e0124c62519438925f0bd4ab0492d8822256a493c4a3124d24a627183d8924f412400f975e924713542494251881e0944bdc4921a0aa246685b82ab022a2284ad4491780565b047f689c0922b35648894911805643b21e8c3bf07a1243e6be8f2a920f2bbc4d34815968e2c6c59c881514f923feb0983a091e715e4acc824291df011437148e588aa551a41bd009106e003c0088cb691bb014c9cd43f18f9e1f543cc88b507e2159c47148a3986e2aea0f1c8a303c5234e17b94689147418c21e902d2ea2228a2c5c03b1a6e4f542c587d691530c145a948a3a0c61104842487d8202196c9f747bb805602ea299c2eb0b2a19641af8853116614ca1e0c7d700760bac3dd41e387823b72089c1e30225034e01080d28cff078433f411b855a046a293c2ad0a4d06ee15681ba90c31644ad0475d84122a5a3aac2ad0ea90dce3ae837283db075c0f648198f0a20622c6c05f2b3d0a6602f82988363009400982271ac61e0c78f41a7808e02d40d882ad034d15962c6856486db0db47a6484d9b6238f2342c7390d090e861d08e948227075408943738cde0dca37dc2ad1b8515f61568f128abf15f437d44ad888e) (q (ReplayFast.packedGroup 6 0x33e3c7951300e60a7c26889cb019e04963189805232e11e49d28c44819f0a7c92084d10f1e0e1434d82a52a260acc26689cb040200ac009837b030e193c0678125031206344b1848f1235062614f82b3054a1e3c1c2820124821344266951306f6061c06781250c9e272c0398db500d233146b7889d049a2c643db40cf8c5e03dc06789c4830f0a9432993a51a161c8c0f88d010d7e23b49498125805623b4345875c81871b2c2ec88fa80e70a7c26692410402049428e8553018601cc45889a70c725d3c14f89cb0402133409285532482147493e80c319ce156209fcf2d16de5c2a039c29f024a133493e851d1396080492085530186339c15984d1005607840c489d500ba01cca6d89f308de15bc47689eb287901ce15981df04020a7c0928553099a490428e818913aa01740b7832d139600341ee927d0186339c0d681e12eca457c23a88ed070a01ca061c0c307ea1d840c49198824b0a7c26689cb040204fc09289932ffa0f741ed81e1030e062c006856f086a31ba09fc2b3053e13344e58201005604fc0ab805d27f64f4c2bb83a3038202e602080b8824b4c949c4829f13960cb41a788df02490d3e100834f035601d21a7c29f099a272c1fb83fb0aee0e8c14f84cd07ee05641009325271200ac65a81ee824b1334268802b024904fe100855d0e9a0acc14f84cd139605bc66291cb027e12aca8395090aee15e4637807909f24532159c1a9037a00ac14f812b025e286446a9389264a0aca186c98f19fa3ce461096a0857b2f3c5f58be317b223645dd42b98bba4e9214fc02b2eea202a10fcdd10575049664f8c6b188e329c6528a5f09820bc2065ce690196102c09240cb8196101c2028e6a81970ae480d40c380ea0fda00ac015005628bc065832d06ae2e1c0fd83ab053e2e3c0158a2f002a032c576806d06aa2df41a78b8106ae2e1c1968961104a221c3d988f7172a0f240618b9d0f120f1cbba8b9b236e1dfc25e8b9702262a3c49d97b3172642d45cc40c3904622ac41088010fc201b42e9877d0c8e497c325825b0b32073406187490bea087c18688f9057a08aa1e4cb8f005628bc00a80cb06ae2e1c57688250f6623dc5ca8823115618743188b9d0ba63c8a14fc01501960d5c5c3832d097613448db8b9a81970054576829f097613445cd80cb170e46dc19a806f1701032e0158a2f002a0a7c2688b9b09760f245c18625070a0e1c54780cb17410f260158a2f06f60df45478ba1013e21441e4462595c62bb214fc01505561e345768b8f0056009c157843b220a0a7c37f870127865f6c665429f802a1c1c5c793b72f02386410c827106f22df211cc7fb0d5a05c2065c09f053d00560158a2f01962e540638b8f173e00545cd802b145e07f42fd8aec802b2e7c00a84cd172e1a9411c8b87005628bc5c784bb0c4908e60158a2f04722e849208a8f03ea00542668b970976032c5ca80c7171e2e7cae08b930142039457687af00da175491f4239802a13345cb84bb171e00ac51780cb172a2e7c11c8b9315da01b42ea80a324761ed4071462595da187e0fd862484732e7c3b6802b145e032c5ca80c713962a3c11c897f170d08e64e58a8f002a13345cb802b145e032c5ca80c7171e2e7c3c996db173a13649398b9909fe027c0bf8cfe802b2e7c0658b8f00564604bba8b8715b60052065cb9f171e032c25d84c317365dd401582b3173e2e3c06584bb098646045cd40cb971e2e7c4b0802b145e1a845cd877703fa4dfc4418885107e1ec44558239173a173c4138aed00da579464686d10196038c20a8595067e23445be882b070e187c33b8ba0904f00ac4138a2e847318c43508b9b171e00ac5178b9f0eee4dfc44287b103fa2bb4036884107ca08e2413c77726fe222c4138b872d7a2bb2350cb9f08c62b845ce82ab15da1a84571c21916f91a869c484ff005628bc1c2838706f22a3c5d08b8303ea027c3b692a10c321a845c94ae18056442256dc34115d901ce0398bce95b3261c4cd4ad797ce39c466c4ad18c2a48ca234ca6b14ca29442348a1a95972a0c5b08b2b08d22d9a19dc33b0f062592561c6ed0b4617b42f7862f0b6a1e0c55ec73303e12abe1b2820495572dc439f4aa585020a8a4c7c98f1e5a0b7c7e6498f85c2263a00acb87173a2e5400a8a2e952f172c018941a94ff281c9a64a2b9b1e42f469186cb1f0d242e515890a94c35ac452cc24704aa3da2527c24704aa3dda515c24704aa3a7248bc08701122692156c2ad122d24ce156893294270ab46ab4a0f855a4592374c2ad0dd117f615685fc941b0ab46ac40b7855a02da504c2ad1891281e1568aca89bf0ab426f4499855a1262077c2ad01dd17a615685e886330ab418c4117855a045a145c2ad05150aee15682ba840b0ab4102436f855a0dba03dc2ad00f5280e15690a081630ab4058432f855a0cba032c2ad00c901e6156807893f30ab460149f7855a3a4a4f9c2ad1b0d27c61568b1693db0ab46a549e9855a30fa4f3c2ad16e927861568a588d730ab435c49dd855a2d524edc2ad16152136156884c93b30ab4501454d855a1532342c2ad0d0902e615680b883db0ab40f649d5855a42624e9c2ad21f122c615688b092570ab449541d9855a07624e8c2ad22e11806156860082230ab408841b7855a06da4e6c2ad2075271e156906c93870ab46d749c1855a) (ReplayFast.packedGroup 6 0x11fe50c89a500990e3605f842f05ee199c23f947f05a60e34008801900fa23b223fc37d0e721a14851442f805610ba23ac3651f4d10be17b93dd06ca09d47d342cf8cce0bdc34e40dd84ea0bdc39e8667042e169421782d3059e6004008801f0d3a433406e845c885f10bc00892ce8337066c7fd442f8cce0bdc16885a50e721ccc10b842f103e194c4d78964885f199c1be85a5042e10bc39e866705ee0b442d287390e66085c4d7847d1c1109d623a837d056a02fc23a8d5d28ca0df439c87332146199c17b82d106ca085c2d0864f0cde27e418e8e4d249a09d223ac66705ee02fc6ae82d28483168433d85ea840b19f412040dd8e721ccc4d7893720b102fe333821704e60e24399838b0e721cf41c1980105a60b3c00f8019028a02fc23a8d51138e114406e82b3040a0c7424096d508fd121e83c8fff1e5640bc2e28e80890310ec034447f88fa10da14bc667042e53dca8285a5123902fe333838b07060b4c1678019003e1ce43998389017e52c418a82050576045406ec29701ba32c205fc66707160e0c16782d3028a0e2423f82b3017e0ca223fc3830cce0e2c169801f059e051423a89c704e2354439e82171c9a169422b4271851e09c223ac38328fe199c1c5873d05a6004400c82170f29037631880dc88630c742e08243003222ea1f5c02b19d509ce344868f07d609ca20ec0250026207a139c3890e6609cc159440180ea5efa139c7810d2209cc03b831287fb03cc01343c980260f221f5c08307d30a14011890c87a70a44b0943c9903e0ac21d1c151029e054c01340038006224a1a7c0030be10cee00190d485f3000c3e441d38006074a15bc00311290ace39c8abc84e7150c4b241cf930e090a0e0c5550a6905ee0bd8af4820f25fc0e582b681ab271c1c940058b4219842c4400381aa377c00281c104c2000a002c0051b8209cc06a83fd039e377c6f38d9d020e36b417c8ddb0566107217cc0d51bbe000c33289311aa603eca0441cf839e09cc06a8ddf1bce095c20782f91aa60acc6ed84a30922362416f94b685f303540b28dde84e709cc68342b3ae62230a06ac2731a0e073c20680d484e707041b983fc839f041c6d641c1800a370206ac53b0a6e21a48054005800a041c6d68ddf1bda165c1a74005820e00141fe80031b5a376c06a856f0b4237b46f3840104e620ec3cc88491056070496b8dcd088e4ffc6f140d581aa341c1d1883b10920acc0838dad07fa00ac6f681c105f103561598003000a376c0838dad07ca0ff429c85370066100c0e7879910560cec6f386eb27ea37b42cb8a0507a63734223808d1bc61cc439b84e310ee322c06a84308677041c6d681cf107a1ea42018033290d0ace0838dad0676341c0198403039e1e6441582b286770e8c3cc882b1076212400180051bb6041c6d683fd067610046f386eb02c64fd46a987251bda0f240e08de308a637321d1c1071b5a000c1d18273090d0cee21c810725ae36b217cc6971b990ace21c83d30b2e37b2083c0030b4a52b41fe400587fa001402492cf000500166d6853d0a7214ec08383ff0566120423f800508e90ace29e853b10aa216441c883107d20fac2b094cc820f041c415879910a65cbc1594107800614e429d833b2e5e041c240847f000a158c32a83d50802100c6ef848f19de33dc68882f93015123e0b18d528677215441c833b0567377c13983a300060acc6f3951b02c6350a19dcddf0676215441c83a30006121e6b2951b1bcd11d6003856313c60faa238c4cd0f1510f633d85ec87fb0ff469841078cbe041c24343c98a7214dc01e8597088e20ba19dc401067613221a7c53d0a7614dc1ff84c510ce21ac3cc8831069d000e23883fd1a62000cba88dac800711c46f98ded0b2a0ff46988539007e000c6ed843d07ae20ac42381c11b9a114c1e4443d8006376c21c843d1b9a24a413e8d74800700fc29c97452e72000c21c85331b9a50146a944719be637b46f184711b5a111cba388791062314a238cde31bda37cc1fe8d3100920f7421c845110ea373220ecd53080b06e408d43fd850237b21e4c4e319410e8e29e853b2b390d3ea6683ea8447166c11191a7105a159c44c433ba22e5002159c1cf1a0d09ce2009400839f14f429d805308060faa0e0c43d083906b60159104831309cc47f89050aee15fc0a08f40830f150c19d869a827f058c2dd412587f611c437940cf9a660c4a05cc1e3211501ce14f813f1396055c100802b01720a7c09f89cb264201cc26892410312061c09289cb053e04fc990818922e6033c26881c683130a7c067969a827f033c14f84d10bde033c03982b3053e13344e5802b027e14740c592632bc24e243a6965909f202346a882b1237a4d646fe413f853e133410080cf056604fc44e8713198904fe14f924109a204fc34d8187870a033c189413f9396490414f84d1099a0acc03980cf0312061c0cc802b156604fc1c282b4827f2a2cb85813f212a132c8224189830e0f746b78011091e2acc83c4187a9f6061ca3883dc830f53ec6b78b18824b1a6c635970129f1033e06783fd053e4c940678125030e055c0db4187853e13449d289cb27e200ac0c3811500d2056442e8a011dd5061e2dc97ab036d0496a8989cb053e134403993250f1e049492093f1019e00ac0c3828f0312073c0df8dea831326e47d341878556))) (q (ReplayFast.packedGroup 6 0x13446a484e922be14b44d888c92099015e2f185e50056004c02b86e10cde1c64b5b8355031a22b42368ab71a2a05541ab86ed003644149db87890722016418f915f0c1a018a02cc46109d20f1c0db40579f4e00ac03785e51a2a06343c4805715aa5adc00d93b70bc6004c0ec85d903d625f4bed8605191211cc8af8cf917822f345e98bd1146e213c5d340578bca3454015806f003605cc2f0818d0bc61e2400985b100ae07641b688bb0605015e01596b70bca34540379229003606349db85e30f12004c08a82a106f256e41c28387050e049c8af845b099214d455880710335006e0b08163003600ac0c68043096a1794009878903d601f402d805706f209aa02bc15b008601f402c8057054a19fc7d340578056010cb60816102c6006c11c818d029e5bac0ad84b5237a4414098807d00b24edc02d805707260b5c0b8872523ae0e040cb84eb0a52457c04a401b808601f4015815b00b217942f187890db214642bf89d113863bc4504801a8a33178c3c480130973193c002405780ae12d6015818d008601f4504813480af00ac0c6910502c2010c03e815b00b212d402d805702c6004c09889470c0a10a40cb8379022912d69db845a86bb11141ae44b3807e00dc75f44afaef611e223bc56d0af21abc25c44698b4a199c20e43c5948211dc25e8a3c841b3a9455d8d17041a16b44a04061804a10ec03083c50ce6009401382fd21461e0c3c4869a878b494c376802680c300943d6972b0276023495f809b00c21dac3c887830f1219445968c871902296c6428c4103fa42cc4c8882518d6221c3d9930118ee108c63f85030a325aac55a978b2d250186012813b082e026c0308b2d1ab6465c52d8c8518ee155465783b31881018601287ad027612ccb9584170136193c01383b31b6a11a403091d707890186ba68db50766023415d82a100c2246418b84b5138e35742774469a6b210fc63b8a5b0aaa31021e2c027065a1eb4ba684af138e51948a7842305c611a456583c500da39f2259c025011a354405d899921c606ac0da864f004e36d42598757123e0ae488a84330c424082259cdb50bfa0aec27784331d0a12cc9ac45f5909a54422f8c45528ca01a49458dfa8bb307c48d781d90df903c600b800d01e203ccaac80588b9b004448445c592a634da25bc7f321920c1c12790db000e013a074c14301d212da17bc2f70cce02fc34f45c188220e321b3c6eb24960d9cbe583ed0bdd16562db84a3279e0fd400c91bd0ae219b4685977b120d162e37b871c8b131bac9f8924b0b6e16d468c938d0915159e2db84aa84471b2c11145639d0a56a22b0c01f0b9a0b4a2afccb3157d1576306830317d1049e27f8bed024d155e00c86628aab07ec06389772755154e483843c85472a94151827b1df11516a098d3685db13d4a8882ec8a7b280c4e9436983e20da444044a796960feebec8b6087bb0fec1ee8d6f20f10fee25184a687bb4b0c6b783db0ada0f7400683fb09460a0476b453b89aa4532222c2e7088904ee024813a81ab1c6c06a45398b2a1a0434187270cb241d229bcd5d21da30f2239d77b08e50e661ce839907362fea299c92b048513e60fe87688997091c7a38f571de619147b644c988b6457c55f44c581e610ea260c02b2201123e01385a10dd616ea0a2c36526be022c77d857f04e20b4cab089d3002205144c288e8890333149de806888fb196c01f89e4847f08fc4cb956719350a1e36c89c300090386062822926fa201440187b30fda038413d828688df16bc061445f928a241a186caf329222c020b9c1d51e6504f6b409012812f437c0308097057641541b586208073110c02d820907a605cc91491c7027a15e401c83872b7234643c685e880730824221817303ce0f4c8a091c70af217042b69229054a01ac113803909721514186856d0af212e42a28cfd17d22ddc5d48be715f60ce4765444380b610be021807c880f04c41bd855e861b12ec1e993b1238e15e41499229041245041d9820909760f4c0b9813d2b72192401c830c87a708240a094d6871b163c12b858a86bf21fc442880f0f62218c1b140e98056004c0a19167235a05cc02e910501d10d2e70884071d910c862cc8d370e4e1f4a07ac0f50d3212f42618cac863f07c438c8600852f318c36b42759a823e9a136c03b04d909be93984d284db34dc3eb91a10f9e214c175848506be142c87e41a784da09ba0afc32103dd017e0a9815f0fde004c08d81a700be244a10bc6eb0d0a0d9a08cc59b07ad03761e98881003e09c408840cb81164d3a05fc733017e10bc39c89af071a199c3478217103e243415596092cad02fe1c682f70e7a1ce43338217017e4f741c180cb08fa00ac13a829681970bdc333869d05ee02fc9ee866705a2007c1b2873d069615bc2d085a5019600ac13a40cb9d4a2aec90b840b088502fe1c6866705ee558439e87390232032c1598315063e0b3c06e80bf04ea117c2ab85a888bf15bc14bcb2106ca51748ff83b513a5037607780268197046417b866700561a7406e8275071a199c17b95610e7a1ce439985a1092243bc065836506fa11bc15a40cb8cce0b4c00f8019031a0a5c1b780cb0887117c2218c6a88df175c590411980561af4159838d267e0bdc87d91470e7a199c08c84930c9a11bc39987392e1a2564ad495b318ba04521c6c02b0719) (q (ReplayFast.packedGroup 6 0x30ac2da85b3056504e604582ba826300ac0ea81df0df6472a097c1db06a5039e015815d02a21bea04ec1bf0f81025643287b3093e07340e280e480070dfc0978347065a01cc015809500061de404e83ad104223048db8a291496175445e409d800602540978347065a46dc039809d0d4e187c5b0409d83f6510c40e880f104a1ecc8db8bff162601b430f872901c61d149384003812a04bc1a38351065a00ac001809d160e01b4523409d805601cc353809d1442294c2ea877710ae54f40e288bf0ffa0924187409d80da2caa001c095025e0d1c1a8832d00e604c45978c090baa1a9c001825b0fc623140c34003812a0d440398347026230243538b2f0baa309c097832d000606a409c400380e604c41a8834718122cbc4da8c270056294c00180e7011e089c09781c3044e0cb404a85d5043604bc10e86a706a201cc0e485f30456060404e41c9805609dc775910510ba39720e1c35500564e9413b8eeb220a21745b540e780e604c41a8834718122cbc1148b89012a1754613802b14a604bc1aa832d0402195416080e7141e070c9d28277220a39420e1cfd102da394a073c0db01cd000e039813106a20d1c6048b2f04522e24113832d0056294c04a821b043a309c742800301cf039c62741a98ffa22fc0c340e7818e0b0438581a90386039c0e287fe83871eac4078360835307240e19515277e464a001c07302620d44113834718122cbc1148b891d0a313c04a86a70baa26d46138399025e0cb40d4818104561c34313838b18c6000a0d4c07306a204c459783471812309c01580950baa04bc3538a53065a027604e818787160a5a04ec8c71182206c3d9841301c6027422c870d041904c604a812f068e0d44196802b0eee04c45108a4d148e23d42ea86a72a7a215c46388bf038a070c40d87fd101e5454187841502720b042cf803f046200ac1c592d314ad04c63bb852d291204c44808b7f03a23012098cae703a22ca204ac12f068e0d541a8807300562d940988a5500da061c5b28c6114aa30a404a81ff23260744628418780e631840158a550f6222149bf838b0c4902565c58c0b0772031412f809482632d94196813100da46dc537413196ca0cb48db822114dd04be1a3835506a20cb4097815506fe04c40c384c318760d441aa84bb18b602c41a38201228200ac1aa8a69065a485440e880f104a1ecc47084ff06aa00ac058806b06a211ec071809b2bc20e2c1ba80c1056a0454319825d03524a749ad418780d600ac1bf8073030e2d945378c61044307ec1d588250f6623dc4148cc303a22e8a0c3c073030e315a106c7af102649bc0714139857e04e4a8a4187840201ac015837f00e629941c58186835303040e591790541061e3bc81fb0e521f2ca2180c103960314412881d03de1ecc407818b01c609ec0c38b8503a230d20c3c363253a1c24671413180e616a2097c4bb016201cc100939d0b5104ae6578b64816304ac09783a30162280446a86d48163101c05883a3026204ac0978201005606a40f788d5071e08f415781870eb251d40344187830e0e8c100812b025e06a40f788d5120a04c40dc8407071e00ac15784c9016208f431c9341088a08345f48afb06722ea2106c02b12861d6424041878262101c1c783a3040204ac09781a903de235448281b9099202c411e8639030e08841068c2116c908863af8757037a0e8c100812b025e06a40f788d5120a04c40dc8d99080e0e3c1db80b100e6260431885f52b110836199833f161d061e3af8757037a0e8c100812b025e06a40f788d5120a04c40dc8d99080e0e3c1db802b055e1324058823d0c724d04009897100e61c1c20089e12a222604360875f0eae0864222822107f61b6c0c392cf1c32083231cd345226908ee11d9134880f0e8c095812f04020e2415588d5035207ba058c3b3025604bc15588d5016108f60d48131040208f420389f68c6304ac097813100e6080427f89811a36062c99a86e883ff07fc0fe8a548c4b1dfc63346218f062572300d0551f4e13144b38e9b00c117fe3b185690f3912de16e84b680bf00ac02f44318e9e10c224ec25509390946019825089331abc49942718eae1262042c9c30109066e007819a811f023c13845fd8b4a578a2ecc1d50cfd01e60f3807883db19a40f6403d807a46322ebc0131c6516c625d85d689bf168426f44998e9e1262216c781085915564f48530816f011c05b40b182ba02c203cc1d700f108be1638322833f2b5418e8368827b04f40cf822e8a5b44fc86183b885b73cb47e682db131d14a600d91e28a330954a0588ea84df1e0c13744eba7f649f403444c987663d0a11fc3b31d6d06960d2823e896b027c51b40a5814a157a239c09f24aa0f6e9179300878f07f4947420b83f2144430a8ad10e8e486a04cc20b280602641ed43a78f223d221c8cd130e3a456a1b6cb5116ae0dc42889511157d0c9ea8b8026863f347c35f426ba52e045211cc08b2c4907ae2d1878f0c9e154a0ecd1032699066e00f808b187905c6b738068824f16742cc908e812b1e843d540718bfe180c2ee40638eae380c19382f513b10166009818d220a25d202bd62313b9006e3c4802b031a015c26785e51a2a004c1d385e327f61bdc26886eb0976006c88293b700b20364b7b88bb1f9e0c0c0bd84cb1f1101662f185e50dbe19bc38c846d099e) (ReplayFast.packedGroup 6 0xde461c817d0341068e60f8347058633641f58cdb0eda0acc567802b14ce316494388250f8a0ccc14b8d910346072c08e9289061e01ac28d429785662b3c015829686670acc5678c59250e20943d98b630056299c28885130a16334c0608ccd265e320c47b8cbc85870b0c62c8333070e336a199d6b7061f0acc567802b14ce0bc68aa8cd285670acc16442db93523162164cc59058700ac4d441a18056299c0fa81a10f861ec40718c8300da2d8a160c38717ce08645b142bf805627ba159cb63070a08645f34297813e299a13dc0b1238109ce3a087470c9509be46f80c084bf423483b826d210908de05881e4845302c43e341858946061210dcda71dc108168168f57046e399a073c0b101cd077e02e836e82274d646da40e18ca212e2062c09d13dd007e44094b1003e4d3408a409d80260314139878108da178c2f286df0dc2027400d8026818b5d54319808281832d2c6358113004a297c03680e1065a0304623805719460a9400a83b90f6222143d5916f03fa03142fd8ca70e0e01bc64f8c15097a08a49bf87431195044e070832d18d62d2c65285d30226328c0158a5f055e01b40fe8205193a4d641f2884125ba329c25d806f004e42dc0f68a60822731ac5a58ca50182311c015807314be2afc27b81f525ea02b41c38219179d03860608c4707662d2c635802b14be01b40708ca50ba63ff40f68e5a81c32d2c635802b14be01b40608c47054a015c00a8ca3018a07f42fd8ca70e0e01bc07040c183be2d2c635802b14be01b40608ca70ef24b84b64821b194503060ef83a9055600ac15a8633169631ac52f806d22025adc651877f236e11ecb6484bd01822afc0898c9e83bf2d2c12f81de81c3327c0708c1484cf02c47f5425f866a01bc60a425da6b249f4238931b0bdd001600286e524a5096e8f190d30f120b2420e89ae824b025476d407580ea049211ed1270ca508c63df8b2084571ef409142218ea2405210ec0f30195086e0398abe83db07b4b5b85ee83db26ec0f6420d81f643da0f6d51703da457c46f820d00565e0481985ef220a547c9a3420d83da00aca8b915f206644148bb843283db17bc0f6855b005601ac2e38ca31696329452f8205193a4d6494a80152dee1f9c60a4205818e188c27c41ed801e01042f781ed0de21b7c15d8fa683db07b4021820d1e2a2f3c10285ef041a277c75180430ff600440159101135e56e415a420d840a010c2f085ef001e00ac2d086e50db21cacb0482bb2279081619681ed808200acb598f8883d733541a08b6083bf2d2c1a08ca683bb29a45288341144d075632784650d6d05a60ed8da882af188c3bd846a819b077401582b5019a07741f740cda9f6332c015816903b603343ac89a50aea3e9a066d4fb199605b4ae781631e320b940ab81db097607ac0ea81df0ee65d5467085e70a9203320efc1eb29f6332c25d81db03ba05b4ae781d502ae077c2a486530f1e07b41d341fb851a3e9a0f5d4fb0056076c882845b1c8618147d341df83aa305a0eecccb29f6058c78c81df03b62e340f581fb03ba07fe1408ebe83bb076c2598b8d03ba59fc3e8879b03fe173c4308fbe83ff076c85e41dd83ba573c0ed81ec83f70774ae781db16ca07b612a90bc83d7076c0ee95cf09664c1c5c683a90d820e7c52c82550f7e3d8a0efc1dd05ca573a0eecccb02da53ea0edc4c529f507560ee88de839b55c406c41c9941a4d3a0e2c0b12f1106a60d4908e838703a45b441a9850235ca0d2c56d0b190626058815b029e010c01587ef0169061e37f8b64830b0fd41fb85792e75060653294d9143504ce08680b1026902962af80a509690286b10853e81330ed41584097931e0b9c16d4063812e4d6202bc2a500ae02648c084d100c502668c080572e520844152802502ae44142628185136e3e9a031c4c5274a23f47d3405780e619cc02b80992b821364050821100c60de449582668133015c152802501760264096c06902431efc7d3409981324fc412640578ce6134410882a500ae0e1c1bc8189024223b408d8133025a0bd46f791df0d76456447889e723561364a018deb102a2ba2090c211054a19cc268805706f206241c380250242289405d818114f23aa20c0ca27002a2d9c58f900d169504861088673099a134402b838706f20a940c480250f2613649c4854d13da17c40348b3b1b7207ac9d28d0b0e45015e339806300d2134402b93f10b4606040f595c103b204840ca405784220a94339806300d2015c476816f026e133401297290976061c0d28a1f16222c345848ae503ea027c06383e70f564b6a0d2cb3b002a2d748128b58830f28545398a8514fa29dc2258a8080af009419793bd2e52015a031c211054a1e4c0d288ed0282451497c806304090286034824d2dce168c0f581d91f71025604a80a107120254050924116c214045af924116c200ac51390bb03161c54595877f056a0aac3c18633014607c40f693ab018208040f740a1814202541fd802b09fe4c9415a40a1af2e0fea04ac0951506144c5b34095830e2d8427f8785248a06a42848b5f2e3613fc0d485090386289c59d8b2b16c60284a298b65038e5d6426684bb16ba0bc43528337067a2bec1c08b1f02fa499c9288825103a1d1c04a880f05860d820e1d75928a6133413741a9830e4c345434187887212fa0c0c6eb2496))))) (q (q (q (ReplayFast.packedGroup 6 0x23347d340e18f061c5c38183810f7e0ddc18e8557033d027604e836b1f4d02769d28eeb1f4d01d602685b9004a02749d2858d07062334bd889c71f4d013603a83b3009a009403a816d006a193c009845f274a1e0c155819b012204fc6ae80bb2c4a03844c6890909a6053c25486210105053e68e835907024d7cac5413f804a00d4026864f0026117c9d2807501220e0c001935f010613c4269413183022a22070c0250026117c9d287830b42038426f8261087a0fb422b93591a1d0246920938d017501d601a8025087605c401a404d8c9e00d403a81710f0601340f88075006a00941d988db0a4e09aa026c04d00ea00d401285b523ae26840df806100d210fc6da946521be453a041c5b7004a0aac2b18114809b01d401a804d274a009400980e10b6e5b9c21f4075806a009421d404d806a009403a843b009901d62f28d14809b009400989450d6d00d601280130c9e00d44a2801b0d6d00d63278091006a009400981310f064e94026856d0b4601a4882818d010604fcbba817b02d642ec38a81f10e7e13fc0a781731b0601d4219414f831a053c4ff417b806a01343278025002604c404893a50ada168c0418069031a44143c184930e2a1cfca8f8218827f00d402685a30c9e0094009813101224e942b6808304de00d402685a300d200949d29105027e0e0413b8fa6827f193c39d8035009a168c0348025002604c404893a50ada020c882813f103205ae21a8218827f00d402685a300d2058c3278025002604c404893a50ada020c2e38fcf0d4600945f4813f2d5a28dcb228bd2827f01a4012818d027e11d4169413f8976477c265817a81070094034818d220a1e0c21c938d131a118422d84ff0e76124c21b96c5008601d425d84d31c4e125c76782d1012e05ec265848280eb05cc2f084792fd601d476782d1076a025c0ce8f1b20ad013601a8783087a1cd409f8461276e009c01a8783087a04fc39a846108ba1c5c82a93b7271a1c543ab864f0f0612041508083009904fe3c1843d0e6a1d5c3278091006a0094009813102d64fc403488df027e0634939913523ea3b3c7e787e50ab905ae193826e81231e0c2d0809102b3009400989450a8501369d280250026134c0a1804d0b46489c90985cd12050136012806908b644140c684e9032e13bcbb689a50b6e5d3201ac04d006a05640f9864f004a004c4e087830e6a10f42d1823f02d643ec06094c922be0e04300423f8c9e009400989c10f061cd421e85a309c608668af80c083e7193c012801313821e0c01a804d02b21cd421e85a30e7605ac35e94c92eea5dc20b5c5b11bba03020acd3f104dd013601a93f103e600940b580350c9e004c4e0804d10324e94060915f29b6311442e404d83e60594012816d0c9e004c4e0873b009a1cd41d9816b006a08641c5838105de0aac29784d302b20d1c25484a503a213f48708b5a8433193c012801313821cec0b283b309fe05b425d832d29921af418a860d1f6a0c346c083c483e700d4137416b8c9e009400989c10f061684048c733087900d632780350121044e8a38870806b009400989c10f06168c21e87150eae489c9db938d0262484c9de800f002224242458ac30e76117401a9297203102463278025002627043c1846108b614ac28f8091084e044c0c6816d121205acbbb85b11a5105ae01283b302ce05b40c685b72f0201d4b4c897882274e34230845b004a193c00989c10a3e0244213873d022605ac27f83b30c9e009400989c10b6e5d349d2832d0f06171c08a82771e060aec4b6838106ca01d435183591c2a07ccae18be9078a3c6cb1e9645177905ae3278025002627042db974d09a6159c1f984a9076605940b58703009a0cac4904091a74a10dcbee8017012244148a7885d087d07964ab9252838f33b439d41a38d7a49f20a7d1050bae053c021815b03ca01741568323063d04c62bc857f0ae226246854125856a034eb5b835701a60e2405881a1002604945b38b61144e498428184ff094e2d7caf080b3015613140f4412581a60e240588385034208645f58a3b17ca2f0c30a926103fa4bd427f898101365782069c1a101a608243c68a1b055e2a0c092838704322a6a092cacd0ef601bc553839d15a6185493084ff1e760b8c0928395155a12543848ac90d520d3c30e8623158e036c2118531111e33cc9a684f4824b1934934841709ba2b1a069c2af2d6e068c0cc81a101a6335c84e8b6714d607e49578f3b05c649b46608ab9190d034e1ab80d3099e01bcb5b837d070e066410481a103a208fc09281c71ffe0a044ad84c50262344c145915a824b303c60e8c19024a292211fcb61144e2d7459d924916b1071e1988a3b17ca2f645e1812583ea1dec55c40d3ad6e06641ab878d004e00e40e380d3018202ec27b81ed121604920e3c37d070e5adc03783570f1a068427f873d1d4624d41ae8a3b255e2f92069c027047e1ccc344868f038e1264069934e847f475c37e41c7804e1a3c1f0846083475adc0d181a104162d820d1c1a1034629940fa8615013e4bd464041a3841606860d082c1059106861598acf0056299c66d82f12d6e068456b869b0bde071c84641a180560b6c1618cd916c6068419c82b3159e00ac5338351013e320c2f781c700da397c262823e83430fac66d802b14ce0acc56781a3013e0c3cbcb82b3159e) (ReplayFast.packedGroup 6 0x35bc2fb844f20bd00de83983c30cb641f4393830b1392121482f88b3006e214c4468ed90f9a17cc228853a81130bec025813280030144025823700a24ef400084051ff219d47b28caf1f8e0734404944a800319d402880f5277a0004114835d01123f247a38fb31d623f142c786cb0b5e00dc1e186590856030c11287cf111a18247e540899f1219d49de808904520b7411986cb17d2606c10c8e99006e053a119cf691dba41dc1838bae84330b746db400180a203d416b93bd0432000401b8eb31d323ac476e830721a21f7402742198432089e75882811f95086616b859d044a1f3c9de81cd05ae4ef47c4814f8b3a08943e787f32192053c7b4830713ea204483b894f209d053e2ce82250f9e12dc0a741cda0fe3d9425b8ff881430bec0e6831105260282102d08d04ae3a0a07ac051040a03d210ac583062508160158c69276e0a0c14084c51085069e2d282f681eb069c07a915b051a068c13e8f8304a6391207ac1a701ea4c4c14681e504fa080e93b908a81eb01440d38203040a085414880f50bb908564539264840b01440d38203040a0c4c3288214803f18d41778365003e2aba10ad2650b4609f4452843d01eb4994140934d11b63e6c07a4205834e0a942f7420387660c4c2c597b10b720a542d1828500461c7437081d50b7a07141c941ffadce3e9a0d3c051034e4edc4778db514c107ce7d2824b1e7d07767d28fa90d923e820d3c05103ba069a0b3cd13013a059a0f2cfa504ae39120eec1dd1b6a344c49e90d30d660e420eec1cd1a26168ca1d928a839b0ecc17783112982434cb5297550795071e71082491de5069e6da915a83473e347ff41679d06094c8004155aeaa11a46ad40eb855603463c8823c80a33ebc7c7805101a21efc73c40d1a05e07fc7d78f8f01a20b5c0a28fbb05be0b647ee80e71e2103467d78f8f226e014481681551cce172c3e790c901d6059c068873d021503467d78f8f02aa01448168e670b961f3c86480eb0c0a059c0df857f0ade15dc89b80d103463c4407381bb004d068e8188e67023a068c7d78f8f034e0ecc8a88392834f399c0188051260e3ebc7c78fdd195635041d4839e8347014481685c1205215fc392976b0e761614246902681a306fc7d78f8f00a240b410a95472bee037c06888cf07f2405a0b3cfaf1f1e0554028902d1cce172c3e790c901d6181422b81a70181042e301918b139a160401340eb80a23ebc7c794b5021603aa0aacfaf1f1e03cca468f1101960664045804100a24c1c10a80f1041a00a2075c285040901c6a30887080a33ebc7c7805100e240bc1408ebf226e236c48380eb07fa5232075c0eb1f7601440388fdd0d82027481888b91e2103ae7d78f8f013a014403887bf205e0a0475f96f71fba3d5c123903105ce1b042ce8365028a4fb417a90270b8a3c42038c0511f5e3e3c10a8071205e03ac55b935f03fd03ae101805180a23ebc7c7809d206203ac0d19029038e3f749d2816702aa47fc78181ee838f3ebc7c782e70d9a091c5f48f991ead068e07580511f5e3e3c0b68fdd274a091c8c28f5681d701445b2809d20623ebc7c780eb1fba1b3481493a523fe3c0c4d240eb80a23ebc7c78693224e0274818859d12da0ecc37c934d1e220c4c5098d3705d60f049ea866f204e040433487a51f750146733902f013a40c47d78f8f0bde193c32880eb03463d5c03480511b6a0a14152896d1e2234dc17587cf21921fcc11a830506b20bbc7dd894b031e013400197a083473ebc3df8f8e81d7399c7d78f8f04a62bac0758fdc833b1b0c36386cb0675060604d8fa71a5e0c4c155816702aa1be40128633142629fc1b58f0320aa15bc0c090a30bba10f20c0c1550f060e4c0db845d27d609ba0bdc917269d05ce17282d91e0d05ae1b28bc482b3097c79440d588122a5a044c6ff195e0d745f440878c0a18da010c0210116022404380d481eb3a04140827d2b22384204ec0f5098a027207ac02b002604c410b85a101ea16dc2f686e502b205d4772947502d6193c03482871e1d05ae2d0968b01e905662db801b0bd503d609882170b4205640ba80f50a521caa07ac217026205640ba93b701ea16847ab8f651eba3bcc1ff8bfd05ee3d1a0acc09d01ea010c03e805b029f3dac09fc2811d310276098809c81eb04c410b85a101ea05d4a3a85bb042e04c407a8ee50b4212bc10b813101ea05d411396f70ee61b94a3a8069027e10fc8ad85c7167a2d8c5848b4104822ce4311839d0d521dec382833a81eb00ac09882170b424edc68a9105029e03d400d854309d207b207ac2170262168468a814f005644149db8013274a17bc35a977501e9053e01596c5079e11e207ac5a10bda16d43378217274a13a4219915f01ea34a209fc2172d6e5dcc119413185fa282a06cd4e106490276013848f259e1624008836680eb00ac95f404d809a16e403a802500260794929862d02b101d602685b9013a163403a409d809a00940098945013a193c35b409d9abe006a03ac04d004a01d404e946525160a943c180bb131a16e41218d5d23c6168c32793a50216357c09f973721be036422980610e06097425d819710ba053c0ee8130829f053c8a1943510bd053e62b8b6119aa0d040368e5a827f2634b86843f01c2468c39f40e18a4a071a06cc1cd01b2068c450409d809a193c04e80e1274a)) (q (ReplayFast.packedGroup 6 0x1c77080f51d7e01e436086c91dba4edc9138e110696253203ccedf00023a3c0038ee101ea34dc3eb91a115ba003476c93f302023ac4091819900121f5445a886d0f9e211c1e08ed71d7e1a0439287271db620dc76884912c9a125c26a84c72e3e151c600400780023a3c03c8007014d01e60008e8f05be01e475840a7800204d47474079834e3afa006c0011d7e3a3c00685a5042e4f0c76e8e110b2601e476480a700a6508475982f31d620b7c080813480f33afc747800d0b4a4b3c00889311dae040c03c8eb305e63ac416f813480f33a3c0068ebf259e00444988ed702060b9409a400d9dc203d475f800d1dae01e49de8e8f18962b74a238d3680f33b7403c8ee0801b3b840068edd00f301e408c400d9d7e3b8407a93bd24263a3c56e800d1a6e4f3c3e787d51d921e6445a81570922125c06f871d1d3203bc89440df9d7e4ef477080f51d1e34dc3e7921300222b743ea88b502ae124425286712c9a4edc708800d279e3b24029880d0b46167436086f10dee3acc1ef8343068a037c18283a905aa44cc1f483c882af484c00693cf1d921fcc9de8e8f0b3a3ac432d8b4f1dbe238c1828edb106e3b442fb83d10cc63a62077c0011d1e3b8475f80791dba484c00880f51a6e00ec3eb91a105d616743ea88b5286e3b5c0778491237a3ac42bc93c10d82084a077c0011d1e3b8407a82eb0b3a125c0778eb102024f52077c0f500023a3c69b87cf1d7e00ec3eb91a105d616743ea88b5286e3b5c03c8edd27e210e476f93b71c22484c00693cf1d92014c2d1887b0f4e211c25d964d09aa03bc768844f08523b6caf687270a8a0fc428a85170b721a042b486572a9a3a641908157288903be26a8edf08725c7c00493d480f303d40008e8f1a6e00ec3eb91a105d650dc76b80ef094601e476f40ef892243d475840798b8e03d40008e8f1a6e1f3c75f803b0fae468417587d5116a50dc76b8ec9014e0efc2d69321087201e4768844f1db61c9c2a286810ad2173c190407987c215c403c93210872211c2ce84170bee1174446865b02da3ac4b2684d509ce4fe40778ea918d205aa08cc0f51675001e75f803b0b4a03d400381030202046476b8eb1031e38440de8ed9042e128c1798edd014e58b475941bd9c22047489591231259063e9e18ebe826b03d49ea8593023b027476e411981f6040ca1c8ed6821f085c76e8cf504aa05b4759407b9dc201ec75982e70002063cacb87d710661f3c3f983cd0966047408c810f05ea3ac4103843922be24a461b8ed713ea3a6208cc3cd11be046203dc001079a12cc08e8ee105f601ec76f810f1d62086c4eb8eda821f3b847478001037a089c76c822f1dae317408789ff1d62086c09a8e110cb6309400782291dba449c4b6422f9dc2000432c8229292a058403d87251c22086c20687648453166c759818f0d9a0b9c9e442279d1e3b840b28eb3031e0b9c57d420785ae11320c7c7bf19e105060a0895b05564a7c75987bf1d3216640c782d705f60bbc7478c4b1d620404103887d0c3226f210acd37089a1f5430c8ac0840f04041428ebf01ea34dc3e787d7219246847778ec9008a239c708418f871e0e5ca30835b033206f47588e8f031e1fe43fb91a10faa21cc07a8d3682834a7c4ad82ab05223acc3df8edb042a3b843938141044e518410d8207160a0f3407a41419dc20b5c17d82ef1d1e312c75881410cb603d42a24227a3ae3b8476d82270e2e1c449a690550ac21e7c22e8eb1043621c432d8af70d8222dc07a4227a2360c4a10ac2ab0522027410a82fd05560a4485486dd04c9081e76d84611dbe237c3938bd682cf3b6c76f8207024233c20a0cee105ae3ac432d879d1dbd03861558c13133a0cb40708141004a3e6489a822f0d7601dc9d2821304ee441403440e18c66267416b8c1302820094320832d1f4e131413d8027017612ec08d87670a363d6c07a81671f1a19d42ff8ebb01c2217a10cd48918f5077e05895e0839b02541b641b385ae3f3c1ae810d033d06967648e111dba226c430419183e212a40ef41878b26257a0aec1d91f4d05460158758824b00ac092414fa1ca3ca209fcb691bf104ce82895711ed504ae1e681790b2e164404e908a81873f5c20790bc811f18540d0408984d20aea019c03307a9012e30a8b728063173c2e98b648003014407a800128ea012c01893bd0111012e2028120806f3c0c7d3403182ca012c909803128ea0bec114816105f612c4050927d1a5a412c57a4031816200c436084bb009651d438e8caf05f605743fa81a5065d00c625d803105f608a40a88b652f7a5adc508403180622d94a3a84bb0dfe3a8c4ef86b68063016c0b084bb00624edc5b286ff0bd202c40ad85a505ee1d3c1978477032100c60b08301276e061a000c0f500a24ef400084bb28ea00c47b48f6d0d92061c0188f6b01ce04fa018d47509764ef401882fb011100c601b80c30d9251d425d812b0766039c0b08fa700f6023c01884110c7e089a047c1811c2101ee1d9810d1c960d940d9808f00f60b32095d3bd030d030ea3a804b1a4606540dc891081131bfc095403789764ef44df90bd0116039c0dc952b004d00060288001006e1014a3a8d22806f51d4841400180a203d4000816501120bec1148675277a41fc7b28fc720e64204696858f0b5e196c1e1803702c239eca0a87cf111a) (q (ReplayFast.packedGroup 6 0x9d200cc025001e006488280f5079a000c9d2809d000a3e9c7c38037051a0a3c13b868706ca132a00cc00303f6456a001c003054a00147d38181051a01ac14092648007005c0128005000600643d19305166d0066001878f001e342c152804d00e647ec2668393072e0d1c79b80891f4d000e0078b65065a4e9404e8633054a009400286511f4e00dc147896d003e183400c8003027e262c3d14003865a009402684c325c23d3c66f8d0d22aa000c53d401994522d04580809f00062a1a007c633054a009400280770bce0ec42c18019001e3e9c85e87bf004628a45a0809f150e000c0384023800a0cb40c0806b00462c94208895080472d9492b91b725c213fc25d82671819003e2f3801916ca18cc2c183b1054a00147d390bd0f7e00cc0348f87079a000436580231a461a6c967837f001e0b2a011cfa70f7e350401185a501b100ce2f3801916ca18cc2c1803302c62b7c657403380ee0a942f383b100323e9c3df9135051e18cc2c180050046080401981af134a070c692403381522494af083a506e2021c22e4023804a00143cb8023013e29ec1538a8680330a940028fa70f7e00ca00bc2a5000a005c00c8035012a112407a4035804a00147d380a30f7e008c019ca612d1a0602011ca2124ae28a200cc43927e200148a48017054a00940518506802f10e400283b127e2457c46f8fa707b2009428e84f6800f0094009801b000e18cc0ea86b7128a005c0fd8068802f0a941aa838e800f006c00390d3041e01a2003c34d0d66179400d809d00d2001c9458019115a006c034928b002e02742f2800704b60b1c96f8fa6800f01a42dd90d30f125ffa002c0331c22008c7708005000e0f347d3809d0f7e3b74b5d8843006a033420595031db2058c2c0858302da3a3c75982e502523b5c68c93fc806b008c7708005013a3b747d387bf1d3216bc4218edf0c82001c2cf83cd077a03249e3843922ba237c307889720aa24a444683651dae197c758403380463b8405f806b000a1904003859f079a12cc7d3809d1dba56d42ed81a52eba3a62011c67500462b7403d8fa68047008c7088675000a001c2cf83cd184a3b7401a87d70faa20cc45a95230066314c76c8403009a10e48ae88df1d92249c2b385b701be5d3436081b7274a536c0e081ee806b001c2cf83cd09660464112402380463b6433a80050c82001c1e684b300a63acc0b08add00f23b7401e8eb105de27ec0478725006a1d9476b8c5d1f4d023e02981411dbd00f60028007079a12cc32080231db219d40298eb302c22b7403c8edd00363a3cbba83b3007a267c0808305009a26f41ac843911be000c29a40798d92102c07c405380463b6400382e700f2014c76e407980f23a3c02180231db21b341738007000a006c2ad8be91d920bd41ff847d1d6101e60118ed90d9a0b9c1968007000a12740b388b91dba3ac400d8b6517d233c494a922901ee0c74152829306360b1c39d81b70725008e33a80051dbe0094003859f079a12cc0b68eb300460b9c00d8163031a342c747816700f21ee43ea8831044a43fc16297411f4d01e600383cd27e6040c76b979f22be116c060405384aa36ea011ceb31dba363c07740058ab200143898eb2800b014c0118e8f011e3b6400380051d920ffcbe782550239014e003808f1db2001476483ff00463a3c80588350fb23b8469b871303f633c2011c08f1db2001c0028ec907fe0a14011807900a63b8430394b71d66028410d405380f20014053809d00a501e6142808f000a3b240118079017e110c70840bf80d6094c67a81311d6501e60478ed9000e001476483ff1dc2029c708802719ea561c03c40a7811e001476482850886008e76c8e990046092467881611c21008e00383ff1dde1f7c419900a800b023c38980270e263acc0478ed9000e01740028edd093a10bc74740058e263acc1428023000e16dca9d81ed21be18f421c8425000a3b84173844d19e217bc0379228811f03b4360808f021e02fc37b80a6817f03b4360808f021e3844003859f079a3acc05f8ee105ce161c08f87d52b6a22d42ca80de817f3acc360810f1c22001c1e682172b6a047c16b82d91d6202fc1728e8e817f02fc36d86e7215e0434bc9823b06d218f41fc411f84a6001c2cf83cd0966268c1128e990faa22a485b410f800e01740b1807d1d1e05b40088eb305ca047c087893102523b5a08fc2e5000e167c1e684b31dc203bc9ef8edd023e3b5a047cec901da1b040038123042e1bdc7708eb3026a38440f6816308723a3c76f808f0b9104d620188dc82473b241428007079a03340fd8edd1d32210c77787db0a4503b607680070bde3b74091805d02c601f4747801102da3acc12a82e516ca04a46c789311dad048e2f78edd000e0f3470895b519ea2d8c09a8eb302ca048c33a83b30056288c5b284bb12f637e41d784cd167904d62f78edd1dbe001c7d386170f7e1d6c74c40ed8bde3b7c00383cd019a3b747648fa70f7e40dc0768e9880a7001c1e680cd1d92167c2598e11034a014c98a97268247001c56e94b702333e9c12487bf1d3103be0038ee10b3600fc17388fb04aa4bfc3e787d51d9222d406f867909463a6425b84911d61037e77094a11dad029e0038e111dba33d40b280a715ba3092053c6ef16c901e6003847d04923ac40508e98800f003476c80011d1e) (ReplayFast.packedGroup 6 0x18cc2c18003054a00941e6801b005e53d459695c52eba0a3c66e885d00d1006e2e38017000600dc045828f051a00d401f800f0c66160c1d882a50c8206fc4e3803d088e1864860801a807b066401985c7002e0ec400182a50b260094009864125ae032441a8ef30fb223ac3a580b300824c4c71884a11ef100de01a8199001e09f401985c7002e179c00182a50c82243c0df885f088e4b5c06488351e7e1f6414988eb138e449418b835905ae08aa01ac00f04fa171c00b86330b06000c1528025017610e496b88350fb20e5c16b95970b9652ec01a81e119ba381c08a9125022e391201ac5c7002e18cc2c18003054a5aec0128255006a0a340659312806b396489240338b8e005c319858300060a94b5d8025008e02c48e68d851835006e2b28b7319322cd200bc01700363e9a017c0412d82076a00bc02f002e006c00785c7004a09f401980bb1aba10e401a8fa3007a00dc487830127b100f60f28d5f03e500de39e8051139e113417f9124806b0094007801b005e00cc05d84391aba519413e80510026190427f84571292391412887871e7e55c47cb403380a206e40df890f10be111c62988350fb223ac6da9124805f190c00b4021879a171c000800f04fa3bdc2d282d705ca0b7c8928f7f28920554167401d8b8e00841f1885f001e009409d827d1f3a11042fb83cd00023bdcb5d8049005a16942c986411aba00bc39285830c361074be5889f0caa00747cf402f87c60b8c42f40218b4a0f8c012878f27124c949688653258658940eb862f08d24e34010402d802613ec9419464802f006c0078025002e04ec13e8023879a03d400780250c8200044728036802f00b4011801b001e00943208051007e00cc13e8195005e551c00b84391d4e3e0a019c02d0036003c2e382ab0f22194c2a0827d03e500b6011801b001e171c320802d006a1d9c01e8051006609f40f2403d806a003c0128641079a04ec07a827d006f3bdc7d48fa31f3a17dc2208320806b000400785c70c8200fc01a825703ca081473e85f9095900d601f800f0c8200ce13e802f9f523e8c22387270ac900b6011801b001e171c0128641005a06ec20d843908aa014496b882d0f3609f40f281dd0bbd00b6011801b001e171c012827d121e065447281e51aee0142011c01b00460f340008025001e36d4472890f032a44944aa885e8047171c0ed8373001e171c3f5401b8b8e006c04580ea8037003c1408004802f28344ca400f801e008c00d8e81002e003c01980508037005c0178fff001e01442e38025278631a40008dcf1f9e26cc7b54017805e3ffc00780f500a2164c012864100023cac01d80171d024f0c634908f08de3daa00bc00f00a2006c00780011e5600b400b402f801e014400d800f006a0004795801702da3a04016c593005e00b47b54035802e003c028816d1d0200cc011c0011e55005e00780510036420401a800f01ea171c03b80171ffe00dc0118b64806f171c03b80f521020144b5d802500261b04364908f0b4a0f8cb9580370b061a3430985fd0d722da201bc05107c6421cb9585a501ea009400993f5039a0bb41718dd9038900d6840800f01ea01442e38077008a4cf400b8fff00462d94364908f07c65caca6a40238bce36d200bc5c7065a1b3c8c48b64801f171c03b8023065a095400791892d424202007c023006e0cb400783cd002e0dcc0344017801e005c2078d5f1d01005e011803704aa00fc2e38641002e423c6e78d6c804700d4011803c806b00fc2c985c70c82420420580351ed60a0c99393c6806b003c6af800f0c823a0401a878720a100d62e1806112d5008e7ff85c70b26014c01180670b8600d40b68d27211e080c7e582e1296d014e207816d1d01008e7b5800f0c82032421c891501ce3a040118f2a807b414401b8fff0c8205b43c38e80806f41442d683cd001e026c2e38169007e164c012864104aa14646b58f2b0872384a00bc5c7002e00d62e1915900ce12ec7ff816d2ae2349c101816507623f2c79582df05fa3432019c38d211e190c00d402f80d6171c1019593081e19e402890792ea2190c843826d211d00b603585c7040600bc32085af0046564c20780512ea2190c843908f05d609b40c390790d820614251857a804701ac2e38203005e19042ed401b800a0a0400d800b1ffd006e0018fa71c7e001c196801b217a168c32786510aa6009a00dc0071fae0f34000800505023cac172802d01ea19042c988eb01aa1f5c3e8905123421e6c7f890810036027cbe0912d20f22cfc7e5401b800a0a041e680011e560b940038fd701ea035447587d70f4e000ca2281328033053c84684690b4a5d541674017a2b25c34bab80e0801f002c1e6812d000f001c00d93a5004a441400184668017000c6da400780063e9c01282ab220a0342001c00f0006001c00d86330d6e17940ae4003801e1944001800b1f4e0a3403485a303b210f2005c00f00322d9400193a5002e0a940128005220a002c5938a251f4e3e1c19e8afb06fe09da005c00f276e0064012800500160134bd687a28017003c9db8003004a44149d2809d054a00cc00593591c860164011400b804a003c00193b7013a0a9400985b709d65b0402e81430086002c13a4033801e4edc23080030ca2009488293a5013a18cc152816300464d6406d96c5032213b44d2402390b6)))) (q (q (ReplayFast.packedGroup 6 0x1e4c03184188177010cac6805704221e4c05d81e103ce04141948757135617bc03980a081771d74021c07300ae0364021927d01431eec00280a90fe203d41e680cc80873154003c043003e010c0a680a10d7a02c400380030bde02ea021c0cf00de134c104913b008606b403e81510dc624e40a4866b125d033e05b8165053d02e603c86fe816f02e414f80b7016a01cc05dc0051a2602a205cc29f09a2009205ac163053d02ce1ed94e480db01e4216406180f21e044c680c080bb12ec05c80b300da01745499143153d01763c0807901722aac27f805d00062efa02ec05d24ae4abc030405d80ba2ef43be810680db02cc25d806d06fa02e403c8781175a017c05a8a95179205f424480bb178226345e3406d8166000c1be80b9019e2a7c02e8bb116022fd40fa809f02fa01b42e992f501c61eac3d9880f115e09cc13e8362819f02e425d80790f02033c023803d00d201643bd85d303f205f492c8551191a00fc43f88850e8e263440788ab06c600d4af2827f26d9033e05c84bb03fa033c5488a751542039603695ab0ba6221491887b111561d1c07195e504fe0d7a067c1fd017212ec03c87810176027c06788850f62038c072806d03962bfc5b1925b131a12fa067c0790f0256ac2a58bf109fe446205dc09f01d102ce1f58387055618cc059858280f302ec03c878101fe150c06740ff8d121a3c20e81248177000c05d4079824a01e4b5d4023849e008a00fc357003d03e63af8430816f02c405b40f78c56025a079c59d1af103c6175854481df0bbc29e40ed80ae156206ac25701a903ae001831281d305fc282814a81c3141495740dfa4fa12ac25489f1220d02961db8295033d028e3dd80a50009011663980a300890376281926081b302ec2f740d780060492069d2c3178a5934228864c81a35cdca9540cb83c61132064c003071202ec34d40c5a4821eea015c0030e2500860158020801300ac00440bf8056298a016c02b005902ee01580d2817300ac06240b580561c7a04cc02b0131029601580a4816724fc22f40af805613da054c02b1449029e0159624814300ac3aa409180560a62047c02b1ab9022649f8dd8810f00aca324083805623a203fc93f108901ee0158d5080f324fc4a2407780565562038c93f0d2901ae0158a3a80d300ac518406780562912030c02b1465017e0158a3480bb00ac5204029927e00a202cc02b143901560158a2c80a700ac511404f805629b2026c02b1471011e0158a42808b00ac52e403f805628da01ec02b142d00de0158a70806b00ac51f403382e636aa017c1a1005601ac59185d104322972012c0030bdd008e1838055009d008672382b0803f082426786b101d100762a285690641006e9e1845a803327f42c040139d423a02007c0f302f50026004807f222202d2005c36501b9001e0b1815b01d1000e007800b0006001c84580e7137e44dc3299755003a02bc846801300a23ca43df808b01a21bd400c82ef1f9208549898995003500663df8018803b1efc17e8019828a1392009c00b001e000c003908b01ce3ca44df91372eaa160c2cc80250c820f34472813b047203d484280b920c606642fb8321211a00642d293f52f8241da005c007098a000c00380e71b6a027401287670016065448780132dce439c2dc829300a205e44e394650176090c6938439060a0f5c41587f3169e3dfc13e8fca802700740958012803b00740034013800636d4005864f0542035c742800701ce243c04e81950766194401283cd003e004c177831929920c544fc9297071e044c8a780910915007e041958a80272e44001800701ce18343b380250c8220ac41a87d9002608940e38b150bfe007c01087ad1cf900863f983bd003e39447188e770cb62d3c2fb822d1119007e124899f1e8d004e84792651fb1002e0128003000e02741d980e70ca2236c33d864f0bba084c37c801f0c1a022c6da82b904ee002c03090df00425dd400940218ca20274012954701761cfc941837f0579004e003806100060ecc196802508ae13fc0df946507f210fc1a4400b800e236c327800305723c0c37c885c800f002c001c023001e004c00180071f4e42f471f82ab00d219cc32786510065004e0118021001e0094009802f211626fc7fe808b291a166479482e5006a01a402481e9047100d60458013008203c4065802903320832019c5a30aa500be01184c502e1008e01080250242008c04e864f0ca216e43df858d03665eac4e3803328ca02ec121928b08720a940ff8e0d00a201347554023801e1efc4df4021804602743278651005e06cc2dc858d00423e9c04d8195224a03d401297ab138e519405d8243251610e403782a5006600fc48790ff0b4e20d407f822b006a009c0d1851b006e01347064037897619042ff814b03d6315a01ac4c51f4d00ce02f857d02b6009a017c0211f4e03d41e684c500d1008607a83cd0f7e00840344023801e26fc3df8a6080431314003401dadce014200dc08b004a004c07a9313079a010448a81c908ae359c82a4017898a009a007c0330b8e005c31985830bce000c0078593004a09f400d805101ea04ec017828d121e008c2d2801d00424fd40cc97c11f3d00be00b80030036014402480250c6614dc0da9559033604ec007827d005e07bc1478643004500be009874a8037003c13e85c7002e) (q (ReplayFast.packedGroup 6 0x3c00b8217003e008c048802900624d640168a7c806309e41b2812e805b040459c8b47028e014a014c3b7076a0de41be80291d0a5e4c1fc402986d609c409c402381220de41be800d005200cc083812f004642da014c3790149008e1bc927d014a441a00fc37906fa00541bd800f002e085c015800d011e00041268091076a0edc052829500661984086812f0b8642dc06f970c802f0de4006802b06f60df407b80171e2a0bac11040179e2a3c2200ac02b002d00360068073001a03ac0108be904221e4c035810515361dd4bf081f5178603b457d81052dd2018c00a400d97ca007c0cc8105041600340338395255e13fc390850517e649a43268bdf082e11ca006c06b012200a45f2801f020a4abc287806117d21c5407583b709fe1cfc33a8023001a12ec36885d124da2bda006c02917ca007c08292af0a1e027c011819901d60ecc013802d03260032016d275018100a601180eb06fa2f94082877b003e00b4034803502fa1c3cbd9896910fe105c40792c921be0152011c0eb020a007c1d98be5004600a4311802d006a016428294570b8e17445f4805d017100b605e92ae805301340708bda8047007c011809f00d5008e0358be5003e0414957850f00c22f6407481f6803f03ac5f28029003e011c06c838906f602ec0678709078e02a4048926d0122007c0238be501d603641c480bb06f6033c01480930a06060c01184bb01fa21fc43792fb24f1008e00f80eb01b202441bd802901620f4c0e8401f81d600b400f803d0712019a00fc02d01d600c41c48b05005a03ac018837b07122ed45f28023190e039425e84c317de007c5f44031805a00a407583b7076a0ecc551837d152200c454e87e9151a18f406d8a750076023c23c8881011e18f406881d12e6e344c8838197116100ee0758023006200b4551837d15222a743f48a8d14ea028c387818317ca1dec01490df01ea105c2138425079a138427f9216806300b455180a30e2a03ac01483b70846263428f803109ea17f422b402d804600a45f287250c2a4d94035926109fe00b454e839524d21c82016cbe500d64984392802901d60ed4048898101b613fc0c581df03de022468d4023805203ac5f281fd008e00f41c4837b00ce008c034861500aa036c02c802d0e5a235c45595e500bd00b60338be509fe02fc28681df007e02244e3402980d600a40168a9a806301e44c6402d97b22f94082877b03fa188c0638891005a026c03780c0805b041407583b307122f940fe92fd260207dc3b7810f2c221eac3d985c70976212c4579255082e573458291af20062fa2014cbe503fa03ac014802d071200c406780cd012602ec3848183018e1dc49c3850326ca21fc4b9827f232100c65f2803117be03745ed40318c4600ec457803129ce2fca01dcbe50ef607f444389810a9d00c6063862317ca1dec0fe8817115e539cb7d864b13062ed4308860b0736060c387929d22720adc13f865d0b56043c05982f90ad61b1424d83090d5500b65f280eb03fa00a41da83b3072a036454c8a9d15221dec31181830e1e0e6c53a802d115e0adc32590030d46171c5f4862900d900b606380d90ef607f444387b303a615448c98137097605da014c37b06fa036454e8eb51545008e91c8068804313448c0401d8baa00c2002d38d248203140578004801302c4bc3400380563f3a000c643079a000400e800900920654488828d00050026015801d1e5a423c01d83cd01ea01247e7967f0f9e1f5c86488472342002400e90011eda423c961845120ce17dc22a90890872108420f84d708c641ec0c280d32dce414c7e680232119007620283cd01ea4b0c22884550092007442f8f271222022c001828f033203cc46d8083138e41d40168071113900761e680f52586114422a8049003a243c7908f2b1222022c001828d051e3bcc46d8083138e00b4038889d1e4a0c2c2d796e702b100761e680f52586114421c84550092049c175801d00ca01dc0108199015606d487b8fc301f63f2c0148c6d130e0bbc0694021adce422c9618451001e3a0401080d520a10196082803b05d634dc3eb91a1001221ec3e7884704fa1c9c078860b0caa01940cc8911011e248c7ce4065a1ee470c28b401d80760bac69b87d7234200243ea88b50f9e211c136811320f2375c2fb842104fa1c9c078801d0a72107c26d8f9f13921954311819d1222020c001828f1f8a3fdc07782ef00c90086010818482273c84136905c821f02ec0338bf7301e2f7a086cc870c2a0412018c0310201008686f80908007000c0104107800618ea082c0030341040e00181ec8203000c5b140ff80060afa04cc003013103b600181b0815b000c05640e980062f2a071c003053503660018aa0819f000c5d940cd80062f72027c003009d011e00180468177000c5fc40a980062f52049c00317e10246001855880df14840ef40578cc25e12022ce2d1b72024c1ee8b20808702444c3815f048900be2c98f4303520eec68b86cb225d0036a958004800f001c1e98057000600bc1e692c32efe003407a8ac516ca02a41c490f32a8500be00388ed0086000c2ac8057000e0f4c25d89bb00de00bc0fd8572805f26ec002855926b203340508045071233a4559908b005e2cea02bc003000e02ea021c00700ae010c05dc1ed11d9010e05d8385014203b4021958d0422) (ReplayFast.packedGroup 5 0xcfc19c813d013e0034180838512de2aa200dc04b0201006659d80eb0766003c360800880271b0400e400b851205b400786c10026006413b80b1040203fc07583b7070a0034005941f012d0066009837b01d5004e144934d02da0a44147821d01d60edc4d2819106d64154050800f003628aa008c0370c2a013a007c0d701d60ecc5b28009804a2984001c0092eba000a004c0090007000c7d34009851a0a7471f85d90556026407183b700860e82001c0090032101407580150766000c03d87bb11a60e240084003801203ac1db83b5076600642028013013a000c22b86d30e7a003c0488295052615546c680228033357c0158026802700ac048800101d6460401c80268013000c07580910f7e005c00a8295052600ac1db83b5000e03e40f8811111760c6c3a981ab0fde00243dd80a708ad00262768076800f0c0c04b800c8007000c004808d000e016ca95804101220804044807f052607ba003c007186e004a003cc37000e00ac8924007800e000c0048451087230dc00c8259121e273c0284019803230dc4df4019801203ac0038019010e23b43314019870a007a004cc371f4d001e61b8fa7011a01d2001c00901220a4c0758003000e1eec4e3838501fe30acbd5400781d60ecc0018019001202441498295186e001c7dc802115be22240028d99012a2d4405884be804303ac1d98091052a0edc1da88ed02de472cbd58ad90ada1ccc1544007876e0ecc02d93c3000e01f44cd847f0eae021200cc00901d6000c04e8c370766009cba98231005a2aec3678034801303ac001809d098200241d9802700b617a2004c0eb00421304001807901220a5461b86db003202140148d990012201a014c6ef00f201ec3dd8017002a234c008c385001a02b4019400381d600443dd8385000500460758c37005200441db83b5035200b455d86cb065a024414a8293021200bc16b8035158a47e4018403584aa2d92018cabb216e471c68b8db9077616b44d6402f805e00b2014c011186e00b42dc80eb012216341da83b7052a0424014802f801a067c222402981220a5461b80eb076a16e4016832d0206009c1c28379004a001c48381cf09e614ca008cc37005a0cb40d482a305d2003418180110b7203ac048858d076a0edc1bc8295022222ec07c80850ea5004661b81a9054600b4174800d065a00a4371805b002223cc07580072b7100a661b8abb03520a8c01682e9065a38147dc8029005e0f740ba402d899203aa014ce05186e228c0d4804504463a92011c10d090d007e0648003801a000c00bc0e70162046c0c48026802b005420280150002026c1bd837d06f2023c043800d0056))) (q (ReplayFast.packedGroup 3 0x131462a8abb043e002c4b740038006003c3608025049a002400c800d070a0054007801900261b04012801b81863b1200ac10100261eec21c80150c2a11348204015800a2d9a008c009001e006400986c1004a000c2df872f20223c248099181098a00540009055049a0bac0658fe28013003c00c80130d8200944df828f001e1b040128009001600441da83b7002e005404591cb11da1bcc10f4011801e1b040128019002642f2004c027098a003c00c80130d8200942df90e90d9a130c00180090022293cbfb40098032003c36080250026009c26290e9098616fc001838700121d741314011876a000c008801b1216) (q (ReplayFast.packedGroup 2 0x202000c009000a003c36080030d36000c0048005076a0edc007801900261b0401283790016009c000801b137e0024002829102164d7a000c00115760a4402b400380120ed41db800f0032004c3608025000e004478a800d06f2002c013800300022aec147829121b2276a005c00f0032004c3608025035a) (ReplayFast.packedGroup 1 0x4880eb0766002400080b5076a0004007801900261b04012801715760a3c084829100120edc013855500e6054c05b8a19140e29fc1b5819720aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36607 : (runProg 6 (evenMask 217) (s36607,get4 s36607 0) p36607).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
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
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h40 h42 h76 h82 h84 h86 h88 h94 h100 h104 h106 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s36607 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3575,(R (R Z7672 u40 40) u104 104),(R u1 Z3 1)⟩,⟨(R u79 (R u76 Z785 76) 79),Z4696,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1821,(R Z5598 u100 100),Z1821,Z1821⟩,⟨(R u113 Z2743 113),(R Z6703 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3759,(R (R (R Z7825 u40 40) u104 104) u118 118),(R u1 Z200 1)⟩,⟨(R u22 (R u18 Z1095 18) 22),(R Z5065 u84 84),(R u22 (R u18 Z1095 18) 22),(R u22 (R u18 Z1095 18) 22)⟩,⟨(R Z2105 u42 42),(R (R (R Z5770 u42 42) u100 100) u106 106),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z2988 u42 42),(R (R (R Z6867 u40 40) u104 104) u118 118),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4124 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 Z1333 94),(R Z5231 u84 84),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2350,Z5992,Z2350,Z2350⟩,⟨Z3122,(R (R Z7100 u40 40) u104 104),Z3122,Z3122⟩⟩,⟨⟨(R u15 Z632 15),Z4418,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u94 Z1533 94),(R (R Z5436 u42 42) u106 106),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u113 Z2535 113),Z6412,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3291 127),Z7424,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3616,Z7743,(R u65 Z29 65)⟩,⟨(R u22 (R u18 Z881 18) 22),(R Z4773 u84 84),(R u22 (R u18 Z881 18) 22),(R u22 (R u18 Z881 18) 22)⟩,⟨Z1896,(R (R Z5636 u42 42) u106 106),Z1896,Z1896⟩,⟨(R u63 Z2811 63),(R (R Z6741 u40 40) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z262,Z3813,Z262,Z262⟩,⟨Z1181,Z5112,Z1181,Z1181⟩,⟨Z2214,(R (R Z5797 u42 42) u106 106),Z2214,Z2214⟩,⟨(R Z3017 u106 106),Z6933,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4186,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1387,(R Z5254 u84 84),Z1387,Z1387⟩,⟨Z2383,Z6052,Z2383,Z2383⟩,⟨(R u127 Z3166 127),(R (R Z7145 u40 40) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z695 u30 30),Z4484,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5493 u42 42) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2569 113),Z6472,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3327,(R (R Z7469 u40 40) u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3656,(R Z7766 u118 118),(R u65 Z62 65)⟩,⟨(R Z966 u84 84),Z4822,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1932,(R (R (R Z5710 u42 42) u100 100) u106 106),Z1932,Z1932⟩,⟨Z2859,Z6783,Z2859,Z2859⟩⟩,⟨⟨Z300,Z3860,Z300,Z300⟩,⟨Z1248,Z5160,Z1248,Z1248⟩,⟨Z2250,(R (R Z5822 u42 42) u106 106),Z2250,Z2250⟩,⟨Z3071,Z6996,Z3071,Z3071⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R (R Z4228 u42 42) u84 84) u106 106),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1412,(R (R Z5273 u84 84) u100 100),Z1412,Z1412⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6100,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3232 63),Z7304,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z719,(R Z4568 u100 100),Z719,Z719⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5542 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2635 113),(R (R Z6575 u40 40) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3452,(R Z7603 u118 118),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3719,(R (R Z7799 u40 40) u104 104),(R u65 Z127 65)⟩,⟨(R u22 Z1031 22),(R (R Z4876 u42 42) u106 106),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨(R (R Z1976 u104 104) u118 118),Z5748,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u113 Z2940 113),(R Z6827 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z374 u24 24),Z3882,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u18 Z1297 18),Z5192,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2319,Z5864,Z2319,Z2319⟩,⟨Z3106,(R (R Z7021 u40 40) u104 104),Z3106,Z3106⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4343 u42 42) u106 106),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R Z1470 u30 30),(R (R (R Z5294 u42 42) u84 84) u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2509 49),Z6260,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3258 127),(R Z7368 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4636,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5566 u42 42) u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2673,(R (R Z6636 u40 40) u104 104),Z2673,Z2673⟩,⟨Z3510,Z7648,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3581,Z7679,(R u1 Z12 1)⟩,⟨(R u79 (R u76 Z790 76) 79),Z4710,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1828,Z5604,Z1828,Z1828⟩,⟨Z2755,Z6716,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z225 65),Z3763,(R (R Z7829 u40 40) u104 104),(R u65 Z225 65)⟩,⟨(R Z1153 u24 24),(R Z5070 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2121,(R Z5777 u100 100),Z2121,Z2121⟩,⟨Z2992,Z6878,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z434 65),Z4144,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1357,(R (R Z5237 u84 84) u100 100),Z1357,Z1357⟩,⟨Z2357,(R (R Z6004 u40 40) u104 104),Z2357,Z2357⟩,⟨(R u63 Z3128 63),(R (R Z7111 u40 40) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4426,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u94 Z1542 94),Z5460,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2540 113),(R (R Z6423 u40 40) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3295 127),(R Z7432 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,(R (R Z7749 u40 40) u104 104),(R u65 Z34 65)⟩,⟨Z922,(R Z4780 u84 84),Z922,Z922⟩,⟨Z1905,Z5661,Z1905,Z1905⟩,⟨(R u63 Z2823 63),Z6766,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z277,Z3828,Z277,Z277⟩,⟨(R u88 Z1228 88),Z5123,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2223,(R (R Z5801 u42 42) u106 106),Z2223,Z2223⟩,⟨(R u63 Z3037 63),(R (R Z6939 u40 40) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),(R Z4200 u84 84),(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1392,(R Z5260 u84 84),Z1392,Z1392⟩,⟨Z2390,Z6064,Z2390,Z2390⟩,⟨Z3198,(R (R Z7155 u40 40) u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u94 Z703 94),Z4512,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1606,(R (R Z5514 u42 42) u106 106),Z1606,Z1606⟩,⟨Z2594,Z6492,Z2594,Z2594⟩,⟨Z3359,(R (R Z7473 u40 40) u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3665,(R (R Z7776 u40 40) u104 104),(R u65 Z68 65)⟩,⟨(R u18 Z973 18),(R (R Z4831 u42 42) u106 106),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1942,Z5721,Z1942,Z1942⟩,⟨(R (R Z2883 u24 24) u40 40),Z6789,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z320 15),Z3864,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1265,(R (R Z5172 u42 42) u106 106),Z1265,Z1265⟩,⟨(R (R Z2266 u12 12) u42 42),(R (R Z5841 u42 42) u106 106),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3085,(R (R Z7002 u40 40) u104 104),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z555 79),(R Z4236 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1424,(R Z5277 u84 84),Z1424,Z1424⟩,⟨(R Z2475 u40 40),Z6130,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3241 63),(R Z7330 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4584 u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5547 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2655,(R Z6596 u118 118),Z2655,Z2655⟩,⟨Z3460,(R (R Z7615 u40 40) u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z139,Z3726,Z7811,Z139⟩,⟨Z1063,(R (R Z4887 u42 42) u106 106),Z1063,Z1063⟩,⟨(R Z1999 u40 40),(R Z5753 u100 100),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2952 113),Z6843,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z3982 u84 84),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1304,(R (R Z5212 u84 84) u100 100),Z1304,Z1304⟩,⟨Z2329,Z5870,Z2329,Z2329⟩,⟨Z3110,Z7031,Z3110,Z3110⟩⟩,⟨⟨(R u76 Z609 76),Z4372,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u94 Z1480 94),(R Z5299 u84 84),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2518 49),Z6272,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3263 127),(R (R Z7380 u40 40) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4652 u42 42) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1786,(R (R Z5570 u42 42) u106 106),Z1786,Z1786⟩,⟨(R Z2695 u84 84),(R (R Z6644 u40 40) u104 104),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3538,(R (R Z7653 u40 40) u104 104),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,(R Z7685 u118 118),(R u65 Z21 65)⟩,⟨(R u79 Z794 79),Z4724,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1838,(R Z5613 u100 100),Z1838,Z1838⟩,⟨(R u22 Z2766 22),(R (R Z6724 u40 40) u104 104),(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R u65 Z233 65),Z3771,Z7836,(R u65 Z233 65)⟩,⟨(R u88 Z1159 88),Z5103,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2133 u106 106),(R Z5783 u100 100),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3004,(R Z6899 u118 118),Z3004,Z3004⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4162 u42 42) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1369,(R Z5241 u84 84),Z1369,Z1369⟩,⟨Z2364,Z6019,Z2364,Z2364⟩,⟨(R u127 Z3151 127),(R (R Z7130 u40 40) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4444 u42 42) u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u94 Z1549 94),(R Z5469 u100 100),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u49 Z2544 49),(R Z6442 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3299 127),Z7448,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3637,(R (R Z7753 u40 40) u104 104),(R u18 (R u1 Z38 1) 18)⟩,⟨Z935,Z4814,Z935,Z935⟩,⟨Z1919,(R (R Z5673 u42 42) u106 106),Z1919,Z1919⟩,⟨(R u127 Z2840 127),(R (R Z6772 u40 40) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z288,Z3832,Z288,Z288⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5146,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2236,Z5810,Z2236,Z2236⟩,⟨(R u127 Z3050 127),(R (R Z6964 u40 40) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 Z497 76),(R Z4210 u84 84),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1396,(R Z5265 u84 84),Z1396,Z1396⟩,⟨(R Z2397 u106 106),(R (R Z6075 u40 40) u104 104),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3209,Z7163,Z3209,Z3209⟩⟩,⟨⟨Z708,(R (R Z4528 u42 42) u106 106),Z708,Z708⟩,⟨(R (R Z1630 u24 24) u30 30),Z5528,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2610 49),Z6546,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3395,(R Z7486 u118 118),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3686,(R (R (R Z7780 u40 40) u104 104) u118 118),(R u1 Z91 1)⟩,⟨Z980,(R (R Z4852 u42 42) u106 106),Z980,Z980⟩,⟨Z1957,Z5730,Z1957,Z1957⟩,⟨(R u88 Z2903 88),(R (R Z6811 u40 40) u104 104),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z335 79),Z3874,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1285,(R (R Z5176 u42 42) u106 106),Z1285,Z1285⟩,⟨(R u76 Z2287 76),(R (R Z5846 u42 42) u106 106),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3092,(R (R Z7009 u40 40) u104 104),Z3092,Z3092⟩⟩,⟨⟨(R u76 Z594 76),(R Z4244 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u76 Z1432 76),(R Z5281 u84 84),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R Z2479 u40 40),(R (R Z6142 u40 40) u104 104),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3250 127),(R Z7341 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z4596 u42 42) u106 106),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1734 u42 42),Z5553,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2665,Z6612,Z2665,Z2665⟩,⟨Z3489,Z7624,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3735,(R Z7817 u118 118),(R Z163 u12 12)⟩,⟨(R Z1070 u86 86),Z4900,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2016,(R Z5758 u100 100),Z2016,Z2016⟩,⟨(R u113 Z2958 113),Z6851,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z390,Z3998,Z390,Z390⟩,⟨Z1317,(R Z5222 u84 84),Z1317,Z1317⟩,⟨Z2340,Z5960,Z2340,Z2340⟩,⟨Z3114,Z7053,Z3114,Z3114⟩⟩,⟨⟨(R u76 Z613 76),Z4390,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1490,(R Z5308 u84 84),Z1490,Z1490⟩,⟨(R u113 Z2527 113),Z6320,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3267 63),(R Z7390 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4660 u42 42) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1791,Z5578,Z1791,Z1791⟩,⟨(R (R Z2699 u84 84) u100 100),(R (R Z6650 u40 40) u104 104),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3543,Z7662,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3596,Z7736,(R u65 Z25 65)⟩,⟨(R u22 (R u18 Z875 18) 22),(R Z4758 u100 100),(R u22 (R u18 Z875 18) 22),(R u22 (R u18 Z875 18) 22)⟩,⟨Z1873,(R (R Z5625 u42 42) u106 106),Z1873,Z1873⟩,⟨(R u22 Z2773 22),(R Z6729 u118 118),(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨Z244,Z3794,(R Z7848 u118 118),Z244⟩,⟨Z1167,Z5107,Z1167,Z1167⟩,⟨Z2191,(R Z5787 u100 100),Z2191,Z2191⟩,⟨Z3013,(R (R Z6925 u40 40) u104 104),Z3013,Z3013⟩⟩,⟨⟨(R u65 Z452 65),Z4176,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1376,(R Z5247 u84 84),Z1376,Z1376⟩,⟨Z2376,Z6030,Z2376,Z2376⟩,⟨(R u127 Z3162 127),(R (R Z7138 u40 40) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z671,Z4462,Z671,Z671⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5489 u42 42) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6460,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3318,Z7458,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3644,(R Z7761 u118 118),(R u1 Z42 1)⟩,⟨(R Z941 u17 17),Z4818,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1924,(R (R Z5690 u42 42) u106 106),Z1924,Z1924⟩,⟨(R u127 Z2849 127),(R Z6777 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z296 u86 86),Z3849,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1236,(R Z5153 u100 100),Z1236,Z1236⟩,⟨Z2241,(R (R Z5817 u42 42) u106 106),Z2241,Z2241⟩,⟨(R u127 Z3061 127),(R Z6980 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4220 u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1403,(R (R Z5269 u84 84) u100 100),Z1403,Z1403⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6084,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u94 Z3216 94),Z7171,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u94 Z714 94),Z4550,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u88 Z1650 88),Z5533,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2624 113),(R Z6564 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3417,(R Z7576 u118 118),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3703,Z7790,(R u65 Z116 65)⟩,⟨Z990,(R Z4859 u100 100),Z990,Z990⟩,⟨(R Z1972 u104 104),(R (R Z5735 u42 42) u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u49 Z2920 49),Z6820,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3878,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u18 Z1290 18),Z5186,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2302,(R (R Z5850 u42 42) u106 106),Z2302,Z2302⟩,⟨Z3099,(R (R Z7017 u40 40) u104 104),Z3099,Z3099⟩⟩,⟨⟨(R u76 Z601 76),Z4316,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R Z1442 u84 84),(R (R (R Z5285 u42 42) u84 84) u106 106),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R Z2502 u104 104),Z6152,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3254 127),Z7357,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4610,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1757,(R (R Z5559 u42 42) u106 106),Z1757,Z1757⟩,⟨Z2669,(R (R Z6630 u40 40) u104 104),Z2669,Z2669⟩,⟨Z3496,Z7643,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3746,(R (R (R Z7821 u40 40) u104 104) u118 118),(R u76 Z172 76)⟩,⟨Z1075,(R Z5061 u84 84),Z1075,Z1075⟩,⟨(R Z2028 u104 104),(R Z5765 u100 100),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2976,(R (R Z6863 u40 40) u104 104),Z2976,Z2976⟩⟩,⟨⟨(R Z401 u104 104),Z4016,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1324,(R Z5227 u84 84),Z1324,Z1324⟩,⟨Z2344,Z5980,Z2344,Z2344⟩,⟨Z3118,(R Z7080 u118 118),Z3118,Z3118⟩⟩,⟨⟨(R u76 Z617 76),Z4406,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R u94 Z1527 94),(R Z5312 u84 84),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u113 Z2531 113),Z6332,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3271 63),Z7396,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4676,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1814 u100 100),Z5585,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2707 49),(R Z6668 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3560,(R (R Z7668 u40 40) u104 104),Z3560,Z3560⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3577,Z7673,(R u1 Z4 1)⟩,⟨(R u79 Z786 79),Z4698,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1822,Z5599,Z1822,Z1822⟩,⟨(R u113 Z2744 113),(R Z6712 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3760,(R (R Z7826 u40 40) u104 104),(R u1 Z201 1)⟩,⟨(R (R (R u22 Z1100 22) u24 24) u30 30),(R (R (R Z5066 u42 42) u84 84) u106 106),(R (R (R u22 Z1100 22) u24 24) u30 30),(R (R (R u22 Z1100 22) u24 24) u30 30)⟩,⟨(R Z2107 u42 42),(R (R (R Z5771 u42 42) u100 100) u106 106),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z2989 u42 42),(R (R Z6868 u40 40) u104 104),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u1 Z415 1),Z4132,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1338 u82 82),(R Z5232 u84 84),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2351,Z5996,Z2351,Z2351⟩,⟨Z3123,Z7102,Z3123,Z3123⟩⟩,⟨⟨(R u15 Z634 15),Z4419,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u94 Z1536 94),(R (R Z5447 u42 42) u106 106),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2536 113),Z6416,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3292 127),(R (R Z7427 u40 40) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3617,Z7744,(R u65 Z30 65)⟩,⟨(R u22 (R u18 Z882 18) 22),(R (R Z4774 u84 84) u100 100),(R u22 (R u18 Z882 18) 22),(R u22 (R u18 Z882 18) 22)⟩,⟨Z1899,Z5640,Z1899,Z1899⟩,⟨(R u63 Z2814 63),(R Z6746 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u22 Z263 22),Z3823,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u88 Z1216 88),Z5114,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2217,(R (R Z5798 u42 42) u106 106),Z2217,Z2217⟩,⟨Z3018,Z6934,Z3018,Z3018⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z4188,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨Z1388,(R Z5256 u84 84),Z1388,Z1388⟩,⟨Z2384,Z6054,Z2384,Z2384⟩,⟨Z3175,Z7147,Z3175,Z3175⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4488 u42 42) u106 106),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5504,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2570 113),Z6474,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3351,(R (R Z7470 u40 40) u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3658,Z7767,(R u65 Z63 65)⟩,⟨(R Z967 u84 84),Z4823,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1933,(R Z5714 u100 100),Z1933,Z1933⟩,⟨Z2860,Z6784,Z2860,Z2860⟩⟩,⟨⟨(R u15 Z302 15),Z3861,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1259 u17 17),Z5161,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2259,Z5833,Z2259,Z2259⟩,⟨Z3075,Z6997,Z3075,Z3075⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4230 u84 84),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1418 u12 12),(R (R Z5274 u84 84) u100 100),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6107,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3234 63),(R Z7305 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4572 u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5544 u42 42) u100 100) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2636 113),(R (R Z6576 u40 40) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3455,Z7604,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3721,(R (R Z7800 u40 40) u104 104),(R u65 Z128 65)⟩,⟨(R u22 Z1032 22),(R (R Z4884 u42 42) u106 106),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z1977,Z5749,Z1977,Z1977⟩,⟨(R u113 Z2943 113),Z6828,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3883,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1298,(R Z5208 u84 84),Z1298,Z1298⟩,⟨Z2326,Z5865,Z2326,Z2326⟩,⟨Z3107,Z7028,Z3107,Z3107⟩⟩,⟨⟨(R u76 Z606 76),(R (R Z4344 u42 42) u106 106),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R Z1471 u30 30),(R (R (R Z5295 u42 42) u84 84) u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2511 49),(R (R Z6266 u40 40) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3259 127),(R (R Z7370 u40 40) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4640,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1763 u106 106),(R (R Z5567 u42 42) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2678,(R (R Z6639 u40 40) u104 104),Z2678,Z2678⟩,⟨Z3512,Z7649,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3582,(R Z7680 u118 118),(R (R u1 Z18 1) u17 17)⟩,⟨(R u79 (R u76 Z791 76) 79),Z4712,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1832,Z5606,Z1832,Z1832⟩,⟨(R u22 Z2757 22),Z6721,(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R u65 Z226 65),Z3764,(R (R (R Z7830 u40 40) u104 104) u118 118),(R u65 Z226 65)⟩,⟨(R Z1154 u24 24),(R Z5071 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2125,(R Z5779 u100 100),Z2125,Z2125⟩,⟨Z2995,(R Z6881 u118 118),Z2995,Z2995⟩⟩,⟨⟨(R u65 Z437 65),(R Z4152 u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1363,(R Z5238 u84 84),Z1363,Z1363⟩,⟨Z2358,Z6006,Z2358,Z2358⟩,⟨(R u63 Z3137 63),Z7113,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4430 u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u94 Z1545 94),Z5462,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2541,(R (R Z6424 u40 40) u104 104),Z2541,Z2541⟩,⟨(R u127 Z3296 127),Z7433,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨Z35,Z3632,(R (R Z7750 u40 40) u104 104),Z35⟩,⟨Z925,(R Z4782 u84 84),Z925,Z925⟩,⟨Z1906,(R Z5663 u100 100),Z1906,Z1906⟩,⟨(R u63 Z2826 63),Z6767,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z282,Z3829,Z282,Z282⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z5125,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2224,Z5803,Z2224,Z2224⟩,⟨Z3042,Z6941,Z3042,Z3042⟩⟩,⟨⟨(R u76 Z486 76),(R Z4202 u84 84),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1393,(R (R (R Z5261 u42 42) u84 84) u106 106),Z1393,Z1393⟩,⟨Z2394,Z6066,Z2394,Z2394⟩,⟨(R Z3199 u30 30),(R (R (R Z7156 u40 40) u104 104) u118 118),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u94 Z705 94),Z4518,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R (R Z1627 u24 24) u30 30),Z5515,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2596 49),Z6536,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3392,Z7480,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3680,(R (R Z7777 u40 40) u104 104),(R u65 Z70 65)⟩,⟨(R u18 Z974 18),Z4834,(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1943,Z5723,Z1943,Z1943⟩,⟨(R (R Z2884 u24 24) u40 40),Z6790,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z328 79),Z3866,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1274,(R (R Z5173 u42 42) u106 106),Z1274,Z1274⟩,⟨Z2274,(R (R Z5843 u42 42) u106 106),Z2274,Z2274⟩,⟨Z3086,Z7004,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z556 79),(R Z4238 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u76 Z1426 76),(R (R (R Z5278 u42 42) u84 84) u106 106),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2476 u40 40),Z6132,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3247 63),(R (R Z7336 u40 40) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4588 u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5548 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2656,Z6600,Z2656,Z2656⟩,⟨Z3464,(R (R (R Z7616 u40 40) u104 104) u118 118),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z141,Z3729,(R Z7813 u118 118),Z141⟩,⟨Z1064,(R (R Z4888 u42 42) u106 106),Z1064,Z1064⟩,⟨(R Z2001 u40 40),(R (R (R Z5754 u42 42) u100 100) u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2953 113),Z6845,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z380,(R Z3984 u84 84),Z380,Z380⟩,⟨(R u18 Z1308 18),(R Z5213 u84 84),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2330,Z5871,Z2330,Z2330⟩,⟨Z3111,(R Z7032 u118 118),Z3111,Z3111⟩⟩,⟨⟨(R u76 Z610 76),Z4378,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R u94 Z1481 94),(R Z5301 u84 84),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6288 u118 118),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3264,(R (R (R Z7381 u40 40) u104 104) u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4654 u42 42) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1787,(R (R Z5571 u42 42) u106 106),Z1787,Z1787⟩,⟨(R (R Z2696 u84 84) u100 100),(R (R (R Z6646 u40 40) u104 104) u118 118),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3539,Z7657,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3593,Z7686,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4726,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1843 u40 40),(R Z5615 u100 100),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2767,Z6726,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z237 65),Z3773,(R Z7840 u118 118),(R u65 Z237 65)⟩,⟨(R u88 Z1161 88),Z5104,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2134 u106 106),(R Z5784 u100 100),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3006,Z6917,Z3006,Z3006⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4164 u42 42) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1370,(R Z5243 u84 84),Z1370,Z1370⟩,⟨Z2368,(R Z6022 u118 118),Z2368,Z2368⟩,⟨(R u127 Z3152 127),Z7132,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4450,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u94 (R Z1550 u86 86) 94),(R (R Z5474 u42 42) u106 106),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6444 u118 118),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R u127 Z3300 127),Z7450,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3639,Z7754,(R u1 Z39 1)⟩,⟨Z937,Z4815,Z937,Z937⟩,⟨Z1920,(R (R Z5680 u42 42) u106 106),Z1920,Z1920⟩,⟨(R u127 Z2841 127),Z6774,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z291,Z3842,Z291,Z291⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5148 u100 100),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2237,Z5812,Z2237,Z2237⟩,⟨(R u127 Z3051 127),(R (R Z6975 u40 40) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4214 u84 84) u100 100),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1398,(R Z5266 u84 84),Z1398,Z1398⟩,⟨(R Z2399 u106 106),(R (R Z6076 u40 40) u104 104),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u94 Z3210 94),Z7164,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u94 Z709 94),Z4538,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u94 (R u88 Z1643 88) 94),Z5529,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u113 Z2621 113),Z6548,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3397,(R (R Z7571 u40 40) u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3697,(R (R Z7781 u40 40) u104 104),(R u1 Z92 1)⟩,⟨(R u18 Z984 18),Z4855,(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z1959,(R (R Z5732 u42 42) u106 106),Z1959,Z1959⟩,⟨(R (R Z2906 u104 104) u118 118),Z6815,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u79 Z340 79),Z3875,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1286,(R (R Z5177 u42 42) u106 106),Z1286,Z1286⟩,⟨(R (R Z2289 u100 100) u106 106),(R (R Z5847 u42 42) u106 106),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3093,Z7012,Z3093,Z3093⟩⟩,⟨⟨(R u76 Z595 76),(R Z4246 u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1433,(R Z5282 u84 84),Z1433,Z1433⟩,⟨Z2492,(R (R Z6143 u40 40) u104 104),Z2492,Z2492⟩,⟨(R u127 Z3251 127),Z7342,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4604,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1735,Z5555,Z1735,Z1735⟩,⟨Z2666,(R Z6624 u118 118),Z2666,Z2666⟩,⟨Z3491,(R Z7625 u118 118),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z164,Z3739,(R (R Z7818 u40 40) u104 104),Z164⟩,⟨(R Z1071 u86 86),(R Z5058 u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2024 u104 104),(R Z5759 u100 100),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2961,Z6853,Z2961,Z2961⟩⟩,⟨⟨(R u88 Z391 88),Z4000,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1318,(R Z5224 u84 84),Z1318,Z1318⟩,⟨Z2341,Z5968,Z2341,Z2341⟩,⟨Z3115,(R (R Z7061 u40 40) u104 104),Z3115,Z3115⟩⟩,⟨⟨(R u76 Z614 76),Z4392,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1492,(R Z5309 u84 84),Z1492,Z1492⟩,⟨(R u113 Z2528 113),(R (R Z6322 u40 40) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3268 63),Z7391,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z758,(R (R Z4664 u42 42) u106 106),Z758,Z758⟩,⟨Z1809,Z5580,Z1809,Z1809⟩,⟨Z2700,(R (R Z6651 u40 40) u104 104),Z2700,Z2700⟩,⟨Z3553,Z7663,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,Z7738,(R u65 Z26 65)⟩,⟨(R u22 (R u18 Z876 18) 22),(R (R Z4761 u42 42) u106 106),(R u22 (R u18 Z876 18) 22),(R u22 (R u18 Z876 18) 22)⟩,⟨Z1885,(R (R Z5633 u42 42) u106 106),Z1885,Z1885⟩,⟨Z2774,Z6733,Z2774,Z2774⟩⟩,⟨⟨Z247,Z3799,(R Z7849 u118 118),Z247⟩,⟨Z1168,(R (R Z5108 u42 42) u106 106),Z1168,Z1168⟩,⟨Z2197,(R Z5788 u100 100),Z2197,Z2197⟩,⟨(R Z3014 u106 106),Z6927,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z455,Z4178,Z455,Z455⟩,⟨Z1381,(R (R Z5248 u84 84) u100 100),Z1381,Z1381⟩,⟨Z2377,Z6040,Z2377,Z2377⟩,⟨(R u127 Z3163 127),Z7140,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z689,Z4466,Z689,Z689⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5490 u42 42) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2549 49),(R (R Z6466 u40 40) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3320,(R Z7459 u118 118),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3645,Z7762,(R u18 (R u1 Z43 1) 18)⟩,⟨Z960,(R (R Z4819 u42 42) u106 106),Z960,Z960⟩,⟨Z1929,(R (R Z5691 u42 42) u106 106),Z1929,Z1929⟩,⟨(R u127 Z2850 127),Z6778,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z297 u86 86),Z3854,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1238,(R Z5154 u100 100),Z1238,Z1238⟩,⟨Z2242,(R (R Z5818 u42 42) u106 106),Z2242,Z2242⟩,⟨(R u127 Z3062 127),Z6992,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4222 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1405,(R (R (R (R Z5270 u42 42) u84 84) u100 100) u106 106),Z1405,Z1405⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6094 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u94 Z3219 94),Z7294,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z715,(R Z4560 u100 100),Z715,Z715⟩,⟨Z1659,(R (R Z5535 u42 42) u106 106),Z1659,Z1659⟩,⟨(R u113 Z2632 113),Z6566,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3418,(R (R Z7590 u40 40) u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3704,(R Z7794 u118 118),(R u65 Z117 65)⟩,⟨(R Z995 u24 24),(R (R (R Z4861 u42 42) u100 100) u106 106),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R (R Z1973 u104 104) u118 118),(R (R Z5736 u42 42) u106 106),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u49 Z2921 49),(R (R Z6822 u40 40) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3879,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1291,Z5188,Z1291,Z1291⟩,⟨Z2303,(R (R Z5851 u42 42) u106 106),Z2303,Z2303⟩,⟨Z3100,(R (R Z7018 u40 40) u104 104),Z3100,Z3100⟩⟩,⟨⟨(R u76 Z602 76),(R Z4332 u100 100),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1447,(R Z5290 u84 84),Z1447,Z1447⟩,⟨Z2503,(R Z6162 u118 118),Z2503,Z2503⟩,⟨(R u127 Z3255 127),Z7359,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4612,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1759 u100 100) u106 106),Z5561,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨Z2670,(R (R Z6631 u40 40) u104 104),Z2670,Z2670⟩,⟨Z3498,Z7644,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3747,(R (R Z7822 u40 40) u104 104),(R u76 Z178 76)⟩,⟨(R u22 (R u18 Z1082 18) 22),(R Z5062 u84 84),(R u22 (R u18 Z1082 18) 22),(R u22 (R u18 Z1082 18) 22)⟩,⟨Z2029,(R Z5766 u100 100),Z2029,Z2029⟩,⟨Z2978,(R (R Z6864 u40 40) u104 104),Z2978,Z2978⟩⟩,⟨⟨Z406,(R (R Z4022 u42 42) u106 106),Z406,Z406⟩,⟨(R u94 Z1326 94),(R (R (R Z5228 u42 42) u84 84) u106 106),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2345,Z5982,Z2345,Z2345⟩,⟨Z3119,Z7095,Z3119,Z3119⟩⟩,⟨⟨Z618,Z4408,Z618,Z618⟩,⟨(R u94 Z1529 94),Z5422,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2532 113),Z6348,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3272 63),(R Z7397 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4680,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1815 u100 100),Z5587,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2719 49),Z6672,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3563,(R (R Z7669 u40 40) u104 104),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3578,Z7675,(R u1 Z5 1)⟩,⟨(R u79 Z788 79),Z4700,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1826,Z5600,Z1826,Z1826⟩,⟨(R u113 Z2745 113),Z6713,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3761,(R (R Z7827 u40 40) u104 104),(R u1 Z213 1)⟩,⟨Z1129,(R Z5067 u84 84),Z1129,Z1129⟩,⟨(R Z2108 u42 42),(R (R (R Z5772 u42 42) u100 100) u106 106),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z2990 u42 42),Z6875,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u1 Z424 1),Z4138,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1341,(R Z5234 u84 84),Z1341,Z1341⟩,⟨Z2352,(R (R Z6002 u40 40) u104 104),Z2352,Z2352⟩,⟨Z3124,Z7104,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z645 79),Z4420,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u94 Z1538 94),Z5450,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u113 Z2537 113),Z6420,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3293 127),Z7429,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3618,(R Z7746 u118 118),(R u65 Z31 65)⟩,⟨(R u18 (R Z888 u17 17) 18),(R Z4775 u84 84),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1900,(R (R Z5656 u42 42) u106 106),Z1900,Z1900⟩,⟨(R u63 Z2815 63),Z6747,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u22 Z267 22),Z3826,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u88 Z1217 88),Z5116,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2218,(R (R Z5799 u42 42) u106 106),Z2218,Z2218⟩,⟨(R u63 Z3024 63),Z6936,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R Z4196 u84 84),(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1389,(R (R Z5258 u84 84) u100 100),Z1389,Z1389⟩,⟨Z2388,Z6056,Z2388,Z2388⟩,⟨Z3177,(R (R Z7152 u40 40) u104 104),Z3177,Z3177⟩⟩,⟨⟨(R Z697 u30 30),Z4500,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5510,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2575 113),Z6476,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3352,(R (R Z7471 u40 40) u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3660,(R Z7768 u118 118),(R u65 Z65 65)⟩,⟨Z969,Z4825,Z969,Z969⟩,⟨Z1934,(R Z5715 u100 100),Z1934,Z1934⟩,⟨(R Z2881 u24 24),(R (R Z6786 u40 40) u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z308 15),Z3862,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1260 u17 17),Z5164,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R (R Z2264 u12 12) u42 42),(R (R Z5838 u42 42) u106 106),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3079,Z6998,Z3079,Z3079⟩⟩,⟨⟨(R u79 Z550 79),(R Z4232 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1420 u12 12),(R (R Z5275 u84 84) u100 100),(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6120,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3237 63),Z7306,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4576 u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5545 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2645,Z6580,Z2645,Z2645⟩,⟨Z3456,(R (R Z7612 u40 40) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3722,(R (R (R Z7801 u40 40) u104 104) u118 118),(R u65 Z129 65)⟩,⟨Z1037,(R (R Z4885 u42 42) u106 106),Z1037,Z1037⟩,⟨Z1989,Z5750,Z1989,Z1989⟩,⟨(R u113 Z2946 113),Z6839,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3885,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u18 Z1302 18),(R Z5209 u84 84),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2327,Z5868,Z2327,Z2327⟩,⟨Z3108,(R Z7029 u118 118),Z3108,Z3108⟩⟩,⟨⟨(R u76 Z607 76),Z4356,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u94 Z1478 94),(R (R (R Z5296 u42 42) u84 84) u106 106),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2514 49),(R (R Z6267 u40 40) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3260 127),(R (R Z7378 u40 40) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4648,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1765,(R (R Z5568 u42 42) u106 106),Z1765,Z1765⟩,⟨Z2684,(R (R Z6640 u40 40) u104 104),Z2684,Z2684⟩,⟨Z3528,(R Z7650 u118 118),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3585,Z7681,(R u65 Z19 65)⟩,⟨(R u79 Z792 79),Z4716,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1833,(R Z5608 u100 100),Z1833,Z1833⟩,⟨(R u22 Z2762 22),Z6722,(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R u65 Z227 65),Z3765,(R (R Z7831 u40 40) u104 104),(R u65 Z227 65)⟩,⟨(R u88 Z1156 88),Z5088,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2130 u106 106),(R Z5780 u100 100),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2998,Z6886,Z2998,Z2998⟩⟩,⟨⟨(R u65 Z440 65),Z4156,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1364,(R Z5239 u84 84),Z1364,Z1364⟩,⟨Z2362,Z6008,Z2362,Z2362⟩,⟨(R u63 Z3139 63),Z7115,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4432 u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u94 (R Z1547 u86 86) 94),(R Z5464 u100 100),(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨(R u49 Z2542 49),Z6428,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3297 127),Z7444,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3633,(R (R Z7751 u40 40) u104 104),(R u1 Z36 1)⟩,⟨Z926,Z4799,Z926,Z926⟩,⟨Z1912,(R (R (R Z5665 u42 42) u100 100) u106 106),Z1912,Z1912⟩,⟨(R u127 Z2834 127),Z6769,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z284,Z3830,Z284,Z284⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R Z5131 u42 42) u106 106),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2231,Z5805,Z2231,Z2231⟩,⟨(R u127 Z3045 127),Z6943,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4204 u84 84),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1394,(R Z5263 u84 84),Z1394,Z1394⟩,⟨(R Z2395 u106 106),Z6068,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R Z3200 u30 30),(R (R Z7157 u40 40) u104 104),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z706,Z4520,Z706,Z706⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5522 u100 100),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 Z2597 49),(R (R Z6543 u40 40) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3393,(R Z7481 u118 118),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3683,(R (R Z7778 u40 40) u104 104),(R Z87 u82 82)⟩,⟨Z978,Z4838,Z978,Z978⟩,⟨Z1944,(R (R Z5725 u42 42) u106 106),Z1944,Z1944⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6791 u118 118),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z331 79),Z3868,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1282,(R (R Z5174 u42 42) u106 106),Z1282,Z1282⟩,⟨(R u76 Z2275 76),(R (R Z5844 u42 42) u106 106),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3087,Z7006,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z557 79),(R Z4240 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1427,(R Z5279 u84 84),Z1427,Z1427⟩,⟨Z2477,Z6136,Z2477,Z2477⟩,⟨(R u127 Z3248 127),Z7338,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4590,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1712,Z5551,Z1712,Z1712⟩,⟨Z2657,(R (R Z6603 u40 40) u104 104),Z2657,Z2657⟩,⟨Z3465,(R (R Z7617 u40 40) u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z160,Z3730,Z7814,Z160⟩,⟨Z1065,Z4898,Z1065,Z1065⟩,⟨(R Z2002 u40 40),(R Z5755 u100 100),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2955 113),(R Z6846 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u88 Z382 88),Z3992,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1311 u30 30),(R (R (R Z5215 u42 42) u84 84) u106 106),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2331,Z5956,Z2331,Z2331⟩,⟨Z3112,(R Z7034 u118 118),Z3112,Z3112⟩⟩,⟨⟨(R u76 Z611 76),(R Z4384 u100 100),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u94 Z1482 94),(R Z5303 u84 84),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2525 113),Z6304,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3265 63),(R (R Z7382 u40 40) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4656 u42 42) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1788,Z5573,Z1788,Z1788⟩,⟨(R (R Z2697 u84 84) u100 100),(R (R (R Z6647 u40 40) u104 104) u118 118),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3540,(R Z7658 u118 118),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3594,(R Z7687 u118 118),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4751 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1844 u40 40),(R (R Z5618 u42 42) u106 106),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u22 Z2768 22),Z6727,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u65 Z238 65),Z3774,(R Z7842 u118 118),(R u65 Z238 65)⟩,⟨(R u88 Z1162 88),(R Z5105 u100 100),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2135,(R Z5785 u100 100),Z2135,Z2135⟩,⟨Z3009,Z6920,Z3009,Z3009⟩⟩,⟨⟨(R u65 Z449 65),Z4168,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1371,(R Z5245 u84 84),Z1371,Z1371⟩,⟨(R Z2369 u42 42),(R Z6024 u118 118),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u127 Z3153 127),(R Z7135 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4454,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u94 (R Z1551 u86 86) 94),(R (R Z5481 u42 42) u106 106),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u49 Z2546 49),Z6448,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3316,(R Z7451 u118 118),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3641,(R Z7757 u118 118),(R u1 Z40 1)⟩,⟨(R Z938 u17 17),(R Z4816 u100 100),(R Z938 u17 17),(R Z938 u17 17)⟩,⟨Z1922,Z5683,Z1922,Z1922⟩,⟨(R u127 Z2846 127),Z6775,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z294 u86 86),Z3847,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R (R Z5150 u42 42) u100 100) u106 106),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2238,Z5813,Z2238,Z2238⟩,⟨(R u127 Z3056 127),Z6977,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4216 u84 84) u100 100),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1399,(R Z5267 u84 84),Z1399,Z1399⟩,⟨(R Z2400 u106 106),Z6078,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u94 Z3213 94),Z7166,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u94 Z711 94),Z4539,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u94 (R u88 Z1646 88) 94),Z5531,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u113 Z2622 113),Z6552,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3399,Z7573,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3699,Z7788,(R u1 Z104 1)⟩,⟨(R u18 Z985 18),Z4857,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1968,(R (R Z5733 u42 42) u106 106),Z1968,Z1968⟩,⟨Z2912,Z6817,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z341 79),Z3876,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1287,Z5183,Z1287,Z1287⟩,⟨Z2295,(R (R Z5848 u42 42) u106 106),Z2295,Z2295⟩,⟨Z3094,(R Z7014 u118 118),Z3094,Z3094⟩⟩,⟨⟨(R u76 Z599 76),(R Z4250 u84 84),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u76 Z1436 76),(R Z5283 u84 84),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2493,(R (R Z6144 u40 40) u104 104),Z2493,Z2493⟩,⟨(R u127 Z3252 127),Z7353,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4606,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1736 u42 42),Z5556,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2667,Z6628,Z2667,Z2667⟩,⟨Z3493,Z7626,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3742,(R (R Z7819 u40 40) u104 104),(R Z165 u12 12)⟩,⟨(R Z1072 u86 86),(R Z5059 u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2025 u104 104),(R Z5760 u100 100),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2965,(R Z6854 u118 118),Z2965,Z2965⟩⟩,⟨⟨(R u88 Z393 88),Z4007,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u94 Z1320 94),(R (R Z5225 u84 84) u100 100),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2342,Z5970,Z2342,Z2342⟩,⟨Z3116,(R Z7066 u118 118),Z3116,Z3116⟩⟩,⟨⟨(R u76 Z615 76),(R (R Z4396 u42 42) u106 106),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1493,(R Z5310 u84 84),Z1493,Z1493⟩,⟨(R u113 Z2529 113),(R (R Z6323 u40 40) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3269 63),Z7392,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4668 u42 42) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1812 u100 100),Z5581,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2701 49),(R (R Z6652 u40 40) u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3555,(R Z7665 u118 118),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3614,(R Z7739 u118 118),(R u65 Z27 65)⟩,⟨(R u22 (R u18 Z877 18) 22),(R Z4770 u84 84),(R u22 (R u18 Z877 18) 22),(R u22 (R u18 Z877 18) 22)⟩,⟨Z1892,(R (R Z5634 u42 42) u106 106),Z1892,Z1892⟩,⟨Z2806,Z6735,Z2806,Z2806⟩⟩,⟨⟨(R u22 Z250 22),Z3800,(R Z7851 u118 118),(R u22 Z250 22)⟩,⟨Z1171,Z5110,Z1171,Z1171⟩,⟨Z2203,(R (R Z5789 u42 42) u106 106),Z2203,Z2203⟩,⟨(R Z3015 u106 106),Z6929,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z459,Z4180,Z459,Z459⟩,⟨Z1382,(R Z5249 u84 84),Z1382,Z1382⟩,⟨Z2378,Z6042,Z2378,Z2378⟩,⟨(R u127 Z3164 127),(R Z7143 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4476 u100 100),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5491 u42 42) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R (R Z6467 u40 40) u104 104),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3324,(R (R Z7461 u40 40) u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3651,(R Z7764 u118 118),(R u1 Z44 1)⟩,⟨(R Z964 u84 84),Z4820,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1930,(R (R Z5692 u42 42) u106 106),Z1930,Z1930⟩,⟨(R u127 Z2852 127),Z6780,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z298 u86 86),Z3855,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1239,(R Z5156 u100 100),Z1239,Z1239⟩,⟨Z2247,(R (R Z5820 u42 42) u106 106),Z2247,Z2247⟩,⟨(R u127 Z3063 127),Z6993,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4224 u84 84),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1407,(R (R Z5271 u84 84) u100 100),Z1407,Z1407⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6096 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u94 Z3222 94),Z7295,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u94 Z716 94),(R (R (R Z4562 u42 42) u100 100) u106 106),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5538,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2633 113),Z6568,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3420,(R Z7595 u118 118),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3706,(R (R Z7797 u40 40) u104 104),(R u65 Z118 65)⟩,⟨Z1023,(R Z4866 u100 100),Z1023,Z1023⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R Z5737 u42 42) u106 106),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u49 Z2927 49),Z6824,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z349,Z3880,Z349,Z349⟩,⟨Z1292,Z5189,Z1292,Z1292⟩,⟨Z2304,(R (R Z5852 u42 42) u106 106),Z2304,Z2304⟩,⟨Z3101,(R (R Z7019 u40 40) u104 104),Z3101,Z3101⟩⟩,⟨⟨(R u76 Z603 76),Z4336,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R Z1468 u30 30),(R (R (R Z5292 u42 42) u84 84) u106 106),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R Z2504 u104 104),Z6168,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3256 127),(R (R Z7363 u40 40) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4624 u42 42) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1760 u100 100) u106 106),Z5563,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨Z2671,(R (R Z6632 u40 40) u104 104),Z2671,Z2671⟩,⟨Z3500,(R (R Z7645 u40 40) u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3756,(R (R Z7823 u40 40) u104 104),(R (R Z190 u84 84) u100 100)⟩,⟨(R u22 (R u18 Z1083 18) 22),(R (R Z5063 u84 84) u100 100),(R u22 (R u18 Z1083 18) 22),(R u22 (R u18 Z1083 18) 22)⟩,⟨Z2083,(R (R (R Z5768 u42 42) u100 100) u106 106),Z2083,Z2083⟩,⟨(R Z2986 u42 42),(R (R Z6865 u40 40) u104 104),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4024 u42 42) u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u94 Z1327 94),(R Z5229 u84 84),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2347,Z5984,Z2347,Z2347⟩,⟨Z3120,Z7097,Z3120,Z3120⟩⟩,⟨⟨(R u15 Z621 15),Z4410,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u94 Z1530 94),(R (R Z5424 u42 42) u106 106),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2533 113),Z6404,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3273 63),Z7411,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4688,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1817,(R (R Z5591 u42 42) u106 106),Z1817,Z1817⟩,⟨(R u113 Z2738 113),(R Z6684 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3572,(R (R Z7670 u40 40) u104 104),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3579,Z7678,(R u1 Z9 1)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4706,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1827,(R (R Z5601 u42 42) u106 106),Z1827,Z1827⟩,⟨(R Z2750 u118 118),Z6715,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u65 Z221 65),Z3762,(R (R (R Z7828 u40 40) u104 104) u118 118),(R u65 Z221 65)⟩,⟨(R Z1150 u24 24),(R Z5069 u84 84),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2109,(R (R (R Z5773 u42 42) u100 100) u106 106),Z2109,Z2109⟩,⟨(R Z2991 u42 42),(R Z6876 u118 118),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u1 Z426 1),Z4140,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1343,(R Z5236 u84 84),Z1343,Z1343⟩,⟨Z2356,(R (R Z6003 u40 40) u104 104),Z2356,Z2356⟩,⟨(R u63 Z3127 63),(R Z7105 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4422,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u94 Z1539 94),(R (R Z5457 u42 42) u106 106),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u113 Z2538 113),(R (R Z6422 u40 40) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3294 127),Z7431,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3619,(R (R Z7748 u40 40) u104 104),(R u65 Z32 65)⟩,⟨Z917,(R (R (R Z4777 u42 42) u84 84) u106 106),Z917,Z917⟩,⟨Z1901,Z5659,Z1901,Z1901⟩,⟨(R u63 Z2820 63),Z6764,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z275,Z3827,Z275,Z275⟩,⟨(R u88 Z1218 88),(R (R Z5120 u42 42) u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2219,(R (R Z5800 u42 42) u106 106),Z2219,Z2219⟩,⟨(R u63 Z3025 63),Z6937,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4198 u84 84),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1390,(R Z5259 u84 84),Z1390,Z1390⟩,⟨Z2389,Z6062,Z2389,Z2389⟩,⟨Z3194,(R (R Z7154 u40 40) u104 104),Z3194,Z3194⟩⟩,⟨⟨Z702,Z4504,Z702,Z702⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5512,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6488 u118 118),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3357,(R (R (R Z7472 u40 40) u104 104) u118 118),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3661,(R (R Z7769 u40 40) u104 104),(R u65 Z66 65)⟩,⟨(R u18 Z972 18),Z4827,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1941,(R (R Z5718 u42 42) u106 106),Z1941,Z1941⟩,⟨(R (R Z2882 u24 24) u40 40),Z6788,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z309 15),Z3863,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1262,(R (R Z5165 u42 42) u106 106),Z1262,Z1262⟩,⟨(R (R Z2265 u12 12) u42 42),(R (R Z5839 u42 42) u106 106),(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨Z3084,(R Z6999 u118 118),Z3084,Z3084⟩⟩,⟨⟨(R u79 Z551 79),(R Z4234 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u76 Z1423 76),(R (R Z5276 u84 84) u100 100),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2454,Z6124,Z2454,Z2454⟩,⟨(R u63 Z3238 63),(R (R Z7325 u40 40) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4580 u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5546 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2647,Z6584,Z2647,Z2647⟩,⟨Z3458,(R (R Z7613 u40 40) u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3725,(R (R Z7802 u40 40) u104 104),(R u65 Z130 65)⟩,⟨Z1038,(R (R Z4886 u42 42) u106 106),Z1038,Z1038⟩,⟨Z1993,Z5752,Z1993,Z1993⟩,⟨(R u113 Z2947 113),(R (R Z6841 u40 40) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3886,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u18 Z1303 18),(R Z5211 u84 84),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2328,Z5869,Z2328,Z2328⟩,⟨Z3109,Z7030,Z3109,Z3109⟩⟩,⟨⟨(R u76 Z608 76),Z4370,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u94 Z1479 94),(R (R (R Z5297 u42 42) u84 84) u106 106),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2515 49),(R (R Z6268 u40 40) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3261 127),(R (R Z7379 u40 40) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4650 u42 42) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1770,(R (R Z5569 u42 42) u106 106),Z1770,Z1770⟩,⟨(R Z2694 u100 100),(R (R Z6643 u40 40) u104 104),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3536,Z7651,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,(R Z7683 u118 118),(R u65 Z20 65)⟩,⟨(R u79 Z793 79),Z4720,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1834,(R (R (R Z5610 u42 42) u100 100) u106 106),Z1834,Z1834⟩,⟨(R u22 Z2763 22),Z6723,(R u22 Z2763 22),(R u22 Z2763 22)⟩⟩,⟨⟨(R u65 Z232 65),Z3769,(R (R (R Z7832 u40 40) u104 104) u118 118),(R u65 Z232 65)⟩,⟨(R u88 Z1158 88),(R (R Z5095 u42 42) u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2131 u106 106),(R Z5782 u100 100),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3002,(R (R Z6894 u40 40) u104 104),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z441 65),Z4160,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1366,(R (R (R Z5240 u42 42) u84 84) u106 106),Z1366,Z1366⟩,⟨Z2363,Z6012,Z2363,Z2363⟩,⟨(R u63 Z3140 63),(R Z7116 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4438,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u94 (R Z1548 u86 86) 94),(R (R (R Z5466 u42 42) u100 100) u106 106),(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨(R u49 Z2543 49),Z6432,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3298 127),(R (R Z7446 u40 40) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3635,(R (R (R Z7752 u40 40) u104 104) u118 118),(R u1 Z37 1)⟩,⟨Z934,(R (R Z4806 u42 42) u106 106),Z934,Z934⟩,⟨Z1918,(R Z5669 u100 100),Z1918,Z1918⟩,⟨(R u127 Z2837 127),Z6770,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z286,Z3831,Z286,Z286⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5141 u42 42) u106 106),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2235,Z5807,Z2235,Z2235⟩,⟨(R u127 Z3049 127),Z6945,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4206 u84 84),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1395,(R Z5264 u84 84),Z1395,Z1395⟩,⟨(R Z2396 u106 106),Z6070,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R Z3201 u30 30),Z7158,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u94 Z707 94),(R (R Z4526 u42 42) u106 106),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R Z1629 u30 30),(R (R Z5525 u42 42) u106 106),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2598 49),(R (R Z6544 u40 40) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3394,Z7482,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z88,Z3684,(R (R Z7779 u40 40) u104 104),Z88⟩,⟨Z979,(R (R Z4842 u42 42) u106 106),Z979,Z979⟩,⟨Z1955,Z5728,Z1955,Z1955⟩,⟨(R u88 Z2892 88),Z6792,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u79 Z334 79),Z3873,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1283,(R (R Z5175 u42 42) u106 106),Z1283,Z1283⟩,⟨(R u76 Z2278 76),(R (R Z5845 u42 42) u106 106),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3091,(R Z7007 u118 118),Z3091,Z3091⟩⟩,⟨⟨(R u76 Z593 76),(R Z4242 u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u76 Z1430 76),(R Z5280 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2478 u40 40),Z6140,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3249 127),Z7340,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4592,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1733 u42 42),(R (R Z5552 u42 42) u106 106),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2664,(R (R Z6604 u40 40) u104 104),Z2664,Z2664⟩,⟨Z3488,(R Z7621 u118 118),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3733,(R Z7815 u118 118),(R Z162 u12 12)⟩,⟨Z1069,Z4899,Z1069,Z1069⟩,⟨Z2015,(R Z5757 u100 100),Z2015,Z2015⟩,⟨(R u113 Z2956 113),(R (R Z6849 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u88 Z385 88),Z3994,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u94 Z1315 94),(R Z5218 u84 84),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2338,Z5959,Z2338,Z2338⟩,⟨Z3113,Z7035,Z3113,Z3113⟩⟩,⟨⟨(R u76 Z612 76),Z4388,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u94 Z1483 94),(R Z5307 u84 84),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2526 113),Z6310,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3266 63),Z7389,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4658 u42 42) u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1789,Z5576,Z1789,Z1789⟩,⟨(R (R Z2698 u84 84) u100 100),(R (R (R Z6648 u40 40) u104 104) u118 118),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3542,(R (R Z7660 u40 40) u104 104),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3595,(R (R Z7734 u40 40) u104 104),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4754,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1871,Z5623,Z1871,Z1871⟩,⟨(R u22 Z2769 22),Z6728,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u65 Z239 65),Z3793,(R Z7846 u118 118),(R u65 Z239 65)⟩,⟨(R u88 Z1165 88),Z5106,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2189,(R Z5786 u100 100),Z2189,Z2189⟩,⟨(R Z3012 u106 106),Z6923,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z450 65),Z4174,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1375,(R Z5246 u84 84),Z1375,Z1375⟩,⟨(R Z2373 u42 42),Z6028,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u127 Z3154 127),Z7136,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z669,Z4456,Z669,Z669⟩,⟨(R u94 (R Z1552 u86 86) 94),(R (R Z5488 u42 42) u106 106),(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨(R u49 Z2547 49),Z6456,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3317,(R (R Z7454 u40 40) u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3642,Z7760,(R u18 (R u1 Z41 1) 18)⟩,⟨(R Z940 u17 17),Z4817,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1923,(R (R Z5689 u42 42) u106 106),Z1923,Z1923⟩,⟨(R u127 Z2847 127),Z6776,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z295,Z3848,Z295,Z295⟩,⟨Z1235,(R Z5152 u100 100),Z1235,Z1235⟩,⟨Z2240,Z5814,Z2240,Z2240⟩,⟨(R u127 Z3057 127),Z6979,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z512,(R Z4218 u84 84),Z512,Z512⟩,⟨Z1401,(R (R Z5268 u84 84) u100 100),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6080,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3215,(R Z7170 u118 118),Z3215,Z3215⟩⟩,⟨⟨(R u94 Z713 94),Z4542,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z5532 u100 100),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u113 Z2623 113),(R Z6562 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3412,Z7575,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3701,(R Z7789 u118 118),(R u65 Z115 65)⟩,⟨(R u18 Z986 18),Z4858,(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z5734 u42 42) u106 106),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u49 Z2914 49),Z6819,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3877,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1288,Z5185,Z1288,Z1288⟩,⟨Z2300,(R (R Z5849 u42 42) u106 106),Z2300,Z2300⟩,⟨Z3096,(R (R Z7016 u40 40) u104 104),Z3096,Z3096⟩⟩,⟨⟨(R u76 Z600 76),(R Z4252 u84 84),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u76 Z1439 76),(R Z5284 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2501 u104 104),Z6148,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3253 127),(R (R Z7355 u40 40) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4608,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1737 u42 42),Z5558,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2668,(R (R Z6629 u40 40) u104 104),Z2668,Z2668⟩,⟨Z3495,Z7631,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3745,(R (R Z7820 u40 40) u104 104),(R Z167 u12 12)⟩,⟨(R Z1074 u86 86),(R Z5060 u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2027 u104 104),(R (R (R Z5761 u42 42) u100 100) u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2966,(R (R Z6856 u40 40) u104 104),Z2966,Z2966⟩⟩,⟨⟨(R u88 Z396 88),(R Z4012 u100 100),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u94 Z1321 94),(R Z5226 u84 84),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2343,Z5979,Z2343,Z2343⟩,⟨Z3117,(R (R Z7075 u40 40) u104 104),Z3117,Z3117⟩⟩,⟨⟨(R u76 Z616 76),Z4404,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1499,(R Z5311 u84 84),Z1499,Z1499⟩,⟨(R u113 Z2530 113),Z6328,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3270 63),(R Z7395 u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4672 u42 42) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1813 u100 100),Z5583,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2706 49),Z6656,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3559,(R (R Z7667 u40 40) u104 104),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3615,(R (R Z7741 u40 40) u104 104),(R u65 Z28 65)⟩,⟨(R u18 Z878 18),(R Z4771 u84 84),(R u18 Z878 18),(R u18 Z878 18)⟩,⟨Z1894,(R (R Z5635 u42 42) u106 106),Z1894,Z1894⟩,⟨(R u63 Z2808 63),Z6736,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u22 Z261 22),Z3810,(R Z7852 u118 118),(R u22 Z261 22)⟩,⟨Z1174,Z5111,Z1174,Z1174⟩,⟨Z2212,(R (R Z5796 u42 42) u106 106),Z2212,Z2212⟩,⟨(R Z3016 u106 106),(R Z6930 u118 118),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z465,Z4184,Z465,Z465⟩,⟨Z1383,(R (R (R Z5251 u42 42) u84 84) u106 106),Z1383,Z1383⟩,⟨Z2382,Z6050,Z2382,Z2382⟩,⟨(R u127 Z3165 127),Z7144,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z694 u30 30),Z4480,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5492 u42 42) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R (R Z6468 u40 40) u104 104),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3325,(R (R Z7468 u40 40) u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3654,Z7765,(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z965 u84 84),Z4821,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1931,(R Z5708 u100 100),Z1931,Z1931⟩,⟨Z2855,Z6781,Z2855,Z2855⟩⟩,⟨⟨(R Z299 u86 86),Z3858,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1247,(R (R Z5158 u42 42) u106 106),Z1247,Z1247⟩,⟨Z2248,(R (R Z5821 u42 42) u106 106),Z2248,Z2248⟩,⟨Z3068,(R (R Z6994 u40 40) u104 104),Z3068,Z3068⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R (R Z4226 u42 42) u84 84) u106 106),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1409,(R (R Z5272 u84 84) u100 100),Z1409,Z1409⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6098,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3224 u118 118),(R (R Z7300 u40 40) u104 104),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u94 Z717 94),(R (R (R Z4564 u42 42) u100 100) u106 106),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5539,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2634 113),(R (R Z6574 u40 40) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3451,Z7596,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3716,(R (R Z7798 u40 40) u104 104),(R u65 Z126 65)⟩,⟨(R u22 Z1025 22),(R (R Z4869 u42 42) u106 106),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z1975 u118 118),Z5747,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u49 Z2932 49),Z6826,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z353,Z3881,Z353,Z353⟩,⟨(R u18 Z1296 18),Z5190,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2316,Z5858,Z2316,Z2316⟩,⟨Z3105,(R (R (R Z7020 u40 40) u104 104) u118 118),Z3105,Z3105⟩⟩,⟨⟨(R u76 Z604 76),(R (R Z4342 u42 42) u106 106),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R Z1469 u30 30),(R (R (R Z5293 u42 42) u84 84) u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2505 u104 104),Z6244,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3257 127),Z7367,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4628,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1761 u100 100),Z5565,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2672,(R (R Z6635 u40 40) u104 104),Z2672,Z2672⟩,⟨Z3505,Z7647,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z194,Z3758,(R (R Z7824 u40 40) u104 104),Z194⟩,⟨(R u22 Z1086 22),(R Z5064 u84 84),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R Z2104 u42 42),(R (R (R Z5769 u42 42) u100 100) u106 106),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2987,(R (R Z6866 u40 40) u104 104),Z2987,Z2987⟩⟩,⟨⟨(R u1 Z411 1),(R Z4122 u84 84),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1330,(R Z5230 u84 84),Z1330,Z1330⟩,⟨Z2348,Z5990,Z2348,Z2348⟩,⟨Z3121,Z7098,Z3121,Z3121⟩⟩,⟨⟨(R u15 Z622 15),Z4412,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u94 Z1532 94),Z5432,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u113 Z2534 113),Z6410,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3274 63),(R (R Z7416 u40 40) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4694,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1820,Z5594,Z1820,Z1820⟩,⟨(R u113 Z2739 113),Z6688,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3574,(R (R (R Z7671 u40 40) u104 104) u118 118),Z3574,Z3574⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36607 ok36607)
