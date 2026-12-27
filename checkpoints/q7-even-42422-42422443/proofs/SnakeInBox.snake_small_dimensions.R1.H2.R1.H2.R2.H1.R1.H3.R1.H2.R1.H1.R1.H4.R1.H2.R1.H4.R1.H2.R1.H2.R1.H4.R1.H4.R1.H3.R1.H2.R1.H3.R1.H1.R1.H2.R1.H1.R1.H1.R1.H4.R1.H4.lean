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
private def s27995 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 783715955829489692) (lf 57349) (lf 57349)) (node (lf 7181131819) (lf 113254932742184) (lf 7181131819) (lf 7181131819)) (node (lf 118211661586583) (lf 9002758780282980319240) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880247) (lf 1098997064119549988) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731907717) (lf 1135002774548742190) (lf 9731907717) (lf 9731907717)) (node (lf 64324987297813) (lf 9298086853637220974644) (lf 64324987297813) (lf 64324987297813)) (node (lf 139103322218715) (lf 1044912086343516172) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023663) (lf 127554758180906) (lf 2023663) (lf 2023663))) (node (node (lf 5570207763) (lf 1117005970372755534) (lf 5570207763) (lf 5570207763)) (node (lf 5167980613) (lf 9127583752) (lf 5167980613) (lf 5167980613)) (node (lf 134155989721284) (lf 945837291111481364) (lf 134155989721284) (lf 134155989721284)) (node (lf 3375413) (lf 127550597431352) (lf 3375413) (lf 3375413))) (node (node (lf 86322065875085) (lf 8264925057125391384604) (lf 86322065875085) (lf 86322065875085)) (node (lf 121509793849541) (lf 14966882372) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194319) (lf 11140382756) (lf 16175194319) (lf 16175194319)) (node (lf 3228003) (lf 1044950569519480914) (lf 3228003) (lf 3228003)))) (node (node (node (lf 1597575) (lf 95668450738216) (lf 1597575) (lf 1597575)) (node (lf 164933992218636) (lf 1008923970718318632) (lf 164933992218636) (lf 164933992218636)) (node (lf 66526963769417) (lf 990866690986672136) (lf 66526963769417) (lf 66526963769417)) (node (lf 113643749955258445145505848) (lf 8560090982201348735014) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1155085) (lf 1080962877555081268) (lf 1155085) (lf 1155085)) (node (lf 100617260679318) (lf 1080963973643829302) (lf 100617260679318) (lf 100617260679318)) (node (lf 778327) (lf 8560054939110678544396) (lf 778327) (lf 778327)) (node (lf 3482023) (lf 107764085456946) (lf 3482023) (lf 3482023))) (node (node (lf 12147925139) (lf 1135043458626453624) (lf 12147925139) (lf 12147925139)) (node (lf 127007486173319) (lf 122605478903828) (lf 127007486173319) (lf 127007486173319)) (node (lf 1908841) (lf 7305712375291212873748) (lf 1908841) (lf 1908841)) (node (lf 3178821) (lf 7969939303522319876164) (lf 3178821) (lf 3178821))) (node (node (lf 1269911) (lf 1080949679992668188) (lf 1269911) (lf 1269911)) (node (lf 999912930287337614) (lf 14496292952) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175186152) (lf 882803388063301668) (lf 16175186152) (lf 16175186152)) (lf 3506545))) (node (node (node (lf 4630683653) (lf 117660831105064) (lf 4630683653) (lf 4630683653)) (node (lf 1071952929991475342) (lf 8264952088618760306734) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 138003542139035) (lf 9127690248) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980599019) (lf 115459861659686) (lf 16980599019) (lf 16980599019))) (node (node (lf 918820095555379338) (lf 1080971125167358006) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12550824091) (lf 1080981565829988424) (lf 12550824091) (lf 12550824091)) (node (lf 876647) (lf 882782500026875916) (lf 876647) (lf 876647)) (node (lf 3391773) (lf 891820483057057848) (lf 3391773) (lf 3391773))) (node (node (lf 14429905047) (lf 6641611572038928285712) (lf 14429905047) (lf 14429905047)) (node (lf 12101532535098123534344) (lf 122609640030244) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1117024664621465828) (lf 7748515297854340235284) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3359055) (lf 127556637229126) (lf 3359055) (lf 3359055))) (node (node (lf 1466531) (lf 819750793317302312) (lf 1466531) (lf 1466531)) (node (lf 5973368901) (lf 5460866824533992112136) (lf 5973368901) (lf 5973368901)) (node (lf 9224480056519836713138) (lf 134148203675684) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3473789))) (node (node (node (lf 13355786375) (lf 95668450951214) (lf 13355786375) (lf 13355786375)) (node (lf 133602945179827) (lf 963869282075738164) (lf 133602945179827) (lf 133602945179827)) (node (lf 8389369947) (lf 81373255860236) (lf 8389369947) (lf 8389369947)) (node (lf 14020102025498824900700) (lf 972870983906426922) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 13892706439) (lf 119859854393416) (lf 13892706439) (lf 13892706439)) (node (lf 2072733) (lf 9150666036628746534988) (lf 2072733) (lf 2072733)) (node (lf 1597603) (lf 8117540246923703418892) (lf 1597603) (lf 1597603)) (node (lf 3211559) (lf 14496235576) (lf 3211559) (lf 3211559))) (node (node (lf 10537361547) (lf 8855446040869469945872) (lf 10537361547) (lf 10537361547)) (node (lf 8043708269824413548682) (lf 1004418177570586674) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584194667) (lf 8560235087493820203028) (lf 7584194667) (lf 7584194667)) (node (lf 3359067) (lf 134154512400466) (lf 3359067) (lf 3359067))) (node (node (lf 1035927981061849222) (lf 1135006070465789992) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6241689621) (lf 882780298319003656) (lf 6241689621) (lf 6241689621)) (node (lf 1135043461982863588) (lf 13556596772) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 810737552788455440)))) (node (node (node (node (lf 90119) (lf 819744752848519196) (lf 90119) (lf 90119)) (node (lf 837765199679471754) (lf 131948912115752) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 9076798002144061472918) (lf 93467615510536) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9150697582724241866934) (lf 127550597431332) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5033271307) (lf 837768497676632116) (lf 5033271307) (lf 5033271307)) (node (lf 134702322573461) (lf 9298122882434240004148) (lf 134702322573461) (lf 134702322573461)) (node (lf 139103053766813) (lf 747674507715854348) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067569) (lf 8560262121186212380714) (lf 8658067569) (lf 8658067569))) (node (node (lf 12013707411) (lf 1080981571400237142) (lf 12013707411) (lf 12013707411)) (node (lf 1026932878448541828) (lf 122604674187272) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047274535) (lf 81371108507668) (lf 7047274535) (lf 7047274535)) (node (lf 3506487) (lf 108864805060676) (lf 3506487) (lf 3506487))) (node (node (lf 10537312397) (lf 7600869292068403839004) (lf 10537312397) (lf 10537312397)) (node (lf 120960038027460) (lf 122608700719172) (lf 120960038027460) (lf 120960038027460)) (node (lf 16040911055) (lf 91266713174052) (lf 16040911055) (lf 16040911055)) (node (lf 3178857) (lf 9003002018643323879512) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1335443) (lf 100066497314856) (lf 1335443) (lf 1335443)) (node (lf 11142328850567594852366) (lf 1008926169741606952) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 136354476007638) (lf 7305793433487435923464) (lf 136354476007638) (lf 136354476007638)) (node (lf 136905775456473) (lf 972868784883171366) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5167521805) (lf 1135006070465912884) (lf 5167521805) (lf 5167521805)) (node (lf 31339772813353) (lf 1080966172667084858) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827031) (lf 9395699724) (lf 1827031) (lf 1827031)) (node (lf 3260681) (lf 118759201898546) (lf 3260681) (lf 3260681))) (node (node (lf 810733704834072708) (lf 7526974222785304559632) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1035945575395639430) (lf 1004413777510744084) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66528037642313) (lf 8117369114535909539860) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162439) (lf 9002956971651933814852) (lf 3162439) (lf 3162439))) (node (node (lf 1826967) (lf 7896125283639350624284) (lf 1826967) (lf 1826967)) (node (lf 1728595) (lf 15570108511) (lf 1728595) (lf 1728595)) (node (lf 7986896947) (lf 945853783786012708) (lf 7986896947) (lf 7986896947)) (lf 3277175))) (node (node (node (lf 13221568645) (lf 123158389325864) (lf 13221568645) (lf 13221568645)) (node (lf 1974417) (lf 819754093060210740) (lf 1974417) (lf 1974417)) (node (lf 138003407790235) (lf 945830695786921992) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846315707) (lf 11140956198) (lf 16846315707) (lf 16846315707))) (node (node (lf 1140973579) (lf 918841538850160698) (lf 1140973579) (lf 1140973579)) (node (lf 16845856923) (lf 1080987063388209224) (lf 16845856923) (lf 16845856923)) (node (lf 1990885) (lf 891789699281633292) (lf 1990885) (lf 1990885)) (node (lf 3359007) (lf 972885277557686328) (lf 3359007) (lf 3359007))) (node (node (lf 14563844233) (lf 7600869285471334072336) (lf 14563844233) (lf 14563844233)) (node (lf 58829979639883) (lf 1004410480183771174) (lf 58829979639883) (lf 58829979639883)) (node (lf 136355549880548) (lf 882786898073387028) (lf 136355549880548) (lf 136355549880548)) (node (lf 3490127) (lf 115462277578826) (lf 3490127) (lf 3490127))) (node (node (lf 3557072901) (lf 1116988373152940072) (lf 3557072901) (lf 3557072901)) (node (lf 7852499027) (lf 7969624018563054534664) (lf 7852499027) (lf 7852499027)) (node (lf 68727597867109) (lf 945863679390810148) (lf 68727597867109) (lf 68727597867109)) (lf 3383707))) (node (node (node (lf 13355901063) (lf 927837191689322542) (lf 13355901063) (lf 13355901063)) (node (lf 8929061900174174208146) (lf 1116991671688036404) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 68725718605853) (lf 9002677717688710758412) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980549853) (lf 1098971775351849002) (lf 16980549853) (lf 16980549853))) (node (node (lf 10035172900632860393480) (lf 138551552344136) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 516151) (lf 9298167939321234718810) (lf 516151) (lf 516151)) (node (lf 7852597349) (lf 8560280119092047478796) (lf 7852597349) (lf 7852597349)) (node (lf 3391789) (lf 16375513144) (lf 3391789) (lf 3391789))) (node (node (lf 14698111123) (lf 819740897712603164) (lf 14698111123) (lf 14698111123)) (node (lf 1679437) (lf 122608700391480) (lf 1679437) (lf 1679437)) (node (lf 8389533805) (lf 8560262109091584475156) (lf 8389533805) (lf 8389533805)) (node (lf 3490139) (lf 134154915053656) (lf 3490139) (lf 3490139))) (node (node (lf 57727112241189) (lf 963870381587218472) (lf 57727112241189) (lf 57727112241189)) (node (lf 12544308438262711205908) (lf 945830694041714696) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 1135041812513980596) (lf 14764703780) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 878304191582781456)))) (node (node (node (node (lf 1106053) (lf 918841536836894748) (lf 1106053) (lf 1106053)) (node (lf 8633913991695749628042) (lf 963882476215304232) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5973401673) (lf 7748434226463977652232) (lf 5973401673) (lf 5973401673)) (node (lf 70926621122617) (lf 93469628776486) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 11476770955) (lf 927848737702264884) (lf 11476770955) (lf 11476770955)) (node (lf 31339772796967) (lf 9298140896832749518900) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103053652125) (lf 747674511205515276) (lf 139103053652125) (lf 139103053652125)) (node (lf 8657969249) (lf 1044928579286925354) (lf 8657969249) (lf 8657969249))) (node (node (lf 12013756563) (lf 1080983770423492698) (lf 12013756563) (lf 12013756563)) (node (lf 47834058006599) (lf 122604942196748) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577798375) (lf 7748380189865518874644) (lf 16577798375) (lf 16577798375)) (node (lf 3326265) (lf 8117477227315245695044) (lf 3326265) (lf 3326265))) (node (node (lf 990878240020267148) (lf 9150395794262824747036) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 990904631520952460) (lf 1004418178912763974) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1974385) (lf 882798990016725028) (lf 1974385) (lf 1974385)) (node (lf 3195245) (lf 9003056064037875679324) (lf 3195245) (lf 3195245)))) (node (node (node (lf 872488965) (lf 4832165923) (lf 872488965) (lf 872488965)) (node (lf 16040452267) (lf 1080987063388209192) (lf 16040452267) (lf 16040452267)) (node (lf 67626072694859) (lf 9002893888271801679880) (lf 67626072694859) (lf 67626072694859)) (node (lf 136905708339416) (lf 1098969576328593446) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 112710479093899) (lf 107214598111286) (lf 112710479093899) (lf 112710479093899)) (node (lf 11511308765289750364200) (lf 981896874993221704) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 12986944728738600517664) (lf 76973062160396) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3408145) (lf 134152364916786) (lf 3408145) (lf 3408145))) (node (node (lf 1237139) (lf 819734300642836496) (lf 1237139) (lf 1237139)) (node (lf 40136939708425) (lf 1099000914557960212) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807751488355205487820840) (lf 882786895388934164) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3342663) (lf 990899677409542212) (lf 3342663) (lf 3342663))) (node (node (lf 6509830173) (lf 9150503880653881835548) (lf 6509830173) (lf 6509830173)) (node (lf 7718264915) (lf 1826924) (lf 7718264915) (lf 7718264915)) (node (lf 16846332147) (lf 97863783039012) (lf 16846332147) (lf 16846332147)) (lf 3506553))) (node (node (node (lf 882786900221427845) (lf 136352529055784) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 30240126951443) (lf 837768491569725492) (lf 30240126951443) (lf 30240126951443)) (node (lf 9224371956933029609626) (lf 8560280116893024223240) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9298289549712696230074) (lf 972868786225610790) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5301985295) (lf 1008913531397734458) (lf 5301985295) (lf 5301985295)) (node (lf 1532085) (lf 1135039055815114824) (lf 1532085) (lf 1532085)) (node (lf 1990887) (lf 115458116829196) (lf 1990887) (lf 1990887)) (node (lf 3522847) (lf 1098986069003108408) (lf 3522847) (lf 3522847))) (node (node (lf 14496743560) (lf 9150395787665754980368) (lf 14496743560) (lf 14496743560)) (node (lf 99740291179273090748661770) (lf 122606955462698) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7181262891) (lf 115458653700116) (lf 7181262891) (lf 7181262891)) (node (lf 3424597) (lf 8117513259410799607882) (lf 3424597) (lf 3424597))) (node (node (lf 30239321546759) (lf 98960878764072) (lf 30239321546759) (lf 30239321546759)) (node (lf 7852417045) (lf 6124985639985762959368) (lf 7852417045) (lf 7852417045)) (node (lf 8121131061) (lf 107759387836452) (lf 8121131061) (lf 8121131061)) (lf 3506559))) (node (node (node (lf 40134926016521) (lf 981880387217866798) (lf 40134926016521) (lf 40134926016521)) (node (lf 31339638579221) (lf 8043699249423435006004) (lf 31339638579221) (lf 31339638579221)) (node (lf 68725987057741) (lf 76969572335628) (lf 68725987057741) (lf 68725987057741)) (node (lf 1056879) (lf 882798992701292586) (lf 1056879) (lf 1056879))) (node (node (lf 1224996691971768328) (lf 1008918479804039244) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 581699) (lf 122604673597448) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 1098955282677858316) (lf 7315693637) (lf 7315693637)) (node (lf 3408175) (lf 115455969345592) (lf 3408175) (lf 3408175))) (node (node (lf 1286173) (lf 927827290380107804) (lf 1286173) (lf 1286173)) (node (lf 59929625469003) (lf 122609640030264) (lf 59929625469003) (lf 59929625469003)) (node (lf 1957999) (lf 9003001981259928535060) (lf 1957999) (lf 1957999)) (node (lf 3408225) (lf 15570141288) (lf 3408225) (lf 3408225))) (node (node (lf 31338833158153) (lf 1135007169977434152) (lf 31338833158153) (lf 31338833158153)) (node (lf 65426915254343) (lf 74774038741000) (lf 65426915254343) (lf 65426915254343)) (node (lf 8121147447) (lf 972892974139195428) (lf 8121147447) (lf 8121147447)) (lf 963877532305375248)))) (node (node (node (node (lf 1597573) (lf 1008913529384468508) (lf 1597573) (lf 1597573)) (node (lf 7315169293) (lf 1117004865827602472) (lf 7315169293) (lf 7315169293)) (node (lf 66526426882121) (lf 891787497708126216) (lf 66526426882121) (lf 66526426882121)) (node (lf 66527500640313) (lf 97867675353126) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 11476885643) (lf 1008905279020367907) (lf 11476885643) (lf 11476885643)) (node (lf 93696104730989123407757334) (lf 9150666023434607001652) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1135028616763637916) (lf 7305676342096147333132) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3219847) (lf 972875381952938034) (lf 3219847) (lf 3219847))) (node (node (lf 3556941843) (lf 1117015865977405536) (lf 3556941843) (lf 3556941843)) (node (lf 98531217785703672605851654) (lf 14966423564) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911015) (lf 93468420816916) (lf 16040911015) (lf 16040911015)) (node (lf 3506491) (lf 120959433146436) (lf 3506491) (lf 3506491))) (node (node (lf 221207) (lf 7527109337371195686940) (lf 221207) (lf 221207)) (node (lf 12322920488879339945998) (lf 122609103372362) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1657395039200723052) (lf 972870983906312228) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3408241))) (node (node (node (lf 1409392645) (lf 112163272884264) (lf 1409392645) (lf 1409392645)) (node (lf 96218744414351) (lf 1135039055815114792) (lf 96218744414351) (lf 96218744414351)) (node (lf 138003542139091) (lf 115457848393736) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615675) (lf 8560172046994641551398) (lf 8389615675) (lf 8389615675))) (node (node (lf 112710479093893) (lf 981884785264377910) (lf 112710479093893) (lf 112710479093893)) (node (lf 11585104751532957909034) (lf 1135019264605519944) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123709958095064) (lf 7748515293456293724172) (lf 123709958095064) (lf 123709958095064)) (node (lf 3522833) (lf 8117540267814424346674) (lf 3522833) (lf 3522833))) (node (node (lf 12282159251) (lf 1008885487810969616) (lf 12282159251) (lf 12282159251)) (node (lf 57730333745221) (lf 122608700391460) (lf 57730333745221) (lf 57730333745221)) (node (lf 108807751488355205353373736) (lf 990873288056438804) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3391821) (lf 1098986069003436100) (lf 3391821) (lf 3391821))) (node (node (lf 352291) (lf 8855446047466539712540) (lf 352291) (lf 352291)) (node (lf 1089988771729391762) (lf 1004421478253002834) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880243) (lf 118753161838628) (lf 16577880243) (lf 16577880243)) (lf 3375485))) (node (node (node (lf 4765048839) (lf 878300895061114926) (lf 4765048839) (lf 4765048839)) (node (lf 92487031301390908245950482) (lf 9150422829054728552500) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53332555817037) (lf 1098953083654602760) (lf 53332555817037) (lf 53332555817037)) (node (lf 14020102025499227619436) (lf 801734195918815274) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 13892722831) (lf 1135014320964337722) (lf 13892722831) (lf 13892722831)) (node (lf 16980074677) (lf 8265123241897275113548) (lf 16980074677) (lf 16980074677)) (node (lf 1925315) (lf 9396125708) (lf 1925315) (lf 1925315)) (node (lf 3260709) (lf 1098987168514752568) (lf 3260709) (lf 3260709))) (node (node (lf 3959660571) (lf 1116971880478736400) (lf 3959660571) (lf 3959660571)) (node (lf 113813212455051) (lf 122607492333618) (lf 113813212455051) (lf 113813212455051)) (node (lf 16846250155) (lf 9932996628) (lf 16846250155) (lf 16846250155)) (node (lf 3408215) (lf 118761349382226) (lf 3408215) (lf 3408215))) (node (node (lf 100617059360903) (lf 981883680853491752) (lf 100617059360903) (lf 100617059360903)) (node (lf 7852466245) (lf 7748299118475156291592) (lf 7852466245) (lf 7852466245)) (node (lf 136905641320629) (lf 990900775847247908) (lf 136905641320629) (lf 136905641320629)) (lf 89619861667856))) (node (node (node (lf 9740205152082650513412) (lf 1080959579020197934) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 64324987412501) (lf 9298077846437966217268) (lf 64324987412501) (lf 64324987412501)) (node (lf 6241755165) (lf 9395535884) (lf 6241755165) (lf 6241755165)) (node (lf 115457138689183988937637950) (lf 111062083518506) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 9731940489) (lf 963883583041880142) (lf 9731940489) (lf 9731940489)) (node (lf 1630403) (lf 882780300131205128) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 81367618846740) (lf 6778560549) (lf 6778560549)) (node (lf 3162419) (lf 118754504278072) (lf 3162419) (lf 3162419))) (node (node (lf 10478164982626875818004) (lf 1116978477548240924) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 51132458639373) (lf 134155384815672) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584210991) (lf 765703198936973348) (lf 7584210991) (lf 7584210991)) (node (lf 3514795) (lf 972892975481421906) (lf 3514795) (lf 3514795))) (node (node (lf 10920940896786378424328) (lf 1080966172666970152) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 135804250415315) (lf 91268592222216) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712130791) (lf 1098993765584617508) (lf 16712130791) (lf 16712130791)) (lf 1116999919636250640))))) (node (node (node (node (node (lf 90117) (lf 878297595318222876) (lf 90117) (lf 90117)) (node (lf 102816082649227) (lf 117653516124200) (lf 102816082649227) (lf 102816082649227)) (node (lf 135804116066455) (lf 765686707202113544) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781975) (lf 1044956066809085988) (lf 16577781975) (lf 16577781975))) (node (node (lf 79174032212100) (lf 1135014320159031342) (lf 79174032212100) (lf 79174032212100)) (node (lf 11363716797751741530132) (lf 8043744285419708792884) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 123709890977949) (lf 76973061996556) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023647) (lf 11409391658) (lf 2023647) (lf 2023647))) (node (node (lf 5570453523) (lf 1135020368882270286) (lf 5570453523) (lf 5570453523)) (node (lf 97926681079912863791333380) (lf 14966390792) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 972858889278357524) (lf 1892455) (lf 1892455)) (node (lf 3359031) (lf 1099005860212703288) (lf 3359031) (lf 3359031))) (node (node (lf 10537361557) (lf 6862999529118679597084) (lf 10537361557) (lf 10537361557)) (node (lf 112713566560397) (lf 1004418178778546244) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194287) (lf 945847186716147748) (lf 16175194287) (lf 16175194287)) (node (lf 3260771) (lf 9003056058540317540434) (lf 3260771) (lf 3260771)))) (node (node (node (lf 1204363) (lf 107214061027368) (lf 1204363) (lf 1204363)) (node (lf 1433647) (lf 1080981565829988392) (lf 1433647) (lf 1433647)) (node (lf 15101272279) (lf 1044909887320424456) (lf 15101272279) (lf 15101272279)) (node (lf 113643749955257345633878072) (lf 882796790993584166) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1140957189) (lf 1080971125033140276) (lf 1140957189) (lf 1140957189)) (node (lf 135252212596902) (lf 1135007169977581622) (lf 135252212596902) (lf 135252212596902)) (node (lf 778319) (lf 9002776796880513089548) (lf 778319) (lf 778319)) (node (lf 3383707) (lf 9002893911361545863218) (lf 3383707) (lf 3383707))) (node (node (lf 10537312389) (lf 702640709391581200) (lf 10537312389) (lf 10537312389)) (node (lf 1035945575865442498) (lf 747678908379611156) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 66528037642343) (lf 97866467393556) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195205) (lf 8117513256112264724548) (lf 3195205) (lf 3195205))) (node (node (lf 1269903) (lf 1116978477548503068) (lf 1269903) (lf 1269903)) (node (lf 1071978770998050958) (lf 14967046232) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1990771) (lf 891810587452260388) (lf 1990771) (lf 1990771)) (lf 3539313))) (node (node (node (lf 4630814725) (lf 119857706909736) (lf 4630814725) (lf 4630814725)) (node (lf 1433745) (lf 9150395804158429397038) (lf 1433745) (lf 1433745)) (node (lf 138003407855819) (lf 134149546344456) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599003) (lf 118758396592166) (lf 16980599003) (lf 16980599003))) (node (node (lf 918820095354028164) (lf 1135007172595253302) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 16845856947) (lf 1117010363385823304) (lf 16845856947) (lf 16845856947)) (node (lf 106994141370981130044981282) (lf 9002893890470824935436) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473693) (lf 909834881834975288) (lf 3473693) (lf 3473693))) (node (node (lf 10134659209) (lf 6862999522521609830416) (lf 10134659209) (lf 10134659209)) (node (lf 12101532535098123517960) (lf 122610311200804) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 131957033582820) (lf 7969876226739257507860) (lf 131957033582820) (lf 131957033582820)) (node (lf 3408207) (lf 13288439878) (lf 3408207) (lf 3408207))) (node (node (lf 3557105701) (lf 837765192095219752) (lf 3557105701) (lf 3557105701)) (node (lf 7852466259) (lf 630578717038575624) (lf 7852466259) (lf 7852466259)) (node (lf 2007157) (lf 891820483057057828) (lf 2007157) (lf 2007157)) (lf 3506557))) (node (node (node (lf 11208351879) (lf 107214061240366) (lf 11208351879) (lf 11208351879)) (node (lf 6863008549520194945170) (lf 981883680853655604) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6241869853) (lf 7748299120674179547148) (lf 6241869853) (lf 6241869853)) (node (lf 139105067245789) (lf 990885382684344362) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 13892968591) (lf 123158389325896) (lf 13892968591) (lf 13892968591)) (node (lf 16980025501) (lf 9298276018015710412876) (lf 16980025501) (lf 16980025501)) (node (lf 8929278100447367282850) (lf 8560262104693537964044) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309863) (lf 14764703800) (lf 3309863) (lf 3309863))) (node (node (lf 12550643867) (lf 9298167898639304491024) (lf 12550643867) (lf 12550643867)) (node (lf 8634004080183119200394) (lf 1004423675128807474) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742797) (lf 945837292856688660) (lf 7315742797) (lf 7315742797)) (node (lf 3391835) (lf 120960775323736) (lf 3391835) (lf 3391835))) (node (node (lf 8486322024707295297670) (lf 100060390408232) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7852498965) (lf 891787497707962376) (lf 7852498965) (lf 7852498965)) (node (lf 9298276040563618513076) (lf 111057922768932) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 878300893047848976)))) (node (node (node (node (lf 155655) (lf 878301993364799516) (lf 155655) (lf 155655)) (node (lf 1053944579064422562) (lf 136347495497768) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 9076798001593970114710) (lf 8560054936911655288840) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2039929) (lf 1099005860212703268) (lf 2039929) (lf 2039929))) (node (node (lf 5033517067) (lf 107214463893556) (lf 5033517067) (lf 5033517067)) (node (lf 16443154581) (lf 8265123228703135580212) (lf 16443154581) (lf 16443154581)) (node (lf 139103322218701) (lf 91268860657676) (lf 139103322218701) (lf 139103322218701)) (node (lf 8658067553) (lf 972870985248866346) (lf 8658067553) (lf 8658067553))) (node (node (lf 14161191059) (lf 1117010368419266646) (lf 14161191059) (lf 14161191059)) (node (lf 125357547602052) (lf 1099000913752653832) (lf 125357547602052) (lf 125357547602052)) (node (lf 7986798631) (lf 1098959680723779604) (lf 7986798631) (lf 7986798631)) (node (lf 3178809) (lf 891820485607211076) (lf 3178809) (lf 3178809))) (node (node (lf 121506572181645) (lf 8043591149838238384156) (lf 121506572181645) (lf 121506572181645)) (node (lf 990904631520952460) (lf 1099000917779185732) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040911023) (lf 1098969576328445988) (lf 16040911023) (lf 16040911023)) (node (lf 3211625) (lf 1044953868054364248) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1597587) (lf 107214597963816) (lf 1597587) (lf 1597587)) (node (lf 11142328850567594819598) (lf 1080983764853276712) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1794139) (lf 107761266884616) (lf 1794139) (lf 1794139)) (node (lf 136905641238745) (lf 990883183661088806) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 5167620109) (lf 1135014320561684532) (lf 5167620109) (lf 5167620109)) (node (lf 66524279136309) (lf 1135009369000837178) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827023) (lf 972854491232010252) (lf 1827023) (lf 1827023)) (node (lf 3293449) (lf 120958225186866) (lf 3293449) (lf 3293449))) (node (node (lf 1237015) (lf 9150287701274697891856) (lf 1237015) (lf 1237015)) (node (lf 8486466157489704943750) (lf 9932890132) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642281) (lf 8560090972305744085012) (lf 66528037642281) (lf 66528037642281)) (node (lf 3211591) (lf 8117540277710028996676) (lf 3211591) (lf 3211591))) (node (node (lf 1826959) (lf 8043699236229295472668) (lf 1826959) (lf 1826959)) (node (lf 6107619411) (lf 15571083368) (lf 6107619411) (lf 6107619411)) (node (lf 8255332403) (lf 972875381952888868) (lf 8255332403) (lf 8255332403)) (lf 3375481))) (node (node (node (lf 10000375941) (lf 131952334995496) (lf 10000375941) (lf 10000375941)) (node (lf 16107552912) (lf 7527091336166825705524) (lf 16107552912) (lf 16107552912)) (node (lf 9224371956933029675210) (lf 9002956938666584981512) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250203) (lf 134151559610406) (lf 16846250203) (lf 16846250203))) (node (node (lf 1140973575) (lf 927848738104918074) (lf 1140973575) (lf 1140973575)) (node (lf 138001260109995) (lf 1117015860944044104) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876163) (lf 111060070252556) (lf 1876163) (lf 1876163)) (node (lf 3408159) (lf 990899676335603768) (lf 3408159) (lf 3408159))) (node (node (lf 10067542152) (lf 8043591143241168617488) (lf 10067542152) (lf 10067542152)) (node (lf 58829174300683) (lf 11140849702) (lf 58829174300683) (lf 58829174300683)) (node (lf 1925227) (lf 9002893894868871446548) (lf 1925227) (lf 1925227)) (node (lf 3195219) (lf 120959835799626) (lf 3195219) (lf 3195219))) (node (node (lf 88255274414891845003001860) (lf 1135002771930857512) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6241804309) (lf 630578721870413832) (lf 6241804309) (lf 6241804309)) (node (lf 8389599349) (lf 972885277557686308) (lf 8389599349) (lf 8389599349)) (lf 3408255))) (node (node (node (lf 13356032135) (lf 927848737299611694) (lf 13356032135) (lf 13356032135)) (node (lf 8929061901273685835922) (lf 1135006070465953844) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6510321741) (lf 747674506507878412) (lf 6510321741) (lf 6510321741)) (node (lf 139105000128732) (lf 7305793452179133595690) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 1224988445433233416) (lf 927853686511222860) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 516143) (lf 9298276025712291807322) (lf 516143) (lf 516143)) (node (lf 7047258181) (lf 990868891083964428) (lf 7047258181) (lf 7047258181)) (node (lf 3457325) (lf 972892974139195448) (lf 3457325) (lf 3457325))) (node (node (lf 14698111115) (lf 837755296490520604) (lf 14698111115) (lf 14698111115)) (node (lf 51132458688581) (lf 516152) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584194637) (lf 972858890620960788) (lf 7584194637) (lf 7584194637)) (node (lf 3539291) (lf 127558113624156) (lf 3539291) (lf 3539291))) (node (node (lf 31338833174537) (lf 1008906378532012072) (lf 31338833174537) (lf 31338833174537)) (node (lf 12544308438262711091220) (lf 972852292208590856) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 1135043461982748852) (lf 15570108452) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 107212047974416)))) (node (node (node (node (lf 1138821) (lf 927848736091652124) (lf 1138821) (lf 1138821)) (node (lf 2885984269) (lf 981896874993221672) (lf 2885984269) (lf 2885984269)) (node (lf 8120901719) (lf 7969795155348894924808) (lf 8120901719) (lf 8120901719)) (node (lf 66528306077785) (lf 8560054953404329705510) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 13624254603) (lf 963877534721294388) (lf 13624254603) (lf 13624254603)) (node (lf 65424633258023) (lf 8855446060660679245876) (lf 65424633258023) (lf 65424633258023)) (node (lf 1135030266232520908) (lf 6567806579146423091212) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3162371) (lf 1098971775352274986) (lf 3162371) (lf 3162371))) (node (node (lf 14161240211) (lf 1117012567442522202) (lf 14161240211) (lf 14161240211)) (node (lf 56630687948871) (lf 1004410478438940684) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257863) (lf 8560036929110215540756) (lf 15638257863) (lf 15638257863)) (node (lf 3359035) (lf 909834884116725828) (lf 3359035) (lf 3359035))) (node (node (lf 270363) (lf 9297969746852769595420) (lf 270363) (lf 270363)) (node (lf 120960037978252) (lf 1099000917913403462) (lf 120960037978252) (lf 120960037978252)) (node (lf 62129856946281) (lf 891806189405683748) (lf 62129856946281) (lf 62129856946281)) (node (lf 3244397) (lf 1098999263142969436) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1409359877) (lf 10939334696) (lf 1409359877) (lf 1409359877)) (node (lf 11745419407) (lf 1117015860944044072) (lf 11745419407) (lf 11745419407)) (node (lf 104576584825608357357961242) (lf 108860778528776) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905574121688) (lf 7305793449980110340134) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 86321394720901) (lf 918841538581725238) (lf 86321394720901) (lf 86321394720901)) (node (lf 1405189058262892584) (lf 1008918473160097864) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 106390194929471084095537184) (lf 1098955282677432332) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3440913) (lf 7969939293626715226162) (lf 3440913) (lf 3440913))) (node (node (lf 1237127) (lf 837748699420753936) (lf 1237127) (lf 1237127)) (node (lf 57730333745223) (lf 122606955348004) (lf 57730333745223) (lf 57730333745223)) (node (lf 108807456308923179341512744) (lf 9932570644) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3424585) (lf 9003002007648207601732) (lf 3424585) (lf 3424585))) (node (node (lf 6509830161) (lf 9298077833243826683932) (lf 6509830161) (lf 6509830161)) (node (lf 102158438020456222074355730) (lf 16375513151) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16443662547) (lf 107756703383588) (lf 16443662547) (lf 16443662547)) (lf 3539321))) (node (node (node (lf 1105927) (lf 138549404860456) (lf 1105927) (lf 1105927)) (node (lf 63225610018867) (lf 7527109350565335220276) (lf 63225610018867) (lf 63225610018867)) (node (lf 9224371956382669815962) (lf 9003001974662858768392) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072701) (lf 8560280133385698639910) (lf 2072701) (lf 2072701))) (node (node (lf 9731956875) (lf 1080966176089964602) (lf 9731956875) (lf 9731956875)) (node (lf 1532061) (lf 1135043453861691464) (lf 1532061) (lf 1532061)) (node (lf 1892547) (lf 118756651761676) (lf 1892547) (lf 1892547)) (node (lf 3178789) (lf 13288128568) (lf 3178789) (lf 3178789))) (node (node (lf 14496727176) (lf 9297969740255699828752) (lf 14496727176) (lf 14496727176)) (node (lf 99740291233316286277107722) (lf 1004410480452206634) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943819) (lf 118757188632596) (lf 16040943819) (lf 16040943819)) (node (lf 3490133) (lf 990902975944425546) (lf 3490133) (lf 3490133))) (node (node (lf 56628540153895) (lf 918833285130780712) (lf 56628540153895) (lf 56628540153895)) (node (lf 6241853509) (lf 666607515399782408) (lf 6241853509) (lf 6241853509)) (node (lf 8389566517) (lf 1098986069003108388) (lf 8389566517) (lf 8389566517)) (lf 3539327))) (node (node (node (lf 9740061023700435124228) (lf 981891932828155950) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 64325255864371) (lf 8265060178308352278580) (lf 64325255864371) (lf 64325255864371)) (node (lf 53332555702301) (lf 882782497342259212) (lf 53332555702301) (lf 53332555702301)) (node (lf 1007735) (lf 108863060230186) (lf 1007735) (lf 1007735))) (node (node (lf 79724190736521) (lf 1080976073842098252) (lf 79724190736521) (lf 79724190736521)) (node (lf 614467) (lf 1004393985495842824) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 747678904554389524) (lf 7315693605) (lf 7315693605)) (node (lf 3457327) (lf 1098993765584617528) (lf 3457327) (lf 3457327))) (node (node (lf 51129237020685) (lf 963856087935942684) (lf 51129237020685) (lf 51129237020685)) (node (lf 51132458688525) (lf 122610042732600) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584211051) (lf 1044916484659019796) (lf 7584211051) (lf 7584211051)) (node (lf 3440993) (lf 134155988795496) (lf 3440993) (lf 3440993))) (node (node (lf 57728185999397) (lf 102259413696552) (lf 57728185999397) (lf 57728185999397)) (node (lf 103367511432038939215151126) (lf 1098953083654012936) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986667575) (lf 990907372917112868) (lf 7986667575) (lf 7986667575)) (lf 981891930814890000)))) (node (node (node (node (lf 1138823) (lf 1080971123422527516) (lf 1138823) (lf 1138823)) (node (lf 164929563033612) (lf 1135019264605519912) (lf 164929563033612) (lf 164929563033612)) (node (lf 6510288969) (lf 9127264264) (lf 6510288969) (lf 6510288969)) (node (lf 113643749955258445950943320) (lf 7748434242956652068902) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 13624369291) (lf 1008905283517022260) (lf 13624369291) (lf 13624369291)) (node (lf 100617327796375) (lf 9298239976024551850036) (lf 100617327796375) (lf 100617327796375)) (node (lf 1135030266232406172) (lf 93467883945996) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3285391) (lf 990889780730855474) (lf 3285391) (lf 3285391))) (node (node (lf 3557007381) (lf 1135030264486920288) (lf 3557007381) (lf 3557007381)) (node (lf 98531217821732469624815622) (lf 1004418175020449804) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 765693307761541140) (lf 16577781959) (lf 16577781959)) (node (lf 3522875) (lf 127556503011396) (lf 3522875) (lf 3522875))) (node (node (lf 221199) (lf 8264979100320919928860) (lf 221199) (lf 221199)) (node (lf 12322920488879339913230) (lf 1099000918181838922) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1657395039200723048) (lf 1044928579017981988) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3441009))) (node (node (node (lf 2483134469) (lf 113260637044776) (lf 2483134469) (lf 2483134469)) (node (lf 131403384971431) (lf 1135043453861691432) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510733439131) (lf 118756383326216) (lf 121510733439131) (lf 121510733439131)) (node (lf 8255332411) (lf 9002893904764476096550) (lf 8255332411) (lf 8255332411))) (node (node (lf 702640716170477700) (lf 981891933365026870) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11585104751532957909018) (lf 1117005965339246664) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101313244) (lf 7969876222341210996748) (lf 15101313244) (lf 15101313244)) (node (lf 3293461) (lf 8560262125584258891826) (lf 3293461) (lf 3293461))) (node (node (lf 14429642899) (lf 1080943082922639376) (lf 14429642899) (lf 14429642899)) (node (lf 48933166948361) (lf 122609103093796) (lf 48933166948361) (lf 48933166948361)) (node (lf 136905372803303) (lf 81371108671508) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457357) (lf 115462009143366) (lf 3457357) (lf 3457357))) (node (node (lf 417827) (lf 9150593952646429409308) (lf 417827) (lf 417827)) (node (lf 1089990970752647314) (lf 122609640243282) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846315731) (lf 120952453529636) (lf 16846315731) (lf 16846315731)) (lf 3391869))) (node (node (node (lf 9597689991) (lf 819750800632234030) (lf 9597689991) (lf 9597689991)) (node (lf 92487031319405306755432466) (lf 9297996781644673400884) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 68725987057755) (lf 666609713080860684) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020102025499227619420) (lf 97867943788586) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 11745222795) (lf 112163272884296) (lf 11745222795) (lf 11745222795)) (node (lf 16980074653) (lf 9298140910026889052236) (lf 16980074653) (lf 16980074653)) (node (lf 1925283) (lf 134149814779916) (lf 1925283) (lf 1925283)) (node (lf 3309861) (lf 990902974870536248) (lf 3309861) (lf 3309861))) (node (node (lf 6107144219) (lf 1134986279256653840) (lf 6107144219) (lf 6107144219)) (node (lf 120410282221707) (lf 1004410480989077554) (lf 120410282221707) (lf 120410282221707)) (node (lf 15772246187) (lf 134150351650836) (lf 15772246187) (lf 15772246187)) (node (lf 3424599) (lf 120960372670546) (lf 3424599) (lf 3424599))) (node (node (lf 819750800901554310) (lf 1008905279020367912) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5973254165) (lf 9002677715489687502856) (lf 5973254165) (lf 5973254165)) (node (lf 139104933028069) (lf 1044943972181000228) (lf 139104933028069) (lf 139104933028069)) (lf 107212047712272))) (node (node (node (lf 9740205152083120300038) (lf 1080971124630487086) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 31339638464533) (lf 8043708256622689763380) (lf 31339638464533) (lf 31339638464533)) (node (lf 8389369885) (lf 945832893064970252) (lf 8389369885) (lf 8389369885)) (node (lf 2056439) (lf 115460130095146) (lf 2056439) (lf 2056439))) (node (node (lf 79724123619464) (lf 981897981551394894) (lf 79724123619464) (lf 79724123619464)) (node (lf 1663171) (lf 1004410478170505224) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 882786895388770324) (lf 16443580645) (lf 16443580645)) (node (lf 3195187) (lf 1044956066809086008) (lf 3195187) (lf 3195187))) (node (node (lf 10478164982626875817996) (lf 1134992876326158364) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 59928551661581) (lf 1004411581708681284) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449731119) (lf 801731996492808228) (lf 7449731119) (lf 7449731119)) (node (lf 3539297) (lf 9002984000946279481426) (lf 3539297) (lf 3539297))) (node (node (lf 1400875) (lf 1116994970222805032) (lf 1400875) (lf 1400875)) (node (lf 119311441748119) (lf 7969741112153366380552) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130775) (lf 990910671452045348) (lf 16712130775) (lf 16712130775)) (lf 1135014318145765392))))) (node (node (node (node (node (lf 155653) (lf 810737553593761820) (lf 155653) (lf 155653)) (node (lf 129205167055019) (lf 119852807815208) (lf 129205167055019) (lf 129205167055019)) (node (lf 8191327264458147414166) (lf 7231889363602151653384) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781943) (lf 120953527566372) (lf 16577781943) (lf 16577781943))) (node (node (lf 1138699) (lf 819754099167117364) (lf 1138699) (lf 1138699)) (node (lf 12148170901) (lf 8265105214304626065460) (lf 12148170901) (lf 12148170901)) (node (lf 139103053766861) (lf 1098955282677268492) (lf 139103053766861) (lf 139103053766861)) (node (lf 137455464202462) (lf 134151828045866) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 10134659219) (lf 981902379597906006) (lf 10134659219) (lf 10134659219)) (node (lf 125358017388738) (lf 1004418174752014344) (lf 125358017388738) (lf 125358017388738)) (node (lf 7986815079) (lf 990873288056274964) (lf 7986815079) (lf 7986815079)) (node (lf 3424567) (lf 134148204101688) (lf 3424567) (lf 3424567))) (node (node (lf 10537361549) (lf 810733699665920028) (lf 10537361549) (lf 10537361549)) (node (lf 121509793849485) (lf 972885278027612228) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040943823) (lf 972868784883023908) (lf 16040943823) (lf 16040943823)) (node (lf 3309923) (lf 1098993765584830546) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1335435) (lf 98966985670696) (lf 1335435) (lf 1335435)) (node (lf 11142112669538808283150) (lf 1117010363385823272) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16711885015) (lf 74774038904840) (lf 16711885015) (lf 16711885015)) (node (lf 136905775554793) (lf 891803990382542886) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1946296333) (lf 1135006070465789987) (lf 1946296333) (lf 1946296333)) (node (lf 135252212596886) (lf 9298276005921082507318) (lf 135252212596886) (lf 135252212596886)) (node (lf 1843423) (lf 801717703244398604) (lf 1843423) (lf 1843423)) (node (lf 3178761) (lf 8117459203021131530290) (lf 3178761) (lf 3178761))) (node (node (lf 12147990677) (lf 6641530507245635469328) (lf 12147990677) (lf 12147990677)) (node (lf 963883583311200390) (lf 122605479067668) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 66528037642341) (lf 7748434233061047418900) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227973) (lf 8560235113882099269700) (lf 3227973) (lf 3227973))) (node (node (lf 1826971) (lf 1134992876326420508) (lf 1826971) (lf 1826971)) (node (lf 1071978770998018190) (lf 14764728412) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7852679251) (lf 909824986230177828) (lf 7852679251) (lf 7852679251)) (lf 3277173))) (node (node (node (lf 9463472261) (lf 119859854393384) (lf 9463472261) (lf 9463472261)) (node (lf 1974447) (lf 918829986596061230) (lf 1974447) (lf 1974447)) (node (lf 120410684874907) (lf 8117513223126915891208) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980598971) (lf 120957419880486) (lf 16980598971) (lf 16980598971))) (node (node (lf 918820095555379332) (lf 1135014320695902262) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12550758555) (lf 1135024762163740744) (lf 12550758555) (lf 12550758555)) (node (lf 1892581) (lf 108861046964236) (lf 1892581) (lf 1892581)) (node (lf 3490077) (lf 13153894456) (lf 3490077) (lf 3490077))) (node (node (lf 14563860629) (lf 810727102596153360) (lf 14563860629) (lf 14563860629)) (node (lf 1663051) (lf 14966161444) (lf 1663051) (lf 1663051)) (node (lf 136355080093924) (lf 8117450179329202356244) (lf 136355080093924) (lf 136355080093924)) (node (lf 3440975) (lf 134153707094086) (lf 3440975) (lf 3440975))) (node (node (lf 2751766533) (lf 95662343831592) (lf 2751766533) (lf 2751766533)) (node (lf 5973368853) (lf 6272523563778688778248) (lf 5973368853) (lf 5973368853)) (node (lf 68727597867123) (lf 909834881834975268) (lf 68727597867123) (lf 68727597867123)) (lf 3539325))) (node (node (node (lf 13355835527) (lf 918829992434565166) (lf 13355835527) (lf 13355835527)) (node (lf 8929061901273753084066) (lf 1008905279020531764) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 68725718605901) (lf 8559955859918876213260) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980599029) (lf 1044928579018096682) (lf 16980599029) (lf 16980599029))) (node (node (lf 7600842263877932630150) (lf 131954482479176) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 138550948823196) (lf 9150593984532266614870) (lf 138550948823196) (lf 138550948823196)) (node (lf 1876069) (lf 972854492574449676) (lf 1876069) (lf 1876069)) (node (lf 3326247) (lf 15570108472) (lf 3326247) (lf 3326247))) (node (node (lf 14698127515) (lf 783712100156768284) (lf 14698127515) (lf 14698127515)) (node (lf 8634058123378647646346) (lf 122607492759602) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584194661) (lf 9002956945263654748180) (lf 7584194661) (lf 7584194661)) (node (lf 3440987) (lf 127557845188696) (lf 3440987) (lf 3440987))) (node (node (lf 31338833174565) (lf 918834384642424872) (lf 31338833174565) (lf 31338833174565)) (node (lf 7852302357) (lf 909801896485879816) (lf 7852302357) (lf 7852302357)) (node (lf 1135043461982863540) (lf 14093533220) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 819744752043212816)))) (node (node (node (node (lf 286727) (lf 878304192388087836) (lf 286727) (lf 286727)) (node (lf 1053937981793255562) (lf 138546787188776) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1777753) (lf 765686710691774472) (lf 1777753) (lf 1777753)) (node (lf 66528440393785) (lf 134148204101668) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 9597722763) (lf 918841538447507508) (lf 9597722763) (lf 9597722763)) (node (lf 134152566751380) (lf 8855419039062914973748) (lf 134152566751380) (lf 134152566751380)) (node (lf 123709890863261) (lf 7969741114352389636108) (lf 123709890863261) (lf 123709890863261)) (node (lf 8658034801) (lf 9002983978956046925866) (lf 8658034801) (lf 8658034801))) (node (node (lf 12013723795) (lf 1135024766928781398) (lf 12013723795) (lf 12013723795)) (node (lf 1026932878448541828) (lf 122604942032908) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6912794663) (lf 7231871355800711905300) (lf 6912794663) (lf 6912794663)) (node (lf 3211577) (lf 111063828348996) (lf 3211577) (lf 3211577))) (node (node (lf 14832345237) (lf 8264952078723155656732) (lf 14832345237) (lf 14832345237)) (node (lf 112713499443340) (lf 13288333382) (lf 112713499443340) (lf 112713499443340)) (node (lf 16040714415) (lf 801734195516096548) (lf 16040714415) (lf 16040714415)) (node (lf 3309929) (lf 1098997064119713880) (lf 3309929) (lf 3309929)))) (node (node (node (lf 7158066364012550996100) (lf 102265520603176) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452199) (lf 1117012562409111592) (lf 11745452199) (lf 11745452199)) (node (lf 51133398278219) (lf 7748515291257270468616) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905708437736) (lf 1044926379994841126) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 86321394720907) (lf 837769597188259894) (lf 86321394720907) (lf 86321394720907)) (node (lf 66524279136297) (lf 927853678659469384) (lf 66524279136297) (lf 66524279136297)) (node (lf 1843297) (lf 990868890009927692) (lf 1843297) (lf 1843297)) (node (lf 3326217) (lf 127555295051826) (lf 3326217) (lf 3326217))) (node (node (lf 5838659603) (lf 783705503087001616) (lf 5838659603) (lf 5838659603)) (node (lf 48933166964805) (lf 14966489108) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129453998121) (lf 801722104780570644) (lf 62129453998121) (lf 62129453998121)) (node (lf 3227975) (lf 972885278900027460) (lf 3227975) (lf 3227975))) (node (node (lf 122056126677134) (lf 8265060165114212745244) (lf 122056126677134) (lf 122056126677134)) (node (lf 7718232147) (lf 884799) (lf 7718232147) (lf 7718232147)) (node (lf 7718199347) (lf 990889780730806308) (lf 7718199347) (lf 7718199347)) (lf 3424633))) (node (node (node (lf 13221601413) (lf 131954482479144) (lf 13221601413) (lf 13221601413)) (node (lf 1466419) (lf 8264961099116549947444) (lf 1466419) (lf 1466419)) (node (lf 8191345281055680184474) (lf 8560262102494514708488) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250171) (lf 9002956955159259398182) (lf 16846250171) (lf 16846250171))) (node (node (lf 3154255887) (lf 963877535123947578) (lf 3154255887) (lf 3154255887)) (node (lf 138001260109979) (lf 1135030259721961544) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876131) (lf 8117477196528920117260) (lf 1876131) (lf 1876131)) (node (lf 3473695) (lf 1044942872669356088) (lf 3473695) (lf 3473695))) (node (node (lf 118757323341960) (lf 8264952072126085890064) (lf 118757323341960) (lf 118757323341960)) (node (lf 99740291233317385855918146) (lf 14966636582) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7315742795) (lf 108861583835156) (lf 7315742795) (lf 7315742795)) (node (lf 3293523) (lf 13556875338) (lf 3293523) (lf 3293523))) (node (node (lf 1368103) (lf 819754091852234792) (lf 1368103) (lf 1368103)) (node (lf 7852417093) (lf 9002641686692668473352) (lf 7852417093) (lf 7852417093)) (node (lf 68727597867061) (lf 990899676335603748) (lf 68727597867061) (lf 68727597867061)) (lf 3441023))) (node (node (node (lf 7305658333200028598407) (lf 963865988708352046) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1482805) (lf 7600977391653600460852) (lf 1482805) (lf 1482805)) (node (lf 8389402717) (lf 765688905285795852) (lf 8389402717) (lf 8389402717)) (node (lf 1056891) (lf 107763548586026) (lf 1056891) (lf 1056891))) (node (node (lf 1224996691971784716) (lf 963882483530252364) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1597507) (lf 9298240000213807661152) (lf 1597507) (lf 1597507)) (node (lf 7047258149) (lf 9003001976861882023948) (lf 7047258149) (lf 7047258149)) (node (lf 3522861) (lf 990907372917112888) (lf 3522861) (lf 3522861))) (node (node (lf 14698373275) (lf 85766739132444) (lf 14698373275) (lf 14698373275)) (node (lf 59928551710789) (lf 778296) (lf 59928551710789) (lf 59928551710789)) (node (lf 8389501005) (lf 9002983966861419020308) (lf 8389501005) (lf 8389501005)) (node (lf 3318163) (lf 14764834908) (lf 3318163) (lf 3318163))) (node (node (lf 57728185999399) (lf 1080963973643681832) (lf 57728185999399) (lf 57728185999399)) (node (lf 1761367) (lf 990866690986508296) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 884772) (lf 2023543) (lf 2023543)) (lf 918841536031588368)))) (node (node (node (node (lf 1204357) (lf 963877533110681628) (lf 1204357) (lf 1204357)) (node (lf 7315218469) (lf 1008918473160097832) (lf 7315218469) (lf 7315218469)) (node (lf 53332287348809) (lf 8117369107938839773192) (lf 53332287348809) (lf 53332287348809)) (node (lf 66528306077753) (lf 765703203366191142) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 11476787339) (lf 981883680853491747) (lf 11476787339) (lf 11476787339)) (node (lf 65424633258007) (lf 9150593965840568942644) (lf 65424633258007) (lf 65424633258007)) (node (lf 1008927827197264028) (lf 765688906225369100) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3187075) (lf 11945836594) (lf 3187075) (lf 3187075))) (node (node (lf 14161436819) (lf 1135026965952036954) (lf 14161436819) (lf 14161436819)) (node (lf 98531217821735768226848834) (lf 1004413776973873164) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15638257831) (lf 9002758786880050085908) (lf 15638257831) (lf 15638257831)) (node (lf 3391803) (lf 115461874925636) (lf 3391803) (lf 3391803))) (node (node (lf 270359) (lf 7527091322972686172188) (lf 270359) (lf 270359)) (node (lf 1695823) (lf 13556768842) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323242088) (lf 11408850980) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3285391) (lf 1099005860212736104) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483101701) (lf 4832387112) (lf 2483101701) (lf 2483101701)) (node (lf 16040452263) (lf 1135030259721961512) (lf 16040452263) (lf 16040452263)) (node (lf 104576584825608357357895706) (lf 891787500258377736) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056315) (lf 107763280150566) (lf 2056315) (lf 2056315))) (node (node (lf 112709673787525) (lf 927848737836482614) (lf 112709673787525) (lf 112709673787525)) (node (lf 1531963) (lf 1080976068271767624) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450695200) (lf 7453367388276404027404) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3457297) (lf 8117513246216660074546) (lf 3457297) (lf 3457297))) (node (node (lf 1499287) (lf 79169669365776) (lf 1499287) (lf 1499287)) (node (lf 48933166964745) (lf 122607492284452) (lf 48933166964745) (lf 48933166964745)) (node (lf 108807751456828358694338600) (lf 945837291111645204) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3162443) (lf 1044942872938086468) (lf 3162443) (lf 3162443))) (node (node (lf 303139) (lf 8265123215508996046876) (lf 303139) (lf 303139)) (node (lf 1089990970954113218) (lf 16375513183) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16443662515) (lf 458788) (lf 16443662515) (lf 16443662515)) (lf 3187075))) (node (node (node (lf 2617319431) (lf 138551552344104) (lf 2617319431) (lf 2617319431)) (node (lf 32439284424723) (lf 8264979113515059462196) (lf 32439284424723) (lf 32439284424723)) (node (lf 1810525) (lf 1044909887589253128) (lf 1810525) (lf 1810525)) (node (lf 68727329366109) (lf 1044926380263669798) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 9731956871) (lf 1080971125435793466) (lf 9731956871) (lf 9731956871)) (node (lf 2072763) (lf 8265105227498765598796) (lf 2072763) (lf 2072763)) (node (lf 1892515) (lf 120955675049996) (lf 1892515) (lf 1892515)) (node (lf 3195173) (lf 945864778902454328) (lf 3195173) (lf 3195173))) (node (node (lf 1269787) (lf 918813493921644560) (lf 1269787) (lf 1269787)) (node (lf 120410416455883) (lf 122606955888682) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943787) (lf 120956211920916) (lf 16040943787) (lf 16040943787)) (node (lf 3539285) (lf 9003056054142271029322) (lf 3539285) (lf 3539285))) (node (node (lf 88859811084653856798556166) (lf 927840484519739432) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7852499033) (lf 7231790284410349322248) (lf 7852499033) (lf 7852499033)) (node (lf 112434676557187077582389300) (lf 13288128548) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 95668450910254))) (node (node (node (lf 9740205138888510980100) (lf 1008901984982138926) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 29140480991253) (lf 8855355988668131672116) (lf 29140480991253) (lf 29140480991253)) (node (lf 68725987057693) (lf 891789696731217932) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007727) (lf 8560181056392919564330) (lf 1007727) (lf 1007727))) (node (node (lf 9731956877) (lf 1117004870861127756) (lf 9731956877) (lf 9731956877)) (node (lf 680003) (lf 1004400582565707784) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 765693303332306964) (lf 7852564549) (lf 7852564549)) (node (lf 3506479) (lf 990910671452045368) (lf 3506479) (lf 3506479))) (node (node (lf 10477894764999764770828) (lf 1008892084880736284) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 59928551710733) (lf 122610311200824) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584211047) (lf 9003056024455457079316) (lf 7584211047) (lf 7584211047)) (node (lf 3473761) (lf 16375513196) (lf 3473761) (lf 3473761))) (node (node (lf 57727112224777) (lf 918836583665713192) (lf 57727112224777) (lf 57727112224777)) (node (lf 103367511432038939215052822) (lf 6272640657369000624136) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113038991888536552793096246) (lf 1044950569250865188) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 1008913528579162128)))) (node (node (node (node (lf 1204359) (lf 1116999920441557020) (lf 1204359) (lf 1204359)) (node (lf 164933992267812) (lf 1080977167783411752) (lf 164933992267812) (lf 164933992267812)) (node (lf 8120967257) (lf 945830694041878536) (lf 8120967257) (lf 8120967257)) (node (lf 113643749955258445950812216) (lf 7969795171841569341478) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 13624500363) (lf 1008905279020490804) (lf 13624500363) (lf 13624500363)) (node (lf 135801968418983) (lf 9298276004821570879540) (lf 135801968418983) (lf 135801968418983)) (node (lf 794719) (lf 7748398199865981878284) (lf 794719) (lf 794719)) (node (lf 3293443) (lf 1044932977064607794) (lf 3293443) (lf 3293443))) (node (node (lf 10182836931262867980292) (lf 1117024662070427760) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 98531217821735768159698950) (lf 122604942622732) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781927) (lf 801722101290909716) (lf 16577781927) (lf 16577781927)) (node (lf 3350935) (lf 13154222148) (lf 3350935) (lf 3350935))) (node (node (lf 516111) (lf 918820090991411228) (lf 516111) (lf 516111)) (node (lf 113813078204559) (lf 14093639762) (lf 113813078204559) (lf 113813078204559)) (node (lf 1657395039200706664) (lf 1098971775351734308) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3457393))) (node (node (node (lf 4630618117) (lf 113262784528424) (lf 4630618117) (lf 4630618117)) (node (lf 131403384971407) (lf 810743595270570030) (lf 131403384971407) (lf 131403384971407)) (node (lf 138003542139083) (lf 120955406614536) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255135803) (lf 108862791794726) (lf 8255135803) (lf 8255135803))) (node (node (lf 7526974222789667537028) (lf 1008913531129298998) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11585104751532957843482) (lf 1135020364117164104) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101313240) (lf 8117450174931155845132) (lf 15101313240) (lf 15101313240)) (node (lf 3326229) (lf 9002983983354093436978) (lf 3326229) (lf 3326229))) (node (node (lf 12282159239) (lf 1116971880478474256) (lf 12282159239) (lf 12282159239)) (node (lf 57729259970569) (lf 778276) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803301) (lf 1098959680723943444) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490125) (lf 118760544075846) (lf 3490125) (lf 3490125))) (node (node (lf 1368227) (lf 9298167905236374257692) (lf 1368227) (lf 1368227)) (node (lf 8929206034056095482002) (lf 1099000918718709842) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315699) (lf 127550328602660) (lf 16846315699) (lf 16846315699)) (lf 3416479))) (node (node (node (lf 10134560903) (lf 878301994572759086) (lf 10134560903) (lf 10134560903)) (node (lf 102816619602099) (lf 918833285130944564) (lf 102816619602099) (lf 102816619602099)) (node (lf 53332555816989) (lf 6272559594774731063308) (lf 53332555816989) (lf 53332555816989)) (node (lf 14020102025499227553884) (lf 882798990016839722) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 13892706443) (lf 113262784528456) (lf 13892706443) (lf 13892706443)) (node (lf 1482909) (lf 9150593979034708475980) (lf 1482909) (lf 1482909)) (node (lf 1990851) (lf 8117513225325939146764) (lf 1990851) (lf 1990851)) (node (lf 3326245) (lf 111057922768952) (lf 3326245) (lf 3326245))) (node (node (lf 6107389979) (lf 9150503874056812068880) (lf 6107389979) (lf 6107389979)) (node (lf 120410416439435) (lf 1004413779524010034) (lf 120410416439435) (lf 120410416439435)) (node (lf 1126030764498567338) (lf 7969939277134040809492) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3473751) (lf 127557442535506) (lf 3473751) (lf 3473751))) (node (node (lf 1035927981531652258) (lf 1080962874132037672) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7852466197) (lf 765686706262540296) (lf 7852466197) (lf 7852466197)) (node (lf 139104933028021) (lf 108858899480612) (lf 139104933028021) (lf 139104933028021)) (lf 783715955024183312))) (node (node (node (lf 9740205152083120300036) (lf 1116988376039227438) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 64325255864357) (lf 8265069185507607035956) (lf 64325255864357) (lf 64325255864357)) (node (lf 68725718491165) (lf 972854491231846412) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056431) (lf 118758665027626) (lf 2056431) (lf 2056431))) (node (node (lf 1204243) (lf 1008919579315667022) (lf 1204243) (lf 1204243)) (node (lf 1728707) (lf 1004411577682149384) (lf 1728707) (lf 1728707)) (node (lf 15638241477) (lf 891794094777729044) (lf 15638241477) (lf 15638241477)) (node (lf 3277107) (lf 120953527566392) (lf 3277107) (lf 3277107))) (node (node (lf 10478164980977407000588) (lf 6641611578635998052380) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 59929625468941) (lf 1004413780731969604) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194347) (lf 91263223513124) (lf 16175194347) (lf 16175194347)) (node (lf 3162467) (lf 990907373990936658) (lf 3162467) (lf 3162467))) (node (node (lf 3959808043) (lf 1135009369000722472) (lf 3959808043) (lf 3959808043)) (node (lf 135804250415303) (lf 8560036922513145774088) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130743) (lf 1044953867785797668) (lf 16712130743) (lf 16712130743)) (lf 89620666974236))))) (node (node (node (node (node (lf 286725) (lf 878300893853155356) (lf 286725) (lf 286725)) (node (lf 129204361715851) (lf 123151745351720) (lf 129204361715851) (lf 129204361715851)) (node (lf 9076798002144061571222) (lf 7305676339897124077576) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577650871) (lf 1098999263142838308) (lf 16577650871) (lf 16577650871))) (node (node (lf 2885787659) (lf 878301994975412276) (lf 2885787659) (lf 2885787659)) (node (lf 16443154611) (lf 9150548929844295155764) (lf 16443154611) (lf 16443154611)) (node (lf 121510733389981) (lf 6272640659568023879692) (lf 121510733389981) (lf 121510733389981)) (node (lf 8658067577) (lf 8117513241818613563434) (lf 8658067577) (lf 8658067577))) (node (node (lf 10403094675) (lf 1008923977362178134) (lf 10403094675) (lf 10403094675)) (node (lf 112163408068740) (lf 972852292678778888) (lf 112163408068740) (lf 112163408068740)) (node (lf 7047274567) (lf 1044916484390027284) (lf 7047274567) (lf 7047274567)) (node (lf 3473719) (lf 7453376426261984362564) (lf 3473719) (lf 3473719))) (node (node (lf 14832345243) (lf 7527082315773431414812) (lf 14832345243) (lf 14832345243)) (node (lf 121509793800333) (lf 1004421477313478724) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943791) (lf 990883183660941348) (lf 16040943791) (lf 16040943791)) (node (lf 3342691) (lf 990910672525819992) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1597579) (lf 107214463729704) (lf 1597579) (lf 1597579)) (node (lf 11142328850567594852390) (lf 1135024762163740712) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16711950553) (lf 1098953083654176776) (lf 16711950553) (lf 16711950553)) (node (lf 136905775554777) (lf 11140530214) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 42333143965709) (lf 1135006073083625524) (lf 42333143965709) (lf 42333143965709)) (node (lf 135252212498582) (lf 918836583665827898) (lf 135252212498582) (lf 135252212498582)) (node (lf 1827035) (lf 97865930522636) (lf 1827035) (lf 1827035)) (node (lf 3211529) (lf 115460666966066) (lf 3211529) (lf 3211529))) (node (node (lf 12147925125) (lf 702640711539064848) (lf 12147925125) (lf 12147925125)) (node (lf 1035941177349128326) (lf 1004410478975811604) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129454227497) (lf 7969795161945964691476) (lf 62129454227497) (lf 62129454227497)) (node (lf 3342661) (lf 945863681135755332) (lf 3342661) (lf 3342661))) (node (node (lf 1237135) (lf 7600977378459460927516) (lf 1237135) (lf 1237135)) (node (lf 8781650092016033906830) (lf 14967079004) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679219) (lf 11945787428) (lf 7852679219) (lf 7852679219)) (lf 3252619))) (node (node (node (lf 10000343173) (lf 123156241842216) (lf 10000343173) (lf 10000343173)) (node (lf 16174669969) (lf 1135002771931070510) (lf 16174669969) (lf 16174669969)) (node (lf 138003407855771) (lf 8560235080896750436360) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846315739) (lf 127554489745446) (lf 16846315739) (lf 16846315739))) (node (node (lf 1171471) (lf 107214866546746) (lf 1171471) (lf 1171471)) (node (lf 16845856939) (lf 1008926169741606984) (lf 16845856939) (lf 16845856939)) (node (lf 1925349) (lf 7969885229540465754124) (lf 1925349) (lf 1925349)) (node (lf 3522845) (lf 945863679390810168) (lf 3522845) (lf 3522845))) (node (node (lf 14563860617) (lf 7527082309176361648144) (lf 14563860617) (lf 14563860617)) (node (lf 50033081294923) (lf 134155384815652) (lf 50033081294923) (lf 50033081294923)) (node (lf 136355549880550) (lf 8560172037099036901396) (lf 136355549880550) (lf 136355549880550)) (node (lf 3457359) (lf 1044943972449714246) (lf 3457359) (lf 3457359))) (node (node (lf 6778331173) (lf 918829986595848232) (lf 6778331173) (lf 6778331173)) (node (lf 6241804357) (lf 76974940848136) (lf 6241804357) (lf 6241804357)) (node (lf 8121131123) (lf 13153894436) (lf 8121131123) (lf 8121131123)) (lf 3359103))) (node (node (node (lf 11208417415) (lf 918841538044854318) (lf 11208417415) (lf 11208417415)) (node (lf 8929043885775664726162) (lf 1080962874132201524) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 51133398229021) (lf 666609717912698892) (lf 51133398229021) (lf 51133398229021)) (node (lf 16980599005) (lf 93465736577066) (lf 16980599005) (lf 16980599005))) (node (node (lf 1187857) (lf 136352529055816) (lf 1187857) (lf 1187857)) (node (lf 516155) (lf 9298276023513268551766) (lf 516155) (lf 516155)) (node (lf 7315726437) (lf 9002983962463372509196) (lf 7315726437) (lf 7315726437)) (node (lf 3522857) (lf 884792) (lf 3522857) (lf 3522857))) (node (node (lf 12550627475) (lf 810733698323644444) (lf 12550627475) (lf 12550627475)) (node (lf 8634058124478159274122) (lf 1099000916571226162) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930637) (lf 8117540251321749930004) (lf 68727060930637) (lf 68727060930637)) (node (lf 3473755) (lf 14496399448) (lf 3473755) (lf 3473755))) (node (node (lf 22542605918217) (lf 927841584031383592) (lf 22542605918217) (lf 22542605918217)) (node (lf 12544308438262711205956) (lf 9127100424) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 1117027414004498612) (lf 14496235556) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 878301992559493136)))) (node (node (node (node (lf 77978150488493595035746308) (lf 107212853280796) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1053944578863022218) (lf 927853678659469352) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6510288983) (lf 9002776794681489833992) (lf 6510288983) (lf 6510288983)) (node (lf 66528440295513) (lf 765703199876530214) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10403029131) (lf 927840490224205876) (lf 10403029131) (lf 10403029131)) (node (lf 1499191) (lf 9150566944242804670516) (lf 1499191) (lf 1499191)) (node (lf 139103322218653) (lf 8560036924712169029644) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658034785) (lf 9003001993354556440618) (lf 8658034785) (lf 8658034785))) (node (node (lf 14161207443) (lf 1008926176385433690) (lf 14161207443) (lf 14161207443)) (node (lf 1630279) (lf 1004396184787566604) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 91269397528596) (lf 16040927463) (lf 16040927463)) (node (lf 3277113) (lf 7748542345840383574084) (lf 3277113) (lf 3277113))) (node (node (lf 14832345229) (lf 8855247889082935050268) (lf 14832345229) (lf 14832345229)) (node (lf 120960038027404) (lf 14966898758) (lf 120960038027404) (lf 120960038027404)) (node (lf 8855513644349823500462) (lf 93462246801444) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3342697) (lf 1044956067077619804) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1089541) (lf 107214866432040) (lf 1089541) (lf 1089541)) (node (lf 11745452175) (lf 1135026961187029032) (lf 11745452175) (lf 11745452175)) (node (lf 51133398278171) (lf 882780301003620360) (lf 51133398278171) (lf 51133398278171)) (node (lf 136905708437720) (lf 91266713321510) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 112709673787531) (lf 878304194132918326) (lf 112709673787531) (lf 112709673787531)) (node (lf 66524279119913) (lf 963882476215304264) (lf 66524279119913) (lf 66524279119913)) (node (lf 12987084341976450695256) (lf 1044912086343680012) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3375377) (lf 11946262578) (lf 3375377) (lf 3375377))) (node (node (lf 5838921751) (lf 810727101253877776) (lf 5838921751) (lf 5838921751)) (node (lf 57729259987013) (lf 1004418175557320724) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500509225) (lf 9002812830075578630164) (lf 66527500509225) (lf 66527500509225)) (node (lf 3293511) (lf 9002983993249698086980) (lf 3293511) (lf 3293511))) (node (node (lf 2214830097) (lf 8855355975473992138780) (lf 2214830097) (lf 2214830097)) (node (lf 5839151123) (lf 884831) (lf 5839151123) (lf 5839151123)) (node (lf 16577896691) (lf 1044932977064558628) (lf 16577896691) (lf 16577896691)) (lf 3449251))) (node (node (node (lf 13221666949) (lf 136350381572136) (lf 13221666949) (lf 13221666949)) (node (lf 32439284441139) (lf 9297978767246163886132) (lf 32439284441139) (lf 32439284441139)) (node (lf 9224371956933029675162) (lf 972852293551194120) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846119099) (lf 8560262118987189125158) (lf 16846119099) (lf 16846119099))) (node (node (lf 5301739535) (lf 981891933633462330) (lf 5301739535) (lf 5301739535)) (node (lf 1126002723126591642) (lf 1117024657037197384) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1925351) (lf 909804097791148044) (lf 1925351) (lf 1925351)) (node (lf 3490079) (lf 107759387836472) (lf 3490079) (lf 3490079))) (node (node (lf 14496743572) (lf 8855247882485865283600) (lf 14496743572) (lf 14496743572)) (node (lf 99739700883462732043010058) (lf 1099000915765919782) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315742763) (lf 111060607123476) (lf 7315742763) (lf 7315742763)) (node (lf 3391829) (lf 134153975529546) (lf 3391829) (lf 3391829))) (node (node (lf 30239724216359) (lf 837768490630152232) (lf 30239724216359) (lf 30239724216359)) (node (lf 5570600981) (lf 666607514057605128) (lf 5570600981) (lf 5570600981)) (node (lf 8121131109) (lf 1044942872669356068) (lf 8121131109) (lf 8121131109)) (lf 3473791))) (node (node (node (lf 1122313) (lf 963877534318641198) (lf 1122313) (lf 1122313)) (node (lf 31339638579237) (lf 7896125296833490157620) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510321693) (lf 801717702841630732) (lf 6510321693) (lf 6510321693)) (node (lf 1056887) (lf 8560172049193664806954) (lf 1056887) (lf 1056887))) (node (node (lf 1224996691971784712) (lf 981896882039767116) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 565315) (lf 9298276037806919712880) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 1044912086612508684) (lf 7852630117) (lf 7852630117)) (node (lf 3359023) (lf 1044950569250865208) (lf 3359023) (lf 3359023))) (node (node (lf 8043618171440365453450) (lf 918820090991149084) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 42336231399437) (lf 1826872) (lf 42336231399437) (lf 42336231399437)) (node (lf 110016824881924623630630988) (lf 8560280123490093989908) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3375457) (lf 134155183489116) (lf 3375457) (lf 3375457))) (node (node (lf 57727112241161) (lf 1116992771199516712) (lf 57727112241161) (lf 57727112241161)) (node (lf 48934106587207) (lf 1044909887320260616) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147479) (lf 16375513124) (lf 8121147479) (lf 8121147479)) (lf 927848735286345744)))) (node (node (node (node (lf 1335429) (lf 981891931620196380) (lf 1335429) (lf 1335429)) (node (lf 7315218445) (lf 1080976068271767592) (lf 7315218445) (lf 7315218445)) (node (lf 66526963769431) (lf 882780298319167496) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528305946681) (lf 801731996895559718) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 13624270987) (lf 981891933230809140) (lf 13624270987) (lf 13624270987)) (node (lf 93696104730989123407855638) (lf 9298167918430513791028) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1135030266232520860) (lf 7231889365801174908940) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3195139) (lf 945853783786061874) (lf 3195139) (lf 3195139))) (node (node (lf 1220629) (lf 1080987068958376032) (lf 1220629) (lf 1220629)) (node (lf 98530627489893313900199942) (lf 9396019212) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911047) (lf 765693304271880212) (lf 16040911047) (lf 16040911047)) (node (lf 3473723) (lf 118760409858116) (lf 3473723) (lf 3473723))) (node (node (lf 270351) (lf 8264961085922410414108) (lf 270351) (lf 270351)) (node (lf 61028197556295) (lf 14966931530) (lf 61028197556295) (lf 61028197556295)) (node (lf 1657386792662171752) (lf 945849385739436068) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3375473))) (node (node (node (lf 4630585349) (lf 13086818344) (lf 4630585349) (lf 4630585349)) (node (lf 16040452239) (lf 1117024657037197352) (lf 16040452239) (lf 16040452239)) (node (lf 121510733439179) (lf 111059801817096) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615707) (lf 7748515307749944885286) (lf 8389615707) (lf 8389615707))) (node (node (lf 112710479126669) (lf 963877534855512118) (lf 112710479126669) (lf 112710479126669)) (node (lf 11584834533905444192282) (lf 1117004865827602504) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 12987084341976450662432) (lf 107761535320076) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3490065) (lf 8560235103986494619698) (lf 3490065) (lf 3490065))) (node (node (lf 1761431) (lf 918813493921382416) (lf 1761431) (lf 1761431)) (node (lf 57729259986953) (lf 14965735460) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751488355205487591464) (lf 972858889278521364) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3244363) (lf 9003056050843736145988) (lf 3244363) (lf 3244363))) (node (node (lf 319523) (lf 9298140883638609985564) (lf 319523) (lf 319523)) (node (lf 981902380672499858) (lf 16376389748) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577880275) (lf 115454224302116) (lf 16577880275) (lf 16577880275)) (lf 3219847))) (node (node (node (lf 4764803079) (lf 810743601377476654) (lf 4764803079) (lf 4764803079)) (node (lf 63225878470707) (lf 8855274923874838855732) (lf 63225878470707) (lf 63225878470707)) (node (lf 6510321755) (lf 9003056017858387312648) (lf 6510321755) (lf 6510321755)) (node (lf 114852675792889672658419804) (lf 9003056034351061729318) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 11745239183) (lf 1116999922454822970) (lf 11745239183) (lf 11745239183)) (node (lf 12550840477) (lf 9150548943038434689100) (lf 12550840477) (lf 12550840477)) (node (lf 1990891) (lf 127552744914956) (lf 1990891) (lf 1990891)) (node (lf 3227941) (lf 1044943972181000248) (lf 3227941) (lf 3227941))) (node (node (lf 1946378251) (lf 1080943082922901520) (lf 1946378251) (lf 1946378251)) (node (lf 129206509478091) (lf 1099000916034355242) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846250187) (lf 127553281785876) (lf 16846250187) (lf 16846250187)) (node (lf 3359063) (lf 1098989367538319434) (lf 3359063) (lf 3359063))) (node (node (lf 88859811120682653817520134) (lf 963869282075574312) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6241853461) (lf 81372987424776) (lf 6241853461) (lf 6241853461)) (node (lf 139104933028083) (lf 972886377069330468) (lf 139104933028083) (lf 139104933028083)) (lf 878287698908119056))) (node (node (node (lf 79791760605864921497911300) (lf 1008913530592428078) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 64324987412517) (lf 9150503893848021368884) (lf 64324987412517) (lf 64324987412517)) (node (lf 8389369933) (lf 909804095509135372) (lf 8389369933) (lf 8389369933)) (node (lf 974959) (lf 891806191956049962) (lf 974959) (lf 974959))) (node (node (lf 9731956873) (lf 1135019269370642508) (lf 9731956873) (lf 9731956873)) (node (lf 1614019) (lf 122604673761288) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 801722100888141844) (lf 7852564517) (lf 7852564517)) (node (lf 3522863) (lf 1044953867785797688) (lf 3522863) (lf 3522863))) (node (node (lf 85837127537679366701088780) (lf 1080949679992406044) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 59929625468997) (lf 14966161464) (lf 59929625468997) (lf 59929625468997)) (node (lf 7584211023) (lf 1098959680724369428) (lf 7584211023) (lf 7584211023)) (node (lf 3490145) (lf 8117540285406610391122) (lf 3490145) (lf 3490145))) (node (node (lf 57728185999369) (lf 1008908577555300392) (lf 57728185999369) (lf 57728185999369)) (node (lf 119311441748167) (lf 747672308692598792) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130803) (lf 115455969345572) (lf 16712130803) (lf 16712130803)) (lf 1080971122617221136)))) (node (node (node (node (lf 1335431) (lf 1135014318951071772) (lf 1335431) (lf 1335431)) (node (lf 164933992267788) (lf 1117005965339246632) (lf 164933992267788) (lf 164933992267788)) (node (lf 8120901705) (lf 972852292208754696) (lf 8120901705) (lf 8120901705)) (node (lf 113643491687329514818043960) (lf 8117369124431514189862) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 7453250302387237781643) (lf 1008913530995081268) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135801968320663) (lf 918834384642572342) (lf 135801968320663) (lf 135801968320663)) (node (lf 778331) (lf 7969759128750899150860) (lf 778331) (lf 778331)) (node (lf 3350935) (lf 97863783088178) (lf 3350935) (lf 3350935))) (node (node (lf 10537312403) (lf 1135039060579942512) (lf 10537312403) (lf 10537312403)) (node (lf 127008023109831) (lf 1099000914021089292) (lf 127008023109831) (lf 127008023109831)) (node (lf 15503777959) (lf 7231925398996240449556) (lf 15503777959) (lf 15503777959)) (node (lf 3547567) (lf 134153572876356) (lf 3547567) (lf 3547567))) (node (node (lf 86441664369572614215221262) (lf 1008892084880998428) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1071978770998051014) (lf 14966997074) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194345) (lf 97860293378084) (lf 16175194345) (lf 16175194345)) (lf 3482023))) (node (node (node (lf 2483200005) (lf 117658683621416) (lf 2483200005) (lf 2483200005)) (node (lf 131403384938639) (lf 7527082325669036064814) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510733373595) (lf 127552476479496) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599027) (lf 8560181054193896308774) (lf 16980599027) (lf 16980599027))) (node (node (lf 918813498284261508) (lf 1080963977066709046) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12550824107) (lf 1008923970718318664) (lf 12550824107) (lf 12550824107)) (node (lf 843877) (lf 8560172032700990390284) (lf 843877) (lf 843877)) (node (lf 3375389) (lf 8560280139982768406578) (lf 3375389) (lf 3375389))) (node (node (lf 14429642887) (lf 1134986279256391696) (lf 14429642887) (lf 14429642887)) (node (lf 57730333745161) (lf 1826852) (lf 57730333745161) (lf 57730333745161)) (node (lf 1117024664621465828) (lf 107762072190996) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3539277) (lf 120959567364166) (lf 3539277) (lf 3539277))) (node (node (lf 1400995) (lf 810743593928343592) (lf 1400995) (lf 1400995)) (node (lf 6241853523) (lf 134155384815724) (lf 6241853523) (lf 6241853523)) (node (lf 16309182643) (lf 7248216100) (lf 16309182643) (lf 16309182643)) (lf 3441021))) (node (node (node (lf 11208302727) (lf 837765199141748782) (lf 11208302727) (lf 11208302727)) (node (lf 100617462112403) (lf 927840484519903284) (lf 100617462112403) (lf 100617462112403)) (node (lf 6241869901) (lf 7231790286609372577804) (lf 6241869901) (lf 6241869901)) (node (lf 14020088513050675347548) (lf 11408965674) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 11745222791) (lf 117660831105096) (lf 11745222791) (lf 11745222791)) (node (lf 2072757) (lf 9298167931624653324364) (lf 2072757) (lf 2072757)) (node (lf 1990819) (lf 9002956940865608237068) (lf 1990819) (lf 1990819)) (node (lf 3162407) (lf 14093533240) (lf 3162407) (lf 3162407))) (node (node (lf 10537361555) (lf 9298140877041540218896) (lf 10537361555) (lf 10537361555)) (node (lf 8634058124478226456770) (lf 11946156082) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 68727060930667) (lf 8117513229723985657876) (lf 68727060930667) (lf 68727060930667)) (node (lf 3490135) (lf 14093746258) (lf 3490135) (lf 3490135))) (node (node (lf 1035923583015338118) (lf 1116991671687872552) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7852499013) (lf 74770549080072) (lf 7852499013) (lf 7852499013)) (node (lf 136905641205941) (lf 1098987168514752548) (lf 136905641205941) (lf 136905641205941)) (lf 878297594512916496))) (node (node (node (lf 9731907719) (lf 1116999921649516590) (lf 9731907719) (lf 9731907719)) (node (lf 64325255864341) (lf 8855364995867386429492) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709890977997) (lf 990868890009763852) (lf 123709890977997) (lf 123709890977997)) (node (lf 2056415) (lf 120957688315946) (lf 2056415) (lf 2056415))) (node (node (lf 3422724115) (lf 1080977173353726030) (lf 3422724115) (lf 3422724115)) (node (lf 1613893) (lf 1004413776705437704) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 9932406804) (lf 16443547845) (lf 16443547845)) (node (lf 3326259) (lf 1098999263142838328) (lf 3326259) (lf 3326259))) (node (node (lf 10478164982626875768844) (lf 7527055294175667142684) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12249124504285601103884) (lf 13154115652) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16175194343) (lf 882796790993436708) (lf 16175194343) (lf 16175194343)) (node (lf 3195235) (lf 9003002015344788996178) (lf 3195235) (lf 3195235))) (node (node (lf 3959775243) (lf 112155286896680) (lf 3959775243) (lf 3959775243)) (node (lf 119311441649815) (lf 747672312182259720) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577880279) (lf 118754504278052) (lf 16577880279) (lf 16577880279)) (lf 107212853018652))))))
set_option maxRecDepth 524288 in
private def p27995 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xed617e83b483c306f40f041dd837a07720f1c1bd03c5083e0df820e9f5302547d442638382098a133c1c104cd0ede17e83b683b706f40ed432985f20ca2205c4a9081510262548408880f12a4203426b838209aa132c1c104c909a60e08268842306fc108432b85f20caa193c2f9064d0c8e17c8322864b0be4192436385f60d8a1b2c2fb06c90eee17e83ba880b12a420246a38b021a8a229c4a708a5113e253844e889b129c2264451894e11427d0c2fb1f4112e625284b88977129425d506b85f2425282fc2fd20bd41260df904889c313848354fbf809e3efa84ec46d15291b2e365819e9c77060c0d6460389a2178a0a6c1370c0605323afc7790ebd1c163d787049a1b343471d509b845e0254106509980c6037c0ef50978a3a1454316423f8d0a08fc0d6509580d6147c195463f8382191431f826a81bf037c06d802ca127134c01081de9e4317f471bc1350549344668883c307ba0f646a04d119a220f441e68d429a2335741f28f2087730bf41dc4d0d9a1a34441f28e369a1b0f441e68d0ca1230f447914f2587ca0f44792508f82d6034c0d641958d1e128484483ab0ec21d8c3e487bd0ede1d64819819507e54236347841d08de41e4845c1b10ef605e4363c71f0d8d42260ae863d075610ca843c0a5202205da6e6d0591b9233ec1e58dcc896f127425b5085883a104c510430b80920c2a841c4a9094a10a2840c5150a8941fe2bf857d09c541f609a82a0a0f71dcc3d6c7af0f5941e624e81b108de12ca83bc5150a8141d66a58f2f078a3ca2839cd711e660f3c7bf4e4d8cf619aa1dcc5bf0771180e2548fab20c2180c2044e3b9a2a39341e78e3aa0e32cc45de83cf17150ee608a83b8937741c44dd846b136141c6237847915b941be17d855b09c541b60258fd6a0d7134c01081e0861b013418650698342052a833c1a90295419608583baa0c7418c1e383bf1b95418e6f883d31b91418602f81e0a0bf129c25483b4a0bb147428c868484b306ec12c505b85fa042c1dc5059a0b234041e38d04a0b30f841e78df2a0af0bf41dc50558a0e015c29a905380f241463c686ab8eda1aaa827c135054d413617c8513064d412e0de851503b9142e066822a8527142c2d482930986075c34f8786a093156c04e820ea08f13ac29a50458b16161c2714ccf92aa02944ce4ccd95322a3c8178a9c996b32d46668cbd06da33aa666ccb5199a0dac6604ccd86e232d66678ccd06ee32d2821c67b0c61410609b840686e70dcc1b78f30a07f06840a846bb8eda1aea81ec59f0d0940ee33485e48d7b1c7435e5039899e13443285037898e13243284fab8a3e3eaa81ac11b02f140ce20e84b28747129406c83a2a06315e417580cd045140be34486370ace119432e8599205b1eec3de8798a05715e42b48598a053127434884b4a04f031434246f98f6a1be2812c0d901f535fe81281f103d635fa812ce2303ce36ca277c4ef1e3a13d47ba44ef89de13c478f43bd822a0ef214bc2e9052d408e3538722a04300dc181501f81260d8280ec16502c20d82377c7c90ddd406e24e84b502ee40663b886c18f7a1b0280bc13702a13f267e48740818b190431f84e28183030400980c483bf06f40ef4fab837a3eaa80ad0131e3a40347865013a0260dbc1b68cd8a0273d341bd8ccaa023066c076500f82b610d2806c37506da32da805c5790b353f5625580e31fa940260498364a00f401c78e837919b1401e1bb837d196d401666a8f6d06f63c623bbc7790eed400e02581050059400631e815d05753ffe326857d0d093ff6253864f0d093fee27681ca9ff3143402c831a9fef1b54353c7b70d4d3fd60848ff3809606240944ff180ae01e27f7c6430cd53fb634a87209fd7011407c80be9fd302ec0c081ac8f271e9c3c94fe78c0e05041524fe58036004c04147358e6a1ed43694fe3804e004c1854fe1828606b2186c38706193f7e2de864f04d13f763128684861301341844fdb8c421c0c3e487aa9fb3190c2274fd7812202ea7e8c1bf17b912f625284bc9f8b18a4342400785f6156c04e8362800b001c0028fd0820f0244116820c820b041c08281ac8dbf3f1436f4fd58b1a0e8a7e9c4ab0b1a0e9a183c2f7060d3e960e082891f493f462d382589f9f04d40a546e589560e8a34fc69f0dc91cbe3b6872e9f9b08b41254fcb8cf2166c3e38fc98f921e5a7e3c7b50e691ca617b830c8d2b1a543944fc58f6a1e2239dc6c30f3e1cea7dfc2f71f7d3f0e01181289f8304dc0d647118d3e1c423c5c70b05611bf628383188d331a643c5469b8d361bf2395c6990e551bee17b830a8dc31b843db86fa9f7f13fc1864fbd821204a2375c6eb0f3e1b0a7ddc7b50dbd3ee608581289f6f03c47dac7750d6b1e7c35a413b827604fc0164fb3827a04e40164fb1826604c40164faf8c8605942274fad819a03ba7d5c06b03c11a8e2538355074506760ce819b0c720af432e86a18e261f243dc45eb8af21a4424f80cd036612d43b787750d461a843b086b50f3a10d407683750b3117962f584c90bc93ea60de823904113e9e7d383bf07a63b1a7d3cec9078e3baa7d2c1090b6a099a7d1c13502a13e860b0816506c93e7e4778f9d875623b27cdc06300ce06b27ccc04b02513e5e1e083d31abd2f067cb8bc1006200d462d4bc19f2e2f3c01d8bc09f2f00cc01c803f1785) (q (ReplayFast.packedGroup 6 0xb844c8421f93be2a64534852d14ee15ac05585970f421adc10f8951035e427210fc2d514b2277c54c8a770ad629a429685970f321ba410f81fd21a9165e2ce86710b2d1cf64ef8a9914d214b453b8a9d0d12159c2ce87a10f321cf43ca90d71322333454a84710cba18e41698a58999b29dc53489df153214b454e85670d1216743d0873d0f321e5486b899108ee197433a8ccd09063db286bca99153a159c23e80ab06ff0c041bf50d58486290a10ec7710eea1e543ce821ca1a7120c25d421d8cba19d42cc421b843a0b8410d50cf83fa08a2543c48f0975086e4c88a87152a11bc4c88a87152a06c410e90cf12a20b5410d8a59153202940ac90d1a13e1bae80c817a84370b541228a59148602940ac81fd02f61bac10d50cf93222a1c54a81b113be29a412482431532290c29686912176402a866c7770de9432e0678398a19313ec2a250c782b205ea862c17b203212d2543c991205608744ef8a8712a242dc25d50c38aee0c441cd50b7835e122c2408a77151e029c0ad817b0d861ad4534909d80e203c2543c4bb043a122c53b8a6909022a3c4ef84bd08462a1c16a82490486296454c8a430ef214b42b585790ece1e742cb421d953a087485b909ca18342e425b50b7a0560872376c18f0975087685b8a69153a277c1698a590c721bb454a868b043a254403881b3096a1dbc3b887750e261e5435a865d01de03c410b8d0583360af2376d0b705a6296454e84a5043a25443768d05030a01146f9d0330105341685b8a9d05a6296410e89510dda29a486084230292179486181911a0a381c0b2815f07a20edc6f950c3894a061c246903314ee020c18080491b8d43064a884a5216e29a425c8187091a40cc53b808301520c040248c728ddb29a44ef80710dda42de54e899108f642da85fc15b0c6e0eac21950bd8aee166a85bc99114d22a744ef90b7152a1a2c0d890bd12a201c425a8775014a1ad407850bd8d1609241218a9914861ebc85dc4b521731ddc3d050b793be2a744c88a69216e254403880a5097a179485c81491322254405284bb18f233fc6f780c1070e0f946e350b997da2f0c5f980c1070e2f841f283cd179e2fa40258fb8a16f09241218a9914861a2429685690af216543cc86e90f2a088432e80ab0c6e29dc54790b588fe12ea859c7410d5d42c628a9060a15f03bc856c7a30b3542ae0bd90a981e2429e35a86c2a14b18dc21950a3a05a197284cc1a702a1423e32e90898f2a1dc2843d09f1f6a03ba83ac0b7032141563c1876ea067016c02e81aca057115425d5005801e1b3a376cbed031e12348028bc2843b092410e86891531087631c82430492290c54c81fd0ad2087432e86ed0f893ede7db909ea04303b42cc87a38d721e8a80dc5810749403e2c085a08ed318dc3b45007819e03ba802c0a914ed3fee345847509653fa63ce85988fa718dc547471b8e361dea3e8c1150b7e09a23e7c011003a04a23e6c1af210d1f2e0258fe88bd711642f5414d837a05320cac5ef03290a4e0db82928f930cdc82a47bd8362406a3ddc1bd21311ede68890748f6b1a3c81947af8d1240aa3d3d00720091e7e253908e8ef3127c844437386ea0dca285c2eb0a151db617790208ed3127c80746fd85e21bf238fc1b51ff5041e0df810684530bac11444b5893a12d218ac2f106290c6e178831a85330ba414c41d7836e075a0eac1b703a908ae175822a844b0bac112435185e60d4215cc2e70571089e1758226839706d40e5425b8376096a181c2ef06050c5e178831686330bc418c431d85e20c721d9c2f5076510d624f84348733128c1cc46c98e3e1b2238dc71f0e351bde38f86f68ddb1c7c37646e78e3e1b9a35cc71f0d71067e3bc819e8ea71de43a946c58ef21b1239ec7790e791d263bc87488e3b1de43b446b78ef21ada36ec71d0db91ab638e86ac8dff1c7437f400f8eda003a3a6c76d0e991e763cf879c8e8f1e7c3a346f38f3e1bca3a8c7af0ea11d6e3d7875a8e671ebc39947958f7a1eea3b1c7bd0ec51d3e3de874e8e731ef439c47158f7a1c52374c7bd0dd11e0e3e487828d3b1f2434e47618f921d823abc7c90ead1d063e487408e271f2438947038f921c0a2fac7950be91e963ca87a48e1f1e5438747378f4e1cda386c7b70e191df63da877c8d271ed434946798f9e19e23e3c7d30cf11ea63e586788f0f1f4433c47858f9a19e23c1c7c70cf117d63d485f489871e0c26147818f02130a3bfc77f09851df63be84c28da31e1c26146cf8f0a130a0cfc6cf033d1b36366819e8d931b440cf469d8d92067a007c69d001d1a5e34b800e8d271a4c00750a187260d9215bc2e7056d0aee17382ba857b0b9c15e4433893e10ca1f9c4a107e50fd625083f48737128c1cd434f85e60d3a1a9c2f306a50d36179834c8967127425944af893a12ba258c49d09613e5e1ed8f96a13706fc84d430b85ee0c2a7ecc4a71fb141860de9060861b0bdc186504189524102837c1bf20dd419617e9064a13f06cc814501d85f6407280fc2fb203d0ef62df83bca0130bec8044fdf83823f7a800c2e720013fe61788ff886130bdc184509589fa1bea7d7c4891f5d0e9e25583a6841306fc104420d837e0832105c1bf0415112e253844a860b0bdc182436785f60d9a1b0c2fb06c10d7e17d835e874312ac1d0439f89560e7a1d2c4ab0749) (ReplayFast.packedGroup 6 0xfdc8e5c06106511e9627f830c8bab1b643d285d4a39316cc2f051c789fa0c128e2c1150b7e09aa3e3c0490e510c2627e83088def1bdc3e351c38b6a09928e0c18b1f3146fe0488208a37b0cdc2838057063546ee1978507208d46e61fb905aa36f0fdc8dac513065146ce27f830aa36313f48d7c04f0df546b627e830a9f6b3ed48c551ab80be076a8d4c2e70c721e0a888c5bd2221197631c865ca34f34cc77482811b69469627f8308a347066c07751a188b618dc34581b1211243fa8adc1b3019e456c25b475d819e1d743ab87470ede0e6c338918aa33f00d40f884f704fa467603c919b9fee072a8ccc16d0c9e113a8a7c68b229d465e06980d5005946560b0815f2327020403f802ca323056431c82baa31f1a2c22d84b4a31b11641a38f4aa24306cc890518b836612da14cc5f3025e0a628c4c1fd21f9461e23a817aa30b11f43e25003812206fc80151838362056c22e86eb8dd612ca8c0d1811e02185c7ca51818c261864782517fa09206fc229809902d2083c26c802ca17b14ac85e517d8ad219828bdc141081545e631b908ea2ef17bc30e4f11996a0dcc788837b1ea545d6089810f035945ce238847308b226da8b8c6910ad218dc22d865ca2df163407183a4a29b04bc8a65139a2720c0a8b6c71305793fa60ad846320691c5631e87148a9311f42b38689036243fc7f4908e8a8f151c2628548a02306bc35b86c52021142e0d7869108de142a8b5c0cf035e45a687f91679f6a03b288fc6910366447a366c6cd01d9459602280baa15342a40ba516380aa075a8b0c559041d457e31b865ca2bb19ec7ef82a4a2b70e648acc7470ee9455e150860104d145560848262a2a704dc204515188da08728a7c4b32113422432d419d83fa0672847c68b211d40c617e82fb08991c560fe90310e2a0af28a6c5f3052d452e1ad816b08a1452634481af0ad2451e0529020a1eb43d43a2514582d206b28a1c45103461b928a0c6c302f544fe36287188e2b1c5437847c582b218e43e2817a843b15a410e4fe98eea19d47f4513d809602ea89dc15b086544e629a91378d321c8a89ac047206600b2899c049060d44c628d8328844f190c113512f8d8205ea896c135029d44ae2b58cd8a25330fc5f381e917f1449e27d85e6a24b3ed488051238ec61dc2890c0cf01d9447e2bb80cf204144761a28fd4a23704dc205511982be0584016473f8ad6166235cc0ed0d721cfa88bc5b320b544560d6829b04811b3635a86cc8e871d8c3a150af8a5a01c4857510d8af203343b787750dde1ad43ce9031221a03b22f5c15d0c7a17aa285c50b213d444e1a3857b073144462dc8684a21f15ec114510d842e1662885c53522131a6436a51078b4e1df2882c0cd0af24082881c7330681440606680eca1ff11d434584b48a171dd43ce86b50ede1bbc06685792016142c0f780eea1fb056431c82bca1f70c0478650f989fe1bea7e0c4a91f812a3e0918a8ea1ef07f415e50f58eb60fd2879c423202d43c68608598a1df013418350ed8dba1c9a873cfb5096d43860d3814aa19718f41a384349f673ecc15350a781a20e6a3d1c7a301d9327e23a8a76952b193c2294a778362029484f85950eea066c35a80ec94d310541888a598be604bc1fa4a438aee432a4efc04b017926463b086be92a31b0436547c58cba1b0e36387c481d329dc17080e8844b086464d421f82ba18f415e421b993e086474540e994d22a544c8846f1322087c124895114d22a540d8821f14ee086c4ef82d5048a296452180a502b203340fe817b0d7e1b0c37786b5044a079c0744a9d82f6429c0764a8f823e00b253bca9d14d22a5410f89df043643841698a590c7209241228951148606cc0fe90e314ee2a3c8738e5f03e607c40f28e8118123844875c51521d12a3e22a8a8ea1c32a7410f8991049243844a850e980be077a873c209209202c41c74a8f8c721a2c2438a8f02ba0af438c87130eee1c743dc84b308660f0c32d50e5834e053a384c6c50e11438e34584710ada423e84784b4a1c329a454a90b783661a2c23a84b50ee21dd436086b5014a4046808817a94d329a410f89df05c2264425d8455049242dc4a850df8a2a077a534ca9d043e12ec534848d031e29dc2b6824912a202a466c4a69953a087c25d845513be264486f8a7708fe2a3c534824902b625440d78071014a42aa86fc991097611544ef90e112a206bc0538a6900e203c4358873921bd4386124821ea1bf15b41bf50dda14e03a286dc16508a143662bb8398a1af147c19450d58ad2165a868c1a301f5427631b8434953307d462047d38e3a1f0a10fc7d305c2087a113c35508a1087e4c88a990fa6087c16a8a5902b2341454a822712a20294237859583624342113c9df04362a6410f87d305aa29646828a9508de06c43488159096a1dc43bb86c102f6086410986f50e321e8415e86750486165452181e9044d341624584ba8fa72a6410f8a9d0fa6333454a82d314b215a43cb8a4304862544236821c8f5f0d547ea421d8d12087484f47978c721ebc2bc81fd0f2e1bbc3898d050451067631c865d033a1ee43778228999b123425d47d395322a7434489910fa62a5423a81b1096a15a410e47d393be2a6410f8a9d0d1215a4534852d0b2e1e643ca84bb08aa11fc3e9865c8e7b0d542cec16d0c9e114210fc73d043e))) (q (q (ReplayFast.packedGroup 6 0xcbc6194b83867a0cc471f4b7da0ba3e6c0f04b75834a2dbe888826896cb12ac06c81ac96c7117425947a5882e1e92572c49d09422b92141c24f05052d4e2c284e2969f03348b3909e969b15a434485989693033c2bb839a9687026c21f836496330244107479f8f3e464c2539144962b15dc9164b099f62052a2a8c3c507ba0f6c2a88b8a95ff056c3d84af5881e1de489184b0950706c40bc48958366463a3d8c1b102f51e9634791768f1f169c12c4753850209e459a400d801a0f9a08cd229173d003608c9229001a1e945d383bf173d00360068ba2823341ac0068119165a48ac34185210c622c545d184a916de186456183ef173d1a9608080ff16c115469148b82801b00342a88b808d37062483645518232152e9218b2c801b00341f3d25d16310ec611682bf21d2133c105400da0d6003408c83b0877b09ec0e543b189d62cb49158b4116e2010c93381f30396475c92b400da0d600341d88119165a2d145bb81f3077a09bc7fa8b64877b0cbc2758b2d168a010c0e586db0d5605247f88b08876304641458b2c875b1a3c8c1400d969a00345b781f303ee2bc41a5c04500be49e2006d06b02320f1c596804b0696003413683ad24be2dd4137928316c50eb692f8b42869700dc021814915e100361e3832f09d60bc493784a706960ef434a83ad0efa00340da81bb06362cd41d5828911290eb6197926f0952129c1d683b10b5a0c6c54180570512052457a43bd894a129c369872103960c0c5a1836924e90d2e275854b0a9a44dc59d81cb23ae052457f4319857e0b92186c4a9094e417c1db84c9002a1bea08cc119061a0c641a5827b16d248a41e78b7086970c64914830d09da41ac25284a906960f6c1e78bb916e207cc8dd860b08510d2e08c8b8086330c3401f84ed036a046483582f124de12a425384ab06962d245c5828107a22e0c17e83bd076e417c5ad80fd0046007426885a309ae0d9c5be831915f6418414781df04b21a6c261822d0aa22d4a1a5c30d09da06d408c811720d60bc493784a9094e12ac1f29071169e0bf41de83b720be2d9c07e8023003a13442d184d704ea0d9c5cd83e704b20a3c0f0431989da06d4178805724ee1b4c34a86930efa0d2c18c43e78d36130c2a68bbe861b04641868b3907ca2d1a186c30d24522d02186c119079e2ce208cc1190992417c27f8b9f07a22eda08cc30b20d64a1c1868b03022e2f0491b82ff167e015c19b845505e249bc0da84ed03ea3fc43e486a50d5a1a9c30586950f1e1b5418c831b0a6649dc20985ef0d1a09b4140827b0232187434987b10ea60f9c1d6877d069640ec5cd5287a50e2e9c1e58b9ea50f48a45d3928587c62eda941c1891f7941ae25584a9169a41ac5c75281a3da0c9293fc6db0d76047293ec189227949ee022927981f2020a93bc1f503951c9639287938f2615ba93ac18b09292e461e68b90a4e7045c833527183e6072a937c5070a062e3c936c4a909560c8a935cfbb0d492bce0f481f515e549a6048820ca4cf09b49158b7104de3fd45b0519d80aa467289bc4a70956024c1b34fb7809a1bea58ac333065e2e1a587cb0f247a2c525ddc1b31f6d2e665cc842d1775411e89b9046a4cb00c43e44b558432084c5aa5263867a1db2930c50900aa07bc0ea525da4ba2ec292fc18d094a129c91a51e3867a478a92ec219167d496e2f88782a4830cf41978b8f24822c0a92cc33d03de01e2923c683248d495e0a48b04a4ab033c0d990e7a1ce03ba929d22b170549460848268a49f1294253846308de2b62926c5b502120a2413447858c361eb43c2524ba0f61882924c4a5094e0e1c0c78494a48f18b48415245a0ce490e27f91aea48312a42559220a47f00541db523d894e12ac91dc09d0ab60d9a91cc5b504d148de1c0835ea46b19a424b5233803602ea1afc4a709560d841af8013098e1ca2918c4a9094e4892887c0d1221d48be0d890b9096948b6348909f217342e42cd522b8952129c91352298b66417a913c10b076d489617e83bca4470a040e5522180c20c9286bc06b21ad487e83d861ca43b44dc299521b80b20752606c2131819486610c8be6a413482418252178d021682909c643089548462ad8364a413013402784ff241248449095215845a077a909c3d119b5484690483d11bde48241e882191ee9483e2498165093548360b28452a41331849048d58a4170afc1345209843233fa903c2771a450c66283833700ae0c626c9c2171b2548162849162a4071a7c36851ffa3fe336a900c507066e14d28ffcf75043237ba8fec137080945ee303917aa0cb10dc83241d389ee169c0e582590df21b4a0e8c1b703a2074c80251fb81fe0472804c29105611bfe1c2900884b7096c37f86d0a3f3131c26b85e08e4f1a7c39351f7803602fa8fac4d1099215128f9c015004602f28f8c05500e547be2838532a3db004437d51eb8b66415a876c1cb21da0c0a8f4c1890185479e315853ea3cb09f40e551e383ee00dc8f0c7270d5a01e28e8c20b23a208228efc6ab1fe1477621b83b4a377010c8dd81caa3b7185407451d9807e07c48ce510989ae178a298d1090a6146ee36a86992375475e01b83371fef015c7fb51d5a21214ca8e9c55106a1442e276910b0e3d3fde7fb80788e9b1d3436d51d1899e006c0f151cf809e0c1a18ac5070629402621b9008a39b) (ReplayFast.packedGroup 6 0x2f5272ec4f3039536ce72e82151b654a9e34890b8a4374b5490d8215254d4e2e0a58153271304dc21447179e0208646de46f38e2e1bcc8875387a2ea0eda9c2c017004a030a9c1c1fd221d4e06973852921714dfe294859a9abf357c1e68d44a1e31a44878531f834e03ea38dd0ff0e3643f2862c5d3229d3c4e0aa931e8577099c26e8fb083330a5c0cc82ba9e2306cc8624cb58b961074236914e86e732d4788837306fa0de478950c5814e11cc862537d80b2075a383c6f30e0d4dee22f933ca6f3108c0a753779dca184c77453759dc24dce7b486151ec9195e3ca8656822b04541dd5371984e0cc4768536f824a052a18ec0590639163e0d9858e998f331c19b8ce2a6db0cbc8f7536b82b21ec29b4c51706554d9e2da8266a6cb03641d0536381aa01b279ecc3b1e7a0cdc7b2536198763c5c1988f3ca6bf145c191535d88fa11a456c535b811e02340d65359809a02ea9abc011002603929aac55504194536127914ca6a728cc20a8a24a6a302640d6533f9f624cfc016521f883a487a9a7c181018544fe26f83ba856f44fc15b50558022006c0614b63893a41545b1534d88e2116c53852fd88ea4bf48c3534b8aaa082a983c0ab260d4d262b4856b14f14d1e21384bca68b143c2a15343803e0c9a9a0c10923814cfe090814aa67b128c865863d0f511b0e23d86c2a06b056481a533b837a070415153398f72196a3d4c7630f514cde287853e96a716245a953358d0e172c30e4d639ac60f046a453338032009c06153318ba2046c0538c6884c3098471b532f84f236aa996cddb0662373a87ac0cf21e9188e2d985e68c3f188c337861ea65705941dd53218d164c82994c16503214c9e31c85cb0cb54c9607281aca43f1a3c2e8846b243d4c8e2e9811b07d14c8623884ae8f631ec4258531f8752114a98ec09504194c6e82b8452a6332b4c2e88a6aa62f2b8c2e88a78a2273d9478b832f1e791d0e865874322254c5606890f5825e43d2361c65b0d8605e2989c5d301d10ae631c82b88cc311dc2e98660a1eb0c442f990f4a6230b444f94e39970638e2987cee51da60cbc762521fa43e12ba986c47706fd4c2e1d58f60a613059424384508913122486d53078d0e17342b6847d02fa1b0c33053058d1e12da981c33719ad4c06740833d1cd94bfe09783f2a117422c25a52fda03212ca97dc68f146d3fd67fa8def19fe4be613c8da68f6340643d852f785a209ac14652f599ae185466d52f3978e335c19e8cb6a5e30b5416f82688dc71b8c7ed52ef8d1611b425950f5a1ea0e6a976d2ed1bd541ae8358f1ea5db41c46e346a7815611cc97546978d4e1a5a975c1b1218d4ba6228844b02d2415a973c691096d4b9634884aea5c70cf419b8dc2a5c32f9c6e3833d1bd504fe09f81e2a337466c03952df8a0e442a03bc05700ee47ba90dd21b18814b7606c808f01262d9495b83a0a5b713342658b08863b143418e416782da059c1dd52d982820a9a96bc04303953d1e6208f71066e3d0a62acc551e6a0cc47a3521b9e3a0cc47a14fdb8a1a486a14ccfdb05314b567368e730662302295ac11125694b4e0ad914122bd4b4695c845082ff046c0bec17d032605fa846c11b21194b3e0008302a53b4a747b852cd80ce0782905c28724154b2e7048bf1067a3742964cf01184a0cf476752c7870e0c1a956c08f25594b160c783889bc73744641836f1bc5163e347858ea58715a42b58ab8a583121433552bf82da0b3a95ec06b03bd408e811807ca57715a42b58a1aa54f2f9c9538dc6a57305b40b282e4a56f01a41ff8328a56b0b041344d6f9a8e35bc6ba52b38d0e173430e5233802248ca958cdef04e6369a957c5e50a014ab60c280ba8e5f0db43b646e38dc61cbc7fc4be586da2f92955c32d1ba9440e21191528e8b440c3a252a997e60cc46ef52a786623752952c03317c14a8e162820e87eb0c441fa52a18212099a828c18f01813c2e19b833d1e1501de8288076a53f18547c6529d9dce18547ba50558c7a41526e2c0230175163e210924b096d08ee11d858e98ef31dc6e2837518e531de1bd836d18ed3d5e79c8f5706de33c294dc037067a0154930926b00ed4a6602280bea52f285c2b68a38a43b4874181529581fe1e3a949c01b04192bd622b8af4a3e307ac8f841d384ee074a8bcc45b22f146ee27591baa3b309ec8ec517d8d1245f28c3c1b1230d065620b819496eb04445ba4b6383622d8a5a7c1b3169d2bfe22e8afea4ef13b493b529181f245921dec03f0779444e0689112a197057486550bf88c642fa3dac49d0f694a3627c928ca49f11e4927520583de481287fc1b121fd089e2428226a51f036480d4faf894e3eba946c043060538f628385091c79498e2759262a51710dc1b25289820a04a2938c4eb008649c2943c4fb0c564202941c50f0a221a12804c1e504de402290ac51524291f1e27e87c6852f17c414b5279896a45641cd526782ca113a92bc27b04fe2fca2e0c6810cfa170483f523789a6132c29f521980d20c92903c1a10321475e2a98366a2ef145c193514580ca06b271fc0d5035935be1ef83e51add2e6e8a28b9b1c7e0cdc78d4b9b973630aa8a2d145173630a28a2ce3f1e1141c61978dd4a0d73d141978f72a0bf2f1c90c8c4083ab14240ea4ff59fea09d41408eb09feb481c6ad4e3f867a0cc47a04b9b987e)) (q (ReplayFast.packedGroup 6 0x325e64b8e711ba2084c66050c9852227327bcc5090a653c9e31590c89ac7358c6b58f2d079e3de26b1cd6307b60f14793513b8af64c52802c1b720091eae25484ab286d1c0e28a85428e0318ac88d4283809a43e20ccc5cd0c721a1c12782ab03321ee432d85f10f561c0414183d725650666381871303313fa623a81b1229d264623087788ec7118c89d466f88c63fa44c887788cdb19bc33683ab07e610cc3acc7630eb1162e2c58684a8730a2c0a746eb83621baaa1bc513064550b6242914a82d705aca16541d808a50728a0d1410cb550d627f85e0a867144c8e5543189fe0c12a17c4fb0bc150b60b4802ca85716049a254298a8a1682a13c39f07421a040d3840a952b190c229464b82da2a52323c6470c96138aa12c0d9074917fe28885ff09c5508e1168ac28007128c24f8002a8430e0c8774feb81263faa963c04d258d507e36d807b8d5601ea8f2c1f323c90d3e04980be80071cb434a87370e420d3c0018302a83b024c016541b803a415aa0cc08d01261b921a6c4a3093e15341a643158946128418a54178092020aa0ac1f30779504e085802ca82300dc8f0d1e1060509662d68258a81f186419f8538a81b01fc0a8540b8a9a0d4a8f1c05523c550262bb846f245d01f6212807c96a7175c2ed8b52a65b17f434252e3838615a46df5211813a4842035c06b28113e6e29e853b09c539be2fd862c9cd73e6c0f14da19b420a0413b8d1e980b39ac737833718092f865f092e32659502628f832697c32fbc5f0832f17c5458616391609b4333ec13c8da0a80f133c2638544a6334c4c98c5405a62624842e888aaa627172c98945b78b7616dc34254038bfe1a142dd840aa80314540f046a18d420af29ffc6870c7243f42d8c6a10cb516be2d885af0d094ff60d780a502f5451e0d79146a7f71a2c23685d30c72422684484ae96e72dcc0d653f98bf217dc27153f78aee16629fac69123154fce2008069065101f62fd840880f701f4000807aa7e315e406690aea7df013484a53ed8ba2172c53553eb86464d7c9f4c51b0d094f9e941853ea6e317449f34ed9a6e23b6225cc42709710586091811f01be06b40b08a8e9adf35d47928d6ea7cf03a42e98a3aa7cb14a44ee53e3837a09029f0c017003e020a7c8c4c50df53e0e03283249eab3d547c8842d1f054dfe346937e9eff11841d58f7e8def128c175857b0dee08aa9efc863118e1e5c4744d4d9a9a355a93fc03f24fe072a9eec2fb05ee0e229edc4c527a34f441cf53d98b660ed26bacd751e6d4d0e26a9342a7af020c02d806107494f560e1852b055e36f215dc1c1026204d415d53d386464f4619480650dc94f3e0308082a79b06bc05292d2a79719f42d053c98a4216829c0c68d2701031629e853b018900360068baaa757144c2a1522f8d2248ba66ec3e1079e33726a6cd3f065e35329a9c52d0b2d47c601991f0832b115c0ca423b8aaa08ea96cc4f92755429e2bd90a6a4ef00d493b42618c020982244c64309114af630392d89587147c95e425b8376096a55fcabf1596103c56152a7a54e4b9a842d353210938a677b8db903d238a2727ce4f03e607b46c24e4f9bfa079472753c79dca389c0f48db4a78b32a410b8e5ea7873b9c654837b1d89361e0f681f31b0d4f0671881e91b814efe1bc8ca89c5738ac77d81e91b754ef607c8d90957f107455f4e678a1e13f42a14d91844a399c66c82131bd9325e64b8219042e364264bcc97042a31ca9ddc90907562442606ce09181a33ba9dcc1e919ad4ede9db8f0906663c6a9dbc339065a3d028bbc06122ed4e8e3db8d1107b60f046b250ed87aa0f4c78f50bb80be4e9a222c09b088a05ba745c4f9008643b265cc3d1197135d67c183cf1ae93a0e7418d0ba746342a741c3cd07ca34026ffcdc71c6a07a478d421b843637fa612cc2517b930e67ae8f3b066e30e2733c2251d05366628c81dc98fb1a4485d85988477146411d4c259b1e085c6384225984a08541124c2598f2085c6ca4bff97fe36fc63e8bf097ff309463e81e517fd309661281e71c5d31f60f881eb1b112f766df8cb10426399a5e1cbdd1785086e10d8d99042e31f25eec21704322f726ffce8b19ca084c6ff51d38116474a9dac3c507ae3dfa6cbcd9d1b220f346cb53b383e2079c71853b183d6362a802c05920094ebe6ce83e519e92ff66988d3d079a34d25fbcbf703e607945fe4bf797ee308a9d6c1f503ce38b29d5c4f109d638229d4c4ed09e613e479a53a78a32077a9d2cded06da378294dc519046a077a5fbc1e917ed30c60f4910a985b07bc94d4bdb97b60f941e78ef297b73b441e88ec697b338bc10a8e0e97ab30b45ea8bd9079a2f6a616cc2d07ca0f3c6254c2d98620f4461653a3879e37e29d0cdc919f60f446e9539f88e61ec60d887b0957f104c55f539d983e36e40f38e28a237446c214539ba1de2e6a9ccc5dd0c5d4d4e9a9841908422882842d08514154e5e9cb8bf9a7322fe45f3539983d607c46c053979c4e36d40f38c1aa72b3b9471381ef18354e4e213854697f307945fc53919d8a306c19e8ee4a71f282c20e8a06a2533a4489453018a5e14b45704e919d2207bc0fa8d809d2337ac0f38e46978b4c046044bc3978a08545e14c0d84263a425e5cbcb181a2fc210dc21504354e367d88150a0471db401b9022822b16fc08a52d5807e) (ReplayFast.packedGroup 6 0x492c45a88c511821fc4457524b826a38dc83e8683046606b28b8c807048a1ffc40d881f038615a46f64f7f9efe40bc1708807048a1ffc40d923727a940be7bf82e110393dfe26e802b05c2202c9788f208fe31a242bb87f10cb9225e2708f7f112d101617c82fd0846101244bc245112d238617d82fd118e192c47048978e0202940b88027003202ec0d78455074e0bec17e889711fe033c07686b10d824ff4863815b11aa192c48848978e0202940d78455074e40bc44b9171120623640678159153945c605281af0d1215a43e29493119540be41e949310a9225e17e82fb0c961c0416880a5035e40bc45588970d1215a4969502f89ba132c26981c318e2320c15482af0ad2231449085fd0bd2150c3164f7f82e2009c00c84d905aa083c3b348bd917a45ec48347d7a2f622ca380c3a7004e00643f787010fea09143fb87d701760bdc17d87e9071a1fb23f8d02d16991fa617d93e28faf15dc246848f09061fb43fd902f0fe51c0638082450fed1c0638087d70362115434884b50ede1dc43b086c10f2a3dfc3fc87f10fd20bf417d864b0fe645c416a87fa8fe31a4422a82fd25d602ac3f6865d0ff612143f98779080e1fc232ec5690cb942e63f3917b0fe13dfe22a87010fae0e9c3f785770fb63d56295922e9adf1a3c25784210fd51c0612284550e021f9c3ed82dd0fc60aa41d387ef05f61fdc2bb86911ade124416d84890fda1fa40cb87f29adf1fec97187f68e03137401587010ff20b742fe82d304d238da380c70105ba1f8a380c2f905fa45ec3f885ef082e1a3c3ed82af048a1fdc295924b095d138627082450e0131ce85c84ae8e031c043fc92370fee1fac29482f705fa3d7478d83c71ed51c0625c87eb0fea1c0423784570fae40c43f94701a90a0bdc17c82fd1ec63c647ad8f3f065e0f347b58f6f0c521c02270c4e118e5214642889190d222472428c68d0d1e245a270d03109ba00ac26584d909a6091417082d305ba19441348851253613842a184dd099617a48188e6f0c6635bc17b82fb031205241c88373225220e26b7c2f705fa37345ed8d6f1efe09f40f9882690a3137417084cb05ba17a4169903105ee0be417e9237280a3d540c48dcd17b635bc7bf81f322f6209c42a8851105606644174f7f85ee0bf46e68bdb1ade07cc42a88451efe21027aac2f705f60bf41c88373246e3d52a4dc36d1e9531ce0138019017631caa4cc80b22f620528a4c2fb05fa484a63dc57721e131ce1d382f705f60bf41c88373107223ac40880cf048a23cc2bb80a5229223dc16f888d038631fc63d83c718e5525e4468807113e225c07480a9075952561a38896a927033c2bb9148a92311ec2368818a91f1dd435a9120a91b009c17b801905f602ec1c5548b890640c29c0c421270152262958b14a90f121c8184a698ace16621d3c58d074d1d761888a69082a1d721d3c2f905f6038c1d3548585fa106c20f84111232101c483470185f20bf4380503182ca40c2a41c47708be2452a40c581073d3f4e0718fd2a53717f415282a3035204f494d8684a8ff18dc85f86870b964ce63b09338a8fb16ec1da4de3a1de473c0c84c7798ee378aa3dc47b13594e3e9c7841b083e28caa3ccdd31da209ec6a55477802a004c0c3816e88871a142219450a8eb177c3195473a5720b2481c50a78a36181c8e547458e8a429aa38c15908e602ac375546f93e60664506546d88de1baaa35cf171ed20f946a95469884612f2a33cf1f28cb356c1e78f60a8c711d40d8908ea8c3146c2fd91caa2ef0e541a84da18b0245da1d7cda1075d340e6b68d0304ee349a884c4c7221137c66e58df1079e340aa2fc5b307754ea63408630a5b34ea496c8dd109ce373aa2ec5d70bb6138a94fcdfd0c2a38027c6d29f1f1535de6a583d51a8935ae7c68d6b07b235da7c6c3db07ca3e32a2dc18d0251516628d85fb065544fe89f8cd6a6d301041815305807a48262758509243946f62c09368a2b348241834407826e17ec2128406a187033c20a90c322b24fd2823c1b108ba12d2751c56b08e631f23bfc1b326091b3e09a92cc8a9f0cf48239262875f3a8c6e9400f80ae141c17a803109ce06e4043854f0efe1b3c395800f075e46f2a2bc557087a0d92a2ac53d27f1514e04e855b041951462db83ba8a7f1344264853ea89f16cca26c43707754dc61369370a89717f482752d388d24b4a3b3c0bb1b211d1e26384d70bd10e66888826a832f0d1c31e815d219610d43b381970e8e0e62a09c23303bd38ee0828129028a38ea96ec2c104d50e8e04983a30b124b7425e40f1808e504a075c0eb032e03c2a24c74f0ee110d625a91230869450e1aa84850b02450a3a9cb210ea62d1aa23c4c509a217a2a22c1dd03b6133c94954438142447a9a8c209012a4d42a20c579287f1a4485c93f4a21b1a4488693f4a87b10e41da4bfd9a760f3c7674bdb97b62ff2a1dc5cb13c14c5698a8cdaa62f4c4c98b53e385ee405212cc10304b14c5678f837b1ee944fe78d837b1ee133be677861519e13d5626584dd107223d447988f711de14ac2e585e11ea93e56089913f22313a8e6d08ea304ea352a27ac4f109d613d47ca5301a60228642948a169dd70dec6f64ec99d923bac1e78d3695df15ac2b68aee8a8313542668540a567133c263853e9ce306fc9f14cc18bfa0a9212fc25f0541)))) (q (q (q (ReplayFast.packedGroup 6 0x12361738177117a4dea244c85105ce05dc20f88fd11fe23ec24e819508ae18f445a84af0be21ddc3c384338af2028c435417782ee10cc46b4177903a05dc24682fb05fa192c24484931f25122616d87688867107c246891902ee23d440e891d08d64b943b787610ed21fe417d887f1242122448990cb086521fe20f848d123205dc47a881d123a11ac97287750f3a459c4288a68903b09243fc47698ff205dc47a848d12320be417d936b092a244c3b4928f231a24023b4c81d26d6244c0ad887f0ed2123448c817711ea11ac42887bd02360b7c074536b85f60bf432588d710fe123448c881d036205dc47a846b083e4daa43fc81d02ee02ac47a4769891a246440e81b10ff205dc47a846b083e0be417d82fd1242126c34592ef1f261dbc947876112021da4489864b28e2235a3fcc7f9091a24640bb88f508d6107c0d984b10eea1ad4054910110fe0e9c8908900a41f0bec17e8453241e112a97ec49127b9123e20f84ae88672a544804177891a246420f82f705f60bf40bb864b1a16235c490868b27ba121c40e81b102b2123c97e4177a7ba244c2198491103a056c24689190362115c20f82df01d2046c0bb91038d821dc4258417785ee0bec0bb848f81420e32219c48d1226137426585e11242125c247843291cf0494473489585ee0bf478a83e51ec110ce17e8637091a246422b87f9112a1dbc3b091030866057446b8f6105ae4c4a881c2f705f6440ca55c18b0719440e17b910307a20f3c78f510385ee242e6ad83cd1a7d123688188f5097611fc489840512160eac24648e785fa3542246c48d0a4e240417c82fd11ce4d961888f3aa20752ac8818913291642e2881c48d0a4e240417b82fb068e3c32246c02705ee006417d848d11ea440c4908a8726ca02f480a54af879a336a9b2d10312421384489848d11ea0bdc17c82fb26ca24041a38f0d29570c044735103891a23d448e84dd09960bdc17e86530ace17847ba8f1d079a3d7a246c0a310fe0bac25d848b124211fc4898637093e52ac1b4848d08aa24748b382f90ad2457c3e187b90e3a1e0c85f85ed2206242a7c9c4dd0996178447a891d05ee0bf449084770ace3cc67be8f31079a3e4aa4ec0a310053d5e17c82fd0bde3d5a886c1b3221946a617d82fd0f0646a431b949c91270be417e85ef0be2224aa56c4cb09a6151245bc5f1116d1e1645e94a1083e52542948784917b0be417e85ef0be222f2a55c6890d0e2472482c4a1093e2412925c2eb249542e61b48700916b0be417e88b522f623e23d2c2f905fa42e230ec68f083e0be417e861d0f4a3d5e2f88f5690bb0be417e885d22f621baa54c2f905fa21048bd882aa9330be417e85ef0be252629eac41f1876009c9ea54a7920a45ec45d46578cae1dc2a47c3c51e45241e1df8d40883f523c20f840f120d521617b82f901f22e6a483c907290952960d0814ea94715c41cf5485a90a238aa50c2eb293f028c43b549d921e192c46854958aee15e447e83a710ed241e483841108264d1c4734907881a47f420fd495120e237c20f93471215525620d88dea927206424888f0891b207424688f4a91f10348fe4769868e1da2a2dc0a3212641f29f1c8cd0c962412992c249264947f617c82fd23f94f56948821aa74706943424893910e45ec449522d851648b2655c219195535766a18d5d078e359a96bc4f925ad0a8e2fe82a2a6fb523c9fa52e3820249fa7cfc4e1080a122c7cf43b38942127c1d952d3810630ea94dc4bd092d49e634592fca497028c4314c3b85ee0be49b08c3b1dc220dc0f88de6a45b00ac00c945a8e5f13c439751718af215dc43383a711d5459e2bc857712020e9c43f51238cf618ba86cc50d26f9401617b82fd1a223cbc7bfcd6d079e3dea7abc8c522f6243271ec4590e85342e2429148952b0be417d936491570bec17e8a94914710349d148978366459c25a47f1891a4f72202c13708091d2623a81b10d16103c85f912309651c0617b82fb26664052293c2f905f65202270c4812291028e12180a2891f0bdc17d80b70719094617b82fb016e12441c840a3874e138438088970fe23dfc1228d0b0146224445182510f42228c4488577004e136400c8b4d091e22aa128c0cf08aa1ddc3a4909f21b2227c2468483292a2232051c0a30032009c26c8251091f0b6c248820f017e3642128c2510e02213422a8855043a2122128c70109ba132c0138019091a123c2f480bf05ee0bec128891f11e6174c2b68f5684a309442b4856b11ed094666c80a91071028e26e84cb004e0bdc00c82fb0146123424785e9017e070c63b88f311ee15a42e98e0c8147070c0c78021051e134c0f084dd0056099c3808455074e0bb417b82f905f645c463b88eb11e623c4067857703661a4493c922d18f238f46d38de11b0237b429380a30112094c128854d200945c617b82fb0719342e12284dd051e00ac7bf82670e020e9c01380191026201c40d80cf0aee02ec3ff81c322e2342c40c81b30d2242bc4074d0b900e137401584cb05ee006417e848b103e04a42f485d31a160eba8b8c2f705f631dc4084f7f848a0b7c22a82dd074e204c7bf881e8fe3138444b87f122e20b7c3f85171912e138422a83a705ba204c40f82451eff206c2bb8689169a1e643ca82d10cba20323f8cf7f22e2091422a83a709ba00ac0c382d304d2) (ReplayFast.packedGroup 6 0xbf431a863d241a2452043c4dd0996003c2f08177083e008417b84d305fa056404381b9032e246c34781b109661dc436080a3110619b446281e302f2045c68681cf10a919b6043800f02ee06e40cb891b0362107c34784b30ee21b0417c82fd22f6056426e84cb0bc205e408b842920090ebe2bd85791206149c48f419782ee003c1d78087037205640b882b50056009c25286c3032e1a3448f80a30a4e12ec23f816f122a093420f8021004e19b409593248d870bec17e86350c7a245431dc47f0895065e0bb82e7001e0ebc04381b91eae0be417d82fd0c76240c1d38527216a220c48f9427120a24542bc8197121918ee0bb800f075e021c0dc8f57097611fc48a863b0d2f028c441463b89460b9c2bd87870e3a1de4126c405121906e622a846f0976246a043c47b09ba132c00785e10c7205dc34385cb0cb61ee43899191010e06e405182f705fa2f6c126909320fa34342198291055e20aa0dcc5cb0d0e18e432d87b90e264644126828c810f1374265800f0bc2056431c81770d0e172c9ff865b0f721c4c8c887c30d8a1efc3a8841f022e1b0c1f583e902fa06bc081841f010e05241098e00810f00f404381b905da0be41098bf31bbe0cc402b869700e90ebe007863b0c720ebc47b463b801e1c0431d473f880a243417b82f90a4e240c474830106223c22380c47908f623da31dc00f02ee0ebc47b86870b96196c3dc87130146462443343af82e242e2007c70102ee003c2708d0b229211541d7863b04922a5417e8faf26660bdc17d8243202a23c4475886711e615ec7aa47018c76003c68584e102ee107c41c88490d1e51c231dc3af001e452422a82fd1f5e13840bb88190ffe1a3c20f84af0eea1e7431d824910351b261e888948c7714ac805949c875f003c17e8faf1a1613840bb83af10322044a4c82df100e487c15787fe875f003c685914908aa13840bb841f075e23c434781b120f21dc4360903505be22321d7c00f05fa3ebc27082b502ee137401584cb004e136417b80190c761a3c051821110ee0b7c42481fd0bce04a4134889f075e070c9d7463b804e003c685801905fa3ebc05e88ab02aa13840bb84dd0056132c16f85e7025218ec3fa908d0fc518ee16f841f266251c444f443390b2221c0e78826832f1ea43bc400f801e12ec0078d05032e057431e84330c7623cc29388eb0146219c0fe86f3057918ee00785eb9a0a2a1c380443382ee1a3422a800f1a0a2a1c0cb863d093e0b9c17c82fb05fa10cc40894990bd61e1c99e871d10261de4a1388148bd70be417d85710aee0e7c4094433801e3414543819702ee0bdc17d9333202a10ca248ccb7091b52bc66844339a0a18f424f82e70866122634682f905fa45c43c385ef0be21f5c47644338e3a3e7c3b142518aee4cf20cbc00f004e0bdc00c82fb150e341447780c32029003e0bb800f032e243c347841f05ee0bec21988ef0a4e23ec24487f3071a09441c480a1102e11540ac86ea8913107c8c5876f0dde028c9c188728867107c12487f30912028c4394197801e0924219819708ae05dc20f84dd0056132c17b801905fa0b8416f84950bce04a483985d1292e1f8a244c1b30efe02a48924433832e003c478845f014621dc293874311f9065e00782fb05ee0e24248838d004e006412480ba801f05dc17c82fb05fa21440078197122e24440ca89090866028c43d857b284e23fa219c2f905fa0654484917b118217c431e849d08ae0b9c20f8b630f06206c3b787b5036609443fb4197801e214420f8197121e10cc47d83a7152a21cc88687f2886710cc3778577014621cc06890ce8867107c3b7907927ea205c12887f2832f0b9c31e8197093e21440bb843310a205dc17b923711c614a43c283cd1e3510ce24f9495117a1e1c38e876306d2524c9ee437587564bfa0cbc851032e0dd454a84890aee10ca244c8510c7a127c1738177083e065422b84af0ede1e0c2f884890a5652a2244c41f18e50dd631e849f05ce05dc0ca84570f4a17c41ba87830ede35ba1bac5770af21fbc1d387de832f057431e82e703662bd40bb841f27ea1dbc24f819706ea17c43c185770af223e41d3886e86eb107c88680a310b9065e20f93f50ef61dbc0d982f905fa065c24487830bda102c09586c9019a033c1ba44898aee15e41bac8b5074e21720cbc41f27ea1dbc2f887830aee15e405182f905f60bf4a13886a801f2144173817705f20bf439f800f11e223cc8b888ef0fda065424e84570c7a427c24688ec801f05dc17c82fb05fa065c244800f122e24440ca94271211003e0cb8489074e21441738177001e127c31e8375117a525433c879d26fe238a1bac63d093e0e9c42882e702ee107c17c82fb08b212bc3bb837529461e1a1bac5ef0be221742f587a4801f0b9c0bb841f05ee0be417d82fd121e21cc3fc87f308d6127425780cd288215e40d98b4f0ede1dd463e86ef0f061ad41ba837b045218ec0778f07001e3c3a0cbc851083e0bdc05187690aee065c48788730fe611ac0d9915b169e31f4050900c8ed3245c4888e3d10f51cfe54a84890ed2028c39f85770af621ea39fc851083e065c487891108d64b943ba879d0e7d1fe617c82fd0bde17c4a534769894621441738177083e0be417e88f111e645c4477819508ae18f447692e5091b45ec3b7925b1165065e2468459032d)) (q (ReplayFast.packedGroup 6 0x6e425182fb05fa192c17682e90be24cd415680a306261e1c31b8844862715ec41142ed85fa0bec325841f02ee064c23681970ee21e54096868f117618dc32d425b883e05dc0c9846d032e1dcc3d6812d001e0bec17e825b05da22bc32588bb23420b4c40542ed8be20aac99a425b84da137401582fb05fa096c325826928b5096e20f8177032611b40cb87710f2a1dcc3d6812d0d1e196c3398637266a0abc4224193825a05dc20f82fd05f6003c46c864b122a115c0cb87730f5a187426e84cb0bc20be40c988c522f64c2c4864193855a2152096c1770d1e12b40dc84a3001e107c17b82f905f60bf42e585d10b9e171ca0288d91eae192c48a8457032e1dcc3bb875b03260d2409688c505d2096c1e684311e120e5c3c3425b85fa0bec00788d90c96137426585e11eb622544738496825b0bf417d88d90c96245420f82ed05f245ec12e890d07563cec1f98ea7062604b412d4251810e003c17d82fd1192192c47741b98372137426585e1001e0bdc17d82fd04a20d1c78f8f61078e0f3c7b7890b0716232c325836e8717094417b82f905f60bf41d0839f034619f4229836fa956125a1a3c1b902ee107c2e5890312360e9c54a852711061fec886891e84a3137426585e1010e003c0bb82fb05fa232447b88f10c96172c23684931edd06e612884dd0996178420f82f705f206e42939237173641ac88981490d9235320dcc4dd09961784007817705f60bf448188cb0b96192c0dc8f6084a31014108c4dd09961784007817705fa23a41088250849b0be417d82fd0852509c46e421191be0eac47041b991f60eac20288f8832f1a3c2574087810e0bdc17d82fd1e1a3d240c983cf078e3d3c6a7922d1e95064e17b82fb05fa3c341e68f4882f30bec7a74087801e05dc26e84cb05ee0bec17e808702f210ac32584e10bc223642e5838b1e3d05e604381790a4e0da40bb84dd0996064c2f081b90b96065c25d82f705fa12640c59466832f0bdc1088196837324541a38902832717ac043c08708aa064c8a481b8810f003c17d82fd049a192c468836f010d0e2e18088e086df0bf417d864b001e3ebc40681b1115605540bb868f083e12bc3b886c105fa0bec325880d015605ea043c177001e0bf417d824d0c962344347841f06d2137426582f70bc2483c46c86350b96021c78f424d82f2149c1b4800f049a0dbc46588fb071605dc347841f09ba132c17b83af0bc2240c2e58637010e3cca1d7c00f119605dc26e802b09960bdc00c82fd05b2179c44885d105b604a4839436f868e05e4124836e8717125416d849286df05dc347841f095e1dd435a87f301524482126c90f068e23f20bcc00f05f60bf40bc88d50c9624441b793bb05ee0be417d82fd284e23fc1a3824c86df05dc0bc800f11aa42e41c584dd09960dbc2f382d90bc10e2e2e582db123d0dbe17e8f6084a3172c7b0424da1f623920bcc1790fd108461b78f1e832f0bdc17e849082f30da401380190186063c26e84cb032e17840dc856b02f106e61b4870108ee0ebc40f4197832e0da417b82fb06e60b6c9994197a292003c467845f032e0bdc17d82fd1ea23c8c1b68f7c832f003c8a488cf08be0eac466856b05f63d4c17c82fb05fa0d1ca1388ca832711ac22f890e82f30bdc17e8f30810f11c41b686572641003e0bb800f02f2021c26e84cb0bc2172c17b8f1f05f63d3c1b68f74810f05dc0bc86870c720b9c20f82f905fa064c043948b032e23bc2e5849f037245ec47685ef13221d9438e87ad09121e1c30d88f30ae24f220dcc19702f2064c0438177083e522c47788b30be2065420288ec832f064c3f8808782f205dc04385cb09ba132c00785e105ee0be440794ad20d5064e0cb808702ee05e440c85cb29221a1c31c81b9196a196c0c986a08373021c05181fd1005065e0bc81b9206208444878461032d08460dc821102ee05e426e84cb001e178417b82fb05fa172c236907303120e2a108d03102f21374265800f0bc20ad40bb802709b223bc22b85cb0146084443381fd1d1d06e617d82fd001e06e4249920d0056093409a82dd22b909360dc817702f222cc0cc82dd111906e622a848702ee05e40cb84550c72172c343841f2111065e0bc81770b9618e426e84cb001e178417c88bd121e127c0ae8197213a06e448b852711fa09341cb8f44849b1a1c31c82e70f061ee499341b98b961a1c3c288e2832f172c3438639267106561ba8759132105e6043800f02ee0be417e881f032e45ec486817911ee1fc448d8195290e24520bcc00f05f20bf40cb917b121a1284043881f02f205dc7ab82e705f60ebc0dc8915032a1de448d871d0e7e247c34682510f0e528c48141b9801e021c40f83af05f20bf40cb917b121a12840bc81771eae0b9c20f948b0372246c481868f04990ebe22a903129050946173868d04a1065e0078087103e05e40bb8f5705ce107c0cb948b2062246c22a849d0d1e06e4481824d895e1dbc3c1857b0d2d06e60078087103e0bec17e920d0cfa0be41cf4197801e2314043881f02ee24540cb891b0372115422f93dd11ed06e648a81b90d1a247c0518ccd0a4e220c47b8743120506e60518883075e127c0bc8f5705ce107c3c3875f06ea09320cbc00f122a127c043881f02f205dc7ab82e70d1e115c0cb876f0f06028c1d78882832f1a3c247417985f6) (ReplayFast.packedGroup 6 0x6f40df801704921f741d3885705ba200405d80a5191232546528c71040207fc12b8255038e07140e843a7849e0eba014c3a710ae00a444085cd10fa0e6c42f81c1037a0a8c42d83f5849e20841d7c1c10552070c6cf402980520b8440043a780520b744004029805221f41d388810736217c0e081bd05be215c83e885b0556093c6cf81c3104100a61d3888103820b7c42b802905024be2014c3a711020b7c42b81710736217c0e08029037a005c094944b10b6093c67b827d1a390e9e1d3839b10be05642e181c108f6174c42b828d022e0ebc35f86c10d8a1d843e183f310f209243ee83f510da0e2e212838a87eb06bc23d81bd2896216c0ac82e7094204bc3bc88710d96031c0678869268e1a8c43a88650d163c421f9c6890cb90ebe541934710e90e9e2e5887c87370b4416a888110ae0b4c40084df0052133400b85e90252046c2e981c11a5e06f468a907d10b60a4469e401982da00621cbc58704810e2e2fd9153026e092480b814f008e4f3a1bac00f018a40f21b7c3110e821d5c1cd867707e90d1e1fb90d68677156493443138c4e1a1217ec18b0126277a17dc4c10e490be67f6830285ef429c82742d987c20f3c77642cf8a1213b40f48534842334443db88a31efd028e9b0802b814600ac1968c32825b003c324864d1f35028e615802b866a0cec784402188c611ec2378ae8803307040df864f059d003e00c80210b2204b400784cb09a6150c0519093289600ac4138433111614b4716402b8042164426584d30a8604b417b82f905be0b4498793de804f36e477c82151cc10066096841f004e1364051820d003236e4730821505f5006626e826d09960b642f484d90042009c051820d003204b401582f705fa2f6c0a4812905a606249ef8211192d0b6600c826d025a00ac01384d905ee0bf416c81710252028c106811b19f234d468b821517f90bee096841f1df10b6616c82e129390b6601384d904460834096800f0c161374015902f05c20b54978880d03fa093c72c424d866e3b02108c12d05ee0be476c83cd05b1008617d821100420064124824c85f7134c09684cb05ee0be44728543261d093604182fa84230844007841f05f20bf40378c3b080e109c189884d106e20ac4208849049a4a3c123883d2276208a126c837049a1f6a189c0210422134c0f0831306de04b41a380a310c6073c713434780e20d1c0e780a30fbd0dbe45880710fcd0c4e124806f0042084426981e109960bdc17c88e50a860c4c0f38be0868f04b417b82f91c4a0cc471143139c722e0c19b8e3285f704b460d42ed98320cbc61142db86620cf476b42d9825a0bdc17c82fd1daa3b1c1988c1c84b717cc1ba425188de40d2096c4cb04a2134c09685430146008401384d90032096c041948504bb08346c8425b89960944269812d0a860bdc17c8b9a84a3028c01080190492020c849825117f21f6a128c41f0032003c1248021025a020c61d80a321260bf4203842728962fe44208849105609363ae8527107904b60079347049a003c17e87eb249620dc47184070366127446f80a32126218ca2588b1055204bc44582df05ba0b44474880f118e11b40ac812c849b084441b88b10552028c445824905be239416893de8423003c0519093289506e65e18bca832f1c3436a4193867a39d20bcc5fd054d05de34584b2825b03344a893fc810f0fa43a786f0801f05e4043800f05f60bf40dc81771192192c24a812c82ef06e40cb8211101e05dc0c988e482ef2a5446e857702ee05e4471800f11c2118c7aa88368423065c0dc8193246e0bdc17d9485071904b6096864509ba132c33582d90bcd064e0bc802709b20be417e81930d02160c88d820d27a9065e0cb81b9825a021c00781b905b623220dcd2fd0259065e0cb812d001e0b54406419782f2021c0078177004e0bdc00c82fb05fa065c46488f104a21fb405e864b08c61a3c0ad8495014a32f466e87bc832f05e420f80210032065c21492d2832f47f4a468455032e48dc0bc817700420bdc00c82f901062e6c12688e30fd62394a448836832f0be417e813708161a040c9c4cb09a650a20bcc405025a021c17c82fd1a0a23b40bc819311d64d9446d4193825a341404381790a4e23cc46d817705fa14a491b8f5c82f3021c7ce8250825b05e417e82fb001e23643258915025a24341d581b905f24d94108412d82f204b4202891a82f30bec17b817908aa11841c4825082f3137426585e102ee172c0c98bb302f206e40cb83970d0e128c202825d0c6e196c12d87b90f0617bc45b425d8372003c12e83110421097617d82fd27c5096e0c984dd099617840bb85cb176605e40dc8197072e1a1c251865b0f721e0c20284dd09961784043800f02ee00ac00c85ed0bde38dc46688ed04ba333444981292932046c6ad419785f23d120c9c1770b961a1c09681b90946003c17d82fd11a2528445e864b121e18dc32d87b9235215eca4f412d81460bb412d841f02ee064c23681970ee61eb40968313266904b6176825b083e05dc0c9846d032e1dcc3d6812d0d1e137426585e1001e0c4c30d9093068e0d260f68e4a868f20bc168882686270be417e917b001e05dc2f685ef1126233412e8e3685db107c0bb819308da065c3b987ad001e0bb445785f1266a0ab441742ed883e05dc0c9846d032e1dcc3d687770d1e))) (q (q (ReplayFast.packedGroup 6 0x116c4d547e188ba11d456d47df837a29e21bec35f094e1f7c1bcc46f08ae26aa1afc35f17620dc45cb435f894e12ac80f835f06f22e241be8b1286f30ddc1bc8b1c8fbf1294253924f135a117c4da47dd883a41e232dc5d308f6196a3edc7d50c5d1f662f992fe8faf383467882131d251f562ef85d9073508061438266837b4d3453984651515005e00f8016804b08a433a90f6803302948b44017803220943ea8019104a080441487d90052070401281bd037e005c0b880a501760b4441681fd1926321c1488c948fab0b743fe47bf98e232cc13b8ca48f7b190c96047bb8bf618ba3dccd8d042e36c23b3c2171c19006601481c1037e007c3ec80cd0ece07f4416801905aa0b4c42188530ffa056c23481af014a2a723dbcd671f2e35123d4c0cd0e9d1e9636093fc8de707f437991888f3f121c0b290748f0b13ec2f4477b94c2103c532477980d245123b4c4692799029e05390108ecf396c3b2cd9504de397a386c70d03211d8e070802c8ebf06cc65a4759815a02cc202475782b606c421a474f8366421a036c4d50a2a144c036802c8e87023c9a7453983623a8a29bc6810c5912fe29c84bf0a6d1cfe019807884b7145c9f441d183a2096a007c00f28b91c9600794548e3b003c7ca40f1801e03c238ac00f2839191e00786468bff003c2ff416b801e05aa386c00f2231031600780c48e03003c9fc4161801e0582378c00f1f651bb60078b528d93003c9c646c5801e2c22361c00f267d1afe007879e8b83003c2e046a3801e464a350c00f23291a5e00791968cbb003c547464d801e400a324c00f2089187600791348b9f003c3dd44e3801e41fa265c00f204d10160078fb08277003c09d402d801e00b21cdc00f09c5091e22a84b8803f00a400f81cf048e06f420280f9272d007e0e081bd20fa007c0df839b1b2a132c014439b838206f483e801f00520e6c265c1fd05a222b21cdc405037a06fc1cd8e0f03e2192407c8246873710140df81e703ca300c07c839b04323252202c01f005200940df801705a20b7410080bb080a073c3f288ad101207f40528c6d03ca3252202c025002e007c16e80bb048f06f40df866d037a06fc1cd82150432321a00fc029038200940de81bf002e41f42028247039e007c26582d30176173c3f08805014a31ac64382151921173e0e18696899722240e184ca803f007c00b82b50996020c32642478052007c00b88850386091c45681fd01061872123c0290fca0334012801700320b4c16a88b9017620244618247035e02940ad846900de43749fe4405838206f483e80290b9e070c2028bff0c3a07f434b82490cb91a5e01481bd039e0aa46be465d915a22fc16a865c8b9f07040de907d005206fc44281cf0492197c89480f90b9e19b6635866d1b11197e26684d50a85132e01481cf037a06fc6be8d790552132a30ec1bd037e197c6bc4247837a2ffc32681bf048e18740f5867398d619b610b8d788cbf06fc6c781eb1fa119762b488c28c9b06f40df8bff042a19240f381f117b119260de81bf180607945fa439b837e0e6c0de81bf1c2a084c648461d837e30922e7c1bd037e173c0f981e5191e084c70945eb9902366c10b8e088b9f06f40df85cf0426383c0f48e648b9f32240f48cae8b9b06c493c4251836209422e3c4ed23c9136626c8bf68a83105489d45358b7650f2293c11125b91386276941484bf04cca0641398272097a26ec09122c1037e00782230052037a26dc1b1211513660f893ac89a70f749da44cb805207f444444c182ba1c5206cc0d90dc912ce054856b204112be0d89028891f0fd41b144899c9e38a21d3c1eb1b090896295859a840307040de907c80fb04dc03e41ff8d2215dc8569120838b34241388db080530e9c01481c504861f620e2c201074e00a40ff883b019e091442586910aee071417080e7004a06fc00b80bb0ffa08948a341c5909620ec42981c50ad2510a100c3a70402211a1d3c029048a0e9a219cf6d1bd2085473f443199164ee463c440581f207121d3c405074e00940df801708620b843b34431840200a40ff8025037e005c6c880a10176062416e84310fc2226c453888f0ad2447a218c1c10386107e6d38db504e233fa1d3c405038200940de81bf002e41f445f8d9101760b4c16e88a1074e234a202c24300510ebe7178f0103d236fa100c02904860802123c1bf037108060148201048e133426a8543075d0fd623f8366875f07fc9a184cd037a005c37d93e1173644a4419424783fe133401284db002e091c66680bb097611fc1b386fb07190e6e0f28bdc84af44cc80a4201838a1bb49c241ff81c6163473841d18eb21de20cac5f3032907160df8d90805307040de802920fa216a014c0290736217c01281bd002e07440ff885705be0b7444088010c72056412b919121fa0ebc3ee80bb014a080436287c304aa21e441081c5052231ac10a847b0cbd0ebe1cd885f03fe215c16f888105ba200412b9191099a00940de84d5037e092441088790ad22ffc9488bdd10c2150c148852d1ca9095e1cd885f03a207fc42b82dd1002056416f88810c7200a438c87130d8a1ee410087dd049221e412ac6890ad21962100c0a527fa461c22a84b910e907fe1cd83f510bd0746410887d037e0ab40e288790a8214ac0e3cdbd1cca085478041c58736217c3ea81c1004a) (ReplayFast.packedGroup 6 0x2dba400c00d27cd058600681608fff00349ad45b7801a16da2d7c00d0b5d1fe600693ea8fef003473547f5801a37ca3f7c00d26591fa600692888fcb00347f047e3801a2df23e5c00d1c7d1eae00692828ea7003481e4685801a4442326c00d0c991a0e00691748c3b003430e4551801a44522a7c00d206508fe006823e8a9700343e544cb801a4172255c00d099512a60068fdc894f00347ff4105801a0412252c00d0d0906b600681ac892b056431c914087cf481c0a7437d8e0218ba186cdab052236120d4c00d0ef20c9a0d2d1730fc5046628991cc801b003408c83e7034900360d2800d165a06a43f2837c801b06a40a4800c835306a45d142658b6a482a08cc1a9094a12a408c8429174504660068683023218bc0a48b2d06fa069208cc1a9034a003434181190c6205244004119a452099425484a70c562ee408c8a610756298a0d4c1a505fe1fbc2a8411982322e9c0d484a50d06129c9cc8497024a053a0d2cb81034a2e8c24a830d173d06965c081a5001a12942548683085246b43164495834a0f0c5db43bf89a213242a142e394ca105c53041ab8a1a1df20d2c2e3170100363fb84a5095210a40d290672456003431591b10ff1003630583bf034a06ac1328683175618b4006926f05c6442c0218afa877f069425284a9077e1fdc21482e30c562bec1f3d24117550efe0d48151094a1a0c1df84ab061a446c31691b120cd0efe0d292470f560efc57e41a5834a1fdc1f384a509521a0c214862d20ce1eac91591b10fd212541df8b7a892b0cc45c841a582322e9c25284a7034a12540c69066834b06940d581f104ca0da47458b8107ce12ac5db81ab034a07c401a826509ee072c36d86ab1fe22e3a1f3c7f51746419c2a5880307cd152e1b481a520ce490c3f28753170106ae0d48151035206ac4028b210ffe153c5d5862b2362152a402c4a50d0620145d587ab24e62c84915911a900b06a40a5854f95e206940fb926f0a4204645d3925d161a49244018b3906d2153c3a98615168d200e08c8ba7094a129c93a4801965a0f3c5cf922906fb0f945db400d97560df400647ff968248ac59045518aa21ffc5c58b31078248ac5de47ff8aa20f641e19253164d1fee01a910a834b06a40d281ab822e052a0d2cb3715ee06ac0d484a5095206943fa8b730ff610a20f3c03503ce46723fdcb2524562dc430587fb0c5646c45bc83cd16d11fee01a826502322e9c5d5925d24de07d4588910b24920cf45b447f996162c141e68afa8fef06a40a847f5835210340a847f389a2179a255c4a9095649b426292808fdf0bfc2a88119174e497c5964271806a01540f3807884cb09c41328b790fde2d641368119174e2cdc1408b2524ba04248e08b108fd7008c107426584e21fbc5ac826d03521a0c2da87eb001a07341538265166e0afc5a8821516ed1fbe3f7827504e22cda3f7cb2d167e09dc08c8ba724be2eda3f4cb0b17160cc45c9454b8fde2d1a138c26d02322e9c13887f52456152c08487e916822d1c0c68129009e1fbe1e68b388fd309c43fa854b021209b413e8119174e47045df8219163d152e2a587e916cd09c6138800d0fd71f940d487eb029d09c634181a9039a0a9c3f78119174e1fd4334826d094a129c24b8b2d031e09ec1388b0d166a16d41328b45057e1fca3fac7f5168e09fc59047f584f609f459847ef8d0606a40e682a704da1fac2a587ef04fa2d9c8aa82bf177e08545ab47ef8fd6152c08c8ba704da2cd4084915523820afc3fb47eb8232497c5d34259852209623f4c27d1669152e139826f168d0cae289832a877f2e041988b0286fb07345798b3e85c746cc922411986fa0b8c08c83cb0a950b8e08c83c7077e0f2c1be81a90d062c9c5c3828b16d2052457d82e3175600340f781cd16720a9c7d28b5b052209bc4e642e386fa0b8c22a84fb0c56179c26b8393226e0e223a9cbab001a19fe8f19262823304641bec37d08aa19fc335437d86fa129425380210ea6115c23089bc8ea7129c2528021136e11b44da45998aee1a445218fc90b310df659f837d094a129c3a9846d08c22a2c0e18a288ea70df4252875305c22a5c0e18a348ea7115c1be84a70ea6070c25382e1145d1d4e1708a908d4b033c2bb856920410df63a981a928720df43a98287245209b40b887e517562cb400686a50fd213b40f4927e8fd30f2c5a047e7807e30c23f2c62b21051d4e1be928516620f241ef8b2f061a2c9a352c4a9094e03f41db86a486fb06241f3435f88da257a171c753094a0d7c3f28a730fd20b8c1be47e5894e12a43f59225094a0d7c3a98ad909561f9c80f87e48fd7115433f87eb0cd61fa23f5c4a709524f6425284a706be1d4c56c87ef0fcf1fac3f3923d16aa2d143f9c21716651f9e5cc82190fcd1fbe1be84a5094e0d7c3a98ad90956407c3f387ef085a2d840c48275165d1fbe5ae818904ea2ca23f5cb1d161a2c6c10a842d161d1f963f287e7967610b45a0475386be129c1be87e705c6129c1af87ef0fce1fcc3fa87530fd51fde5a28b33042e2c323a9c4a9094e48ac91893d90ea51fd622a867f0cd648a47df8b4107962c823f9c4570386284a3f8c0f9008a47dc04147ef88ae29c23f6c2af12dd1fa61af84a5094e1f9c3f48ad88fd72d041e38b388fd3118456f47e788da115c56d47e5838628523f1c7e11366)) (q (ReplayFast.packedGroup 6 0x2a7a5bec9eb146a276c519819913ed2dee26b855912361292486c4e31219231e83988c72122206a5bcc46b16f1203e341880e96f311b423789b28caf1a2c32b84b496ef17ec3184b7389c612925b8c04b23d12dbe03381de96d316bc8934b678c8612925b1d3a90b412d8641c92b520f92d769d385a096b736e477b81f5183d1d660a58759263d2d660f881e517f52d5e2d0857d0afe1f5429b4b558c0e10a25a9c4cb03b9129e26784d70c12129a5a8c91b0ca21d4a5a7c25b11c12d1e21e849283a327cc4f18a0503a2280a587d31d161d2d1619b8be696832834503847512d92cfea0c89088e870ee410846f78e862202068c0d10ded2cee05b931f26dd2ce66108efb03ea36ea59bc46f08da25ea56cc37915b2118c4d6437988d60de259ac46f08d625ba599c40d202e42122f0c5af0bc11d0e3a190d09663210455f4417955e105c55b4b2f83ca395a596d3bf1dc5160e2c190ba882f105c5594b2980961fa2593c035233526de10a8bc48f1b115c4db407b80f61e32592d08504352c7e0218509163d257e4af821504323282590d1b30c592c7e0f4886c963b3a0410a8dea9637100c6c84b13898a13442f04b119e863c741978f70961f2c341064af39e8e08645799303178d2c3604c886a921324243644b0b83fa27d2584c3e519fd2c167368b039b8e085478e4afd981208545f34afb803e20ca57bc405005a04140a74af39baa2bc610c8cc495db15641054adba556371a339c921037207c40f5867317fd2a562d38dee951f3d9c10c8cd2950731040f88dec94e336d4534cca91427086477349df91da12924d5c2191bf926464eb89cd137e276c2a089d48bd707dc0f885ea92bf320410b8d9a92a3280c2078a0687ff00341ff81ac924f0afc254828c888f37f40fb8bea881706842058447077524869e28bdc923f3be46558db8923b04dc304491b8a22182243ac87510c7218c13e8d5a92331ffc93e49178dca01aa300c6011c6d178e79385e3122b19943d5491381324a8a488c39308fe48ea47fd0691f9e23fa487cfa3207e23fa486c55d0735242e04c820e9213012c0a946218d1a1882482c68f0d0e2bb2481c0b5015e1b122f1c4fb0b5e178a480c8a11ae123fe28a87f68d87049c361474380961d0a47ec56922f123ee13e8e8a91f31a0431744038806202247bcec50c2a3c7a164c2c9088251da47ad0970c5a17f40f148ed8ab223b2479c64f257d23c67eb88ef81220b4c10440c38ffe030a476c2c7041523ae2db905691d30d6437248e780d20e740d648e599c6185467348e3814a263a470c00d0651237e01180e48bcf16bc2f384c50c11237603381da8ccf199c25248dba5d20ed246cc4ed24fd235e33d82c305492356006832491a7134482b48939b7e224c69d48d1989e3cb419e8f8a8e3725bc38d89f4919f132c0f048cd836206bc49c48cb87c20f9470348c987c2206a463c81b07ca41ca462c475130d21466818851265e3802461c8c31b860ccc6e748c386720cb46ed48c1a4d601e245fccc717910d7e22b835e917b11b4847400f801e14da45dc20f111f133c44748b99eea18547b848b7a3023e3245ac3cf07ca337a459c5b711631a0c82b48af98be31a41e68c62915b063c7eb48ab91560f841f18ed091573b2c1f28efe914f0f7c69c48a387ca0f8c79548a187b60f741eb8f32913f096c193489b98363b9419b8ed28c031814300839a912b1994252416b82d611422abc5570949224e13a8e9e912335ac796488f89ae1822446c68d0d1e2b22445ccc5196e0cbc66b48899bfa372c1978dd688070b140d6406980d2100a443c09501c9221662a8f0b185e0cbc61a4193980a22140c98c06910b0cbc1988c0a910702ac0548926910305140d6487fa5ea32a243ec6e500d62e6a003c007202921ee04780ba90f3185474648778cf618b243ac86319fd01de19b807690e7141c4364871808613b48f7886fa3be1e321ffc3ff064921b6275921c90d7051c0d640bf8ffe02fa434c1090059219e07a81ac8c6f056c31b914090cb10140a7486384f609fc6f7486189ee00fc91142e385c603a22f8c09b012e1f9214cc5f10531217e6f38f6904ee3aa242eccd31ece08646f3485b8d0a099a421c84310b633241098e7690b7085410c8c9890b3167c9a243678aae0d9a42bc44727452156323845090a7190c0b7435b825a1292171c2e308421064542409f82d60d6c04f48519a060a0413a8ebc909b213413d826f1a45213669982751d29212613a827b1d31211664581e51951210e63a8d931bb903fe74d80ff1a71100e201913090834edc889471d82ca1c7214cc1cf055a0a6241ec69701f520e609a81ac906f50949eb482fa0de0e323e9d15f0fa64292416c13726f120ae116945284b309cc12c406780ce018c0d64585834640747d085850749209e02b81f7066e1cfa354c2b30e1e1aa2411d07d10434af41dc427984f24a5240fc7e9030206b240ec5fb084a18ba40dc81b103a35941ef8d40903b0f1c1e48d4a9037357c6b84819813206b240bc5fd0c59205631c8fe89027033c2bb90ae90234b0c55a856d15a11de616a8a54801b00343bc425b801a096a1bac00d06e90c4e006831288870034221480f801a5142406c00d1c75202e0068fc4901300349a84399801a0e622c5c00d0b15201e0069386900b0034a014803801a) (ReplayFast.packedGroup 6 0x42143ea88e5946625e451b893d193e28ea2f3c5e7146625e451b89ef15ca24f450f81b1014a327c17480cf14761b3416a815913f5179e84287d50516207433285e70949207614585e48fab247c47288b68b170244484432b8656097c5b14541848a0b4c476820b2696223a195c32b00562cc21d3cffd05c90e5e7c38dfb04323382195c249002e0cac2c08b3e8657054c84c8249192a097c19581890c6217e40258249227a024c40e94750fd10cae0a98189049248cc050825f0056092480b8bf516663cf45038a0b126a28043478fb52241097e1d3825f02a204dc6389099207e0e5c184c90f0749097e2c5909901f6054c0c4858b04be054409b832b1f460e9c290802b0a8202bc18480a31402281c504896d13fe15dc5c4458b8b160e9c638909904963e8c0a8813328020e5c120464d942a103c508458ba132054c2c5825f0c9912ae0df8c4d0faa12aa2c5d017074e31c40a98521213200ac81f8c95049608c4487858b09fa2434169818d20920e441b980a313fd104620d84111441243605183a5126a28045038a0912da02940ff458b877e2ec40df85430e02162c31782c70cca445c1459049192519be4ed8a2112ea27dc51488cd0cdd0e9e0a9802b213231c41d38d9102a600ac84c8c71074e167c12480170a7614f44848093103a0dd431785af05161e1240ec67b0bee24321d3c59f0492005c29e83a7192a31342ac855b18e646bc40e87ef202a1b944ff8a1113ca24dc50a875d141d32560df804b012210142a54c7198e2151a326c64d01f531c684c859f207e405c48783a51f4647d448d802b210a054c638824904360284025818924fa030404990951929326650589e30556274264ac3890146199c6434c9180564212638c249002e054c0158c7102462ccc364809110b931c61248153005641b4598d38f10b90e9e3ed83a68e4b40fc7d187e2874f14f429d8725095618ba015c02b207e3e8c1d390430fc644a2487c51311c10e9e0a881331f4650049cb439791f213ec9a2402b80563e8c80b8151074e31c47d592cd098a17ac7db8b31072d0e9e894802b8a8e47d42cf81531f46405c122891b121e1d4c1d388ed0ce632440259095286e00ac55f4207840e0902649c65105ca06342264c91803e05440d386e528a62cfc3394c8d96f6082a407c80f035932261d280e121bd315662a8d3107ba3b421d3c3a72739313e0c480c08a374af419192190a360a9a5e4cbc919c632ec64684eb191130b605580a9124521e643c8e8891a323447c58c4f1e5a339472884eb191202a46164c89a3c61db2472d29f043223925adca09126a281c5a0821d1419111e2c68c88872f2d6c22381f3072d323e6f38f67042a39f2644c0e30481321e4b68935140e28348b58a00990308b41688c3a8bd717ac490436781260d9a63ac49707120302639d1af071931c6116944498db129412d860898d7006c0b7806698d34854116929298c70b4412191be8ecf32143b38d9c98bf45bc1254c5587b20f6c69e4c4d8aaa156425448219042471261dc8ed23a24d2c7d484a5053e100a61ac10d04d530ce0b7800c8ed315a43448768986309145614c2f9dca306c0fa8db4872f07c46264205a0864ea431887ef0bf21c049668205072d3096120824a98470244610c23126a92d6672f8ee7042a36d213bcee904ee36d21d3cb59074d307e9d98dc08bd717ac0dc4bd183ca2f42255c62509552fae0c18066895712ac2d7878495ff029457f43a7874e2faa4f6c9ed0ad227c260cc10d04d12cb695d9296920f2cb4762478d804211b43c647b79f2e1edc1eb89068f6f3e5ca4787b6920324044504c0ba0923f524d5cce313563e2a603c393071a10f41b34c05997e373c10c8f3497bb2f74194491192220e32601c7b30dce07e25ffce8327412fee1e183dd1a012fe66f58cd704323dc23f3c7e71ab12a5654a8da697ef37941e68dee97eb46f42d041d3820600ec0e94bdda072096a5ecd2111fa9231e0c381ac918706140d64603898a180a41fc9e328de282a40dc8c710360f8c41f48899186222242bd28b09ae5132407c857101d04469b3810d822204340d64bcb81d22f2c4e8852b14cd2f2e29793e4974f4c045d3455786ca154e2a9855697871d0c4284bbfa442472c2c480d8977b1fbc4674bb9a2de001a5dbd457094920be26784c709ae20ba5d9ca0d13e6281c40a896c9763133c2638542975711bc23689a4911f223c25243f587ea0e4a5d3c9ff156e14ac55a4ba388fe2e7e81c84ca921f43ac48747fb83ea1fea3abc45d0ead2e6623d932291470f7445147e188e61f82100c5b50401123e2ad848e920b1a344824b9783623fea3eec68f0fb90bf61c282fc972710dc1c084c706ca008c26483ba972314742524b8f8d1a42f25c5c46328fd2e26239922e970f07dca0747e78a121f9a5c1c4771379001e1b4800692030f4c48048a1970622846bb4b839e563cbc1f18d4297032e0469883c51d8d0fd61fa838c921b092400b890c92030f644804b8187820f6c69a448f813a123a56dc875234d2a7e293828c8e371c6c50a48c995b6379a41fc3cb11923ca20b3c5bf02ce1f42229d05b08a51bc699d86f090773b9c76283771dc520a61b68eda8a83242480b854100511c6e38d8a1a8fb714ec39287da8a83211c41988291076150441f419994ba2adc5538ab90332))))) (q (q (q (ReplayFast.packedGroup 6 0x139c01b805523c106661068fcf033222143e241998d0a2214124801705b6052c8348191080a3f3c41d82d30331221616e82da90db22bc45a8cb919851a1616d818d1f9e0b7410686850f8b44a464c468585b6063c106886c8bcf068c5a742db85b6179c10688e485b7083416d868522520b7c90b904f193114ce02a85090a651a162f3820d278623422f1c47b12e90bb65ee801b003a30ca16dc20d05b624e487983f485b708342f388852252092416d89c7126a282c506896d13fe1a1c2b6847d035e0bb467787c5262240ea16dc5e70726179c1068685127243cc23f82db0bc500660d980189273179c10688e5041a1a14124900f12370ce4643491196f251ec56f4885841a179c4364685841a44a22f3c2490bce012c34245e78bce12ec9c545e78bce21ee02582490d0b21ec89e8027011a22022f3c24920a208348348249246643847e0889f2716341423f91290bc725b45058a03141a2e2c502441995ba106456a4541922a3c9a247c5131e4d083610685e3097a123c0a28245280e27ba247c48f041b36442f1820d094e12ea247c59f0bc643cc7e7848f048a0b54646448f8b3e178c87983090976123c0a5813111d63f3c1068245191a192c2a08498894f09248284309a0d24384184420d8bc63334879820d0bce1a143e791b5094d1a162f389eb1271179e10685e321e641a448784a792223642106c5e3199a12f412489f70bc643cc25d847f0492333447983b7246646d42538d050b3e3f3c2f38685048a083490d8885193108360488b7b0419129e25385e3199a43cc48d8fcf1322246c7e789eb850a41f248dc4a70bc63334879891b127226463e791b5124224461c6891122de514a49cc5e3097611fc68290f3280e47d41688b5092370e342f184bb08fe43cc2cf906921c2243c1d2923b1241129e2f18ccd097a09244fb8fcf0bc643cc1248ccd11e634142cf85e70d0a0b9412284a724d22d62342c59f051a1a1449c826a9033025440c4793842a346236bc7930dad23ce00a8dc48bc7009c4f5940711e6009c122859f049228842f18a11123605144f78d90923747d40a5906921c204dc487891b074a277c3398c9915b62642510d407004e091412482d104163644508c429026e24649c549efa63a100a202c0b901621012479c02711e627ae95e842891e7501c01382450b3e09244798429271604dc48c8a110bc627ac16a89ee9423091416889ef84162482479d407004e091412488f305aa082c214938b026e246449048f3a3ea009c122824913de10a49c5813712320e341c99453031a0b9424b92a111e527de0a289ec93df501c013824504920b74168820b08524e2c09b892113db1ffc89e49eba7864c5c77449e58212200a4e3c883199d0fd69e5900f0ff22e6a176c47719d50b6e1c6900f242e227c2a9801b07e9093612682db05d925ae1dc8bda92a33d7c1e78d5888870fe4221493992360b0c3a9488597b62f540f58d0c832722140c9821517c1247e82b8bda8afb1994189400f8b42092400b857d0afe003a38dc9c716161c6a486c627004d2426616896f014a24da455c249002e2d5a0bbc1b302ed229e4558d31114e34f22e0c2630b810936766824d182d025e04b836491cb168444f801b1842364244fd3cb1736403c44f486d8b224e449e1886c91a3164443648bf92ca07f44b548b79e0638c40f78c2690db4e547728ec51c4e4c1465448298d1e495238bc86d0e2e0ddc414486d9d9e3bf41b58edc85f70c0c17d886c90f337dc1e78d088fab2ff477847259b663b3a299d0530a651c5e76583711d8502f63ff80bc8cdf309c1408bd28bcf16bca174411882225422c5c011065115261e08ede8a3700746354397851640ea0cbc2b3032e072a19cc935014a25b2195ca090ad22832186c4cb16dd0ade38b8cae804f12f401342778316030212fc06b0a35093e13b8e94840b013c3f4402b93d628cc15589da804f009c0a990990056062407d402b804e0b840a98125213240fc7e08fa30656097c0158189031a0b4c10286332752410c39285af049609042f4904909fe0dcc1c889f513a6193450a93fb143508162f2908516fa1f541cb846d1475009e102815304be009c3198151026242641458f9901f50816195824b002e097c01393a9213240fc7d190430fc609042c586330b5e054c1458105202e0cac015820505aa19a48248453025219bc02783730722285c49b896f166a29da102c01704be009c9d49099207e3e8c82187e30482162c0a881530c660a2c7d28223202e0cac01582e5040a13fc12782b711a227b4596830d06d208645e48b4f117d0ade5ad8b4f121a0ce4199833f1851093e48f824f146224e451a8569196202944ba424f88362d6a013d099056e03ec01382df0bcd009e127901700562c9415b824f202e0cac01580271466213c4bc8a37147624242a480af1431009e0a9825f1922207401342b7849e405c01582b705be2c942f3c15321322ca2013c027253e22dc10a8878856f0cac01588e5049e405c0158b2502a600ac12f9017210a0adc172828b26e90ade0a99099020a0b447cc424f837e162c84c81530056097c1958fa3202e054409580fb03f6045c12582310bce279416f82d520923f4c4fb8a11146625e44f7893d01d227ec0d980a502b2093c15b8174942342143ea49f78cca16bc63649e5903a) (q (ReplayFast.packedGroup 6 0xa2c168813f2252035c4b68a0b140e2234a36413f958636645a9813f0815035e9c581450ffe048403b816e810f07f49ff4077a25201dc963843b25c22f1444f8b05042a13d203bc433166e11944c04007881a092498f80fb21a240940a580d301aa035c08b81a921e6109c49c8077037e07ec98e94530d86133c26384d72566114c8d78c731736001c4ce8aaf156e29745228aad1562174488784630756021a03bc1a9084e09242a381a9263e43cc49c842701f60354069814b01ce12ec1cb81c1024e1b0c26686fb00ed070607d80d3263e035449c80d7029643440738077009e46bc0e084c516de44a41508b5716f506a607d80d7049206a46c8931d047a156440592b283534c7c0a580fb01ae10346c8931d28a6133c26381fb01f6035c063902521a209248d781a918e6001c5cd8ab3148a267455a8579045211bc86692e48fef25b45048a01140e06c463d47d78492151a354cecb05b234e227ac33d18b20f3462441999f9e41a43fb407796ae01da03dc199167101de2f58077037200dc64b407789ea24840dc8c9712be01ec4218077204618542b587d686cb11241b244db941a281c4b68b410d16136a039cbdb1a1a2f5402a81eb0d5201ca03dc92112be06e40fb807a8fe713143f9407b92be06e44218b5716a201ec9004a3da0fa413c2dc8b60920303a45e58a4914c2274451e82e3111a0a62462c8c512022cfa462ca79118a29ca4ffc24910662a7448189fe841b052c099815320d24384124824311ba44a45b3890309aa08344194b678a2e2e6c5c4451780d2486495b8b4f15aa145c049855716ce193c1724b9f97ca2fc220fc84d083d2e46421821b065a325a5c5c0f710d52e2654e89fe95bf281c56f8aca96f732644904b658372325c198884296c709fc8ed4a9d938a25b45048a9d140d2d6e86b8241088e4d7a49cd0d11271217e319885f15b60b8a42fc63310be2f2c7b249b9937238aa5abc95f03720cdc4214b5189da13a42738e0c967f264c2398a96966733a470182191f1d2c365e589bc95bf14bc2958ac892bf257c6064a9d8af214e24decdeb1ee2085474049b99c06079472949b59bd233541098e7e8fbf0854651428198f2336c1408c608e2f012c05f45e387963b1a0dec1bd0e2d119e59b85e31469119623d8a3483c7132c0f14459878234020dec7df037a116454841a588ce06944d689bd08ca26d24cdc1dd1b3240e45c8490188e211f44c64887910e2a5c23b8a72910f11ac2368a78847308e444348ff83da37aa438cc2f10e230fc0f98be690e307dc0f88dea8333066462881f317d9118638782b088af115c54b8461151521a687588fe8fc30cbc43846a58d121a923dbcadf26e51556206890088cf1f842334207881a1eda06dc0db040d08f62aa823c83830704434484b802e092442544538c8e114a37bc1490ded18de0d78a9c881719ec205446988d218da438c1f510e1207e025881e8f1b025458646458f1a1912165cc21059526064de89b913021e5c4cd419d8af20672598cbc703ea335a592c0a513192c2e61084a485970b2c2524aed97b2111a45ac58d01c622d2574c0a9124908f611e931c95cb4dd49bb8adf8c2e18647b948f791ee3c6a56ec10d04c5119e9ae846695b30cdc79f4ad58dca0e842c4832893df27bc1f18a2987923542510c05f282d286e4928473129903867ea8ac301c128465088039807200fc63c4a1199fe00ec6304a0593de3d6c1e88d5493df356c7b083cb1edd27ae6b38f8907a23dda442c1830a9d13d644284f51ba613a46e7480f87f60fe440748e9805a1d8c47449918a2e472a49ccb6511a9246e01a8072920f146c0ef48e59a7e355c19e8bd68bff17fc8a9446795be119c57448df812a019407248d1947628cc23a8978900b1f3c3f488df0251117e01b8041179d04fe268813f10090de61bc845e81c30e841cf80e1274d22de1fb83b883b7076c5f587ce916b0b349d181ac8ec703743b148af9ee63c7c19e8c42915704341cc45e78a6a179c5a7843b100d227e78d8f5d079a3dca1afc35f12990b360d682cd1831221627a84f709da3cda43dcb9f03bd214e2db905a8fd71fac23d847914351fae4bd847712dd115e22b846d1521165e295859688bf2b6422f847913691c5e0de8a968c8b26f423089b4888b044c222403d807a31e2300c10d04cd0fd68b78fab088d0d9e32e814a80370774265864500350c2626284cf09a24944300401b83ba076c46e84cb00360074429419983e207dc701400f83320c2400781990612009c2138425081a1c5c1b383f522521faa41dc18320d11fae4f98a07141a4fec4e847178612066400787168f8b35d47928d61079a351a38bc2d3061206640138427084a09241fa900f2252246a165c55905961fac1cc4367833222ac184c199004e18a43a98249002e04b41228aed1b220664013862b0c52109c212853d0a76092400b875306ea191ca3e8309031e062440d43098b3e092443d8c7506120d9a1adc59f06b50b6e9b8943b01d1066616d82e103311a1608f81251fe5066616d8199048a0b4c0138189028a20246c8420da56e2e6a0ccc199029604cc106889e83330b6c10681990d0a049490b904f0f891a1616d8199024a17940918685041a092438b8369263220ea38bc885120e0d3c38b48858bca4c5c41dc8b71e0a3b447818e31184e) (ReplayFast.packedGroup 6 0x6cc03789dd0d224b9c92a89d522de1dcc3ad8733139a01bc187834114b214845e589d728c210943184111818e0e9207dc12f093a0ba40d980ef0d661abc35a875b0d3a1dd43ec815509624bbc1d48455085e27847ec89d881ef415c82d810f029d03ce1428fbc81cb256405289a281ab005400e808281a7016c07240b7835e1a92059c9ef140902be7b68cd5043237a2056c3371989027e5778ae30ad22b8204dc3fb116101fe28481d6803f18ac0fd4007800e01fc342809b000e01fc05680b3003e092432f8864813701fc0038185013603cc435409b800e01fc00f80ad0166092432f86c480ff001c16e807e81030864724407f800e020400f82490cbe1a8403f809f015e1f947e0809a815f001c0d380d30cba053a04fc0070492007c32f80810d422e2a040c249003e197c003931f01f643443e580d306cd007e00f80f9003e001c040818301ee1f92040c00705ba007c003824901020c2c8d991330992133466686a101ee21ac41c8fc10c02217a040c01f00fe001c040824901ee027c05786a10e1a21ac0d68fc1207619a49d48131288e47ac8e58841106e358c408879f071a48ec6c840af899a137c17085e8813f007c07b80070492027c0a784bd026204dc09a82d304c6217a04fc01f010201fc003814710d6231c38e881a803f001c04f812526de007c59d80d527364c7a04fc007013e02bc00fc14b02a6007c26a92b6815f048c08f8ff3204a4d0c41e409f800e027c05b90ef173602bc06acafb003d02be08f8ff2813f001c07d931f01a6035487083670246133437d8b9b15f501ce2628198803f1d64003c24304b6001c0a180f700e5001e12d80f9003e096c003814f026e09240d38bb101360b441058d9081370efc45891ad04520842034c1e51c89007e121825b0102001c034809f0286048400f91330616133434b86a30d7e1f94047809b071e0b7c94d401f813e01a4003801f051618ca00fc06904b6001c16f84bd013e03dc3f280f90242050c124801f0d461afc04d8497071e0dcc057409f80d2096c003814f225a04c404f830b2366132497b409f84b601a4003814f026e04c40d3808100fe044442080f906522efc9108991097a0b7c26a945311d22bdc04f835d06f226d2088c25b00d2001c89691ab029e04dc09881a7010201fc1248afb15ee044425e90430c6617742e191eb01f20b4419d8365040e48d48bf809e822344b48d5814f026e04c408891eb067612f416f8abf1c9e0cac6b141118e860a32034c25b01020e8c12d80070492053c0d38137026a102c003814f026a04dc0d3811104b601fc124884106522efc03484d128a6180431887f31fea2c32088c25b000e09241fa814f0222069c09b813508170c2c8d984c90c0212f442f43f584b602041d1c0f70fd1044612d8007029e069c0988137026a46ac1d184bd0c6647ac088833b07ea107c3bd43f59c9e37c442689d08747001c0a78135026e04c40d38249097a240455f8bc30bca47ac08886691be221246ae409f892e027c24d43659c9e2eca19dcb811d910aee485824084b7001c01342298a8e0efc31284fb0f0a4d1444a420d84b60ca20fdc53f224d07069d28dc6833b41ec310413f81360d949d140f5898a46ba05ac325064600447c840af86f22e9c59940779a1a07945ff4007800e03dc00380f9028e090c58d407388064ef200fc029003e212c42387fd106615e442781b1270101b6490895f03da07cc336405398160fd2003c00701ea014c0368073026e052a039c00700a6024461081bf1f9e1b140268243237e49a419d888f084e0b44405820c80db318c59440538492014c2138547000e03d4029842300da051402580c31652341403b87ff020a01cc5cd8afb005a4d8c12184bb05a242d45d1890680ef0b4485a82ec80e7001c02992c7097501b60298427000e01b409f807317362bec4818b9b20d23f3c124824309760b7c16888dd08aa20448948a0b1412271450689f30d1a0672039c14b0266108c07a9219256e01a41d1858915aa135425d8903176d01b602984270846001c07a806d20aa43bc7e7814b20d2090c25d851711ba40ec5cd9129193227444b58ff480db001c0298427015e02d468285e50296240c15d801f1fea2092029c00700ee4fbc07a824901ce01cc0258145038210943158b2904da048412186f711021ffc142806d1e42150c82584cd0d86014c9b19437072a4e5c58281fb1bde2fdc1ef9227087637a20fdc36925ae1b4c36d8fc70d56246c6048c4323a60f7c61b8385187907063eb807680e7001c03b93ef01ea09247e7814b026650040e0860b0c560efc0a581371162039c56d8bd517fe00d403941c1a712052a0d4ce631b76085477e40d79d0a08546f7407781ae001c07a8077026a3f3c7908285103d01de06b800701ea09240d48117028a207c090888105161ffc0aa887705be090c1688b5302de44a403b84da8353035c212860b000e03d420681a9038241a446e8007027e052c09980f5041a4b64894826d13fe2e6c970939124324adc1598ad509aa1c3c04986d90d8a00bc0e541c1827e092411183f516b600a45cd890310221fdc7738c4103ee3dc20d4c13f05be083209fd0ef1f6e133448140d7800e03d49c58429028a207c06b82851fcd035e00380f5271622040a2881f0492090c16f81552716048421480a1081a))) (q (q (ReplayFast.packedGroup 6 0x44fc543842705ba17940b188490846095c2c2886b27864c5404b93190c2a4c4c5b184d706022bac57383b50756350212bcccd04ae160a2c4c4bd03324e4a2c1c199097a109c2a390d3097a108c424858321c2201a2c1c4bd150e109c2c182dd0bc9160e6668a87097a109c211884902c606642c1858110220b7498c88bb1f0a0f3c79c45838b020c1c8ac8015076e20447af4581973614c42bfd23f060d14c65cd9159187106668698163097a109c66681990b02520480783a5280e025a0ccc4bd150e109c16e85e5048a434c4248423199a001c00b82d30b12167c0cc85310afe03543ed83b70b8115fe25e8849048a0b7454384270846434c1698589033214c42cf8ccd02c6003c8709159100e44a461c8824833315fc2c181988b1309142d0940723ea194425287ab0c123f3c8748531800e3f3c38e8a3c8907185429885c682c712f42118a870976120c3fc8163121e23842c485a1097a333421184bb150e120c86b87f915da162a45dcd5b11ca4c620b1c849034212f425d8423150e120c0b18bdd00c2052a3fcc8d506461fe40b19038817f011405f4849831a12ea22ccd5b1d620f1413a8df886e722ec1ae433b86760dcc22c826f1092349a4f7c689230927ae2b48c7c938f096c10b821919e926e60088ad4932349dc01a8ff6930320648b0439d90fe2fe48ff8615142636d206cd2212396133c06c8b43073a21aa4b5d3c711ff23fc0f281f31c8d23fe47f8d80927324e40f281f31ca92546046808f10d524e670481ed1b1124ce11a90ba905324a44d889a7105226b2493c6430f55246e030927a8c8b47d4a1740218042191232bcadf141a28245058007126a06cc23690290eea1e741958b4d0cea172c32b490187c22402485c5d11ab5240e137827b1a56347c1978d20907702944d0457d8afa18b237bc0131f8515f631883b18afa001c00b85db0bae19242c542cd8762512c48182cd0fde132c41d823521d23f3c3e793a6859b04d4a258f210b7a0b3411986f69077512c3f784cb046a43a441d830c920704d4a258f210582235c0d684cb00c51bde79092510ded0ec609a944b1e42001c142814b076215ec6c84493884e124a3edd133255d1c1e56d86fda386107a1b5c3d907b6356a0ebc1d71e9a0dac7b6450d89ae1f6c8fa423da2de514c11e434f8b0245bc644429787060d3a129c1e90a1a016402181b709e20bbc9468b1f111e3a2c3908561042a1a547dd877d0dfa0c6c7ed90d9221e0aac129812f0e0e0a5a480c3df1ab523d600389c691d308b447684030619231e05289768eab1b1c3aa48a38c2a356a450d1af099246e2394c3810e51223e2759138911b16cc8dc487b87ee47aa434c2852569217e499824913f1215e21b921083df0cf40f792088fd314ac50644d38fd2134c1f183cb1ef5155645088a30aaa0f847c4484f800e3f5a0d5c2f103551e4e6ac879319fd0c7e18f8cff00662f9a379ca0d13e62804379896c909b4d2c4ef484b969a15a434490a2844b1a34112426189a209840f0484780921e7a41fc38720a11ca65c987290026005442b483d80ae467a41bc2872471118614784608b6f001c0604587800e4142201c1a30805155e275936c80c7018ca09423980c608e206dc58701b51356124801716e50bee27382fa858f0b1c4934443888623aa1bdc37b12a10b362de82cc8613135418444ab89f612aa06ec581073e0e9425d80dd097a16dc2ab83f923b9111622283909067013c7dc4825907e27423fec68d0d122b4a190cdeb168a37520a8c06f02a1069622a838f0349035e06b8f74863f00d401f8bd681b316241cf831f0642144c06c8fd50ff9207e10a8e688ffb2fd412547f7928a02944c247e989a627aa2aed043275215723f2c0e9055a2932393c3311fb61c9c3b647d78856502a3e5c4fd21011e7e02f80828eff0124041477b808a0d3a3acc26f1d6102b65e380ad19ad05ce65481731a651b262d9809a8c3b435c2238f8316b50a86122887a827b04f4150437386e637c222cc37304f609bc68f83c11a49025604a84588743001c00b861d0d9108f61cf823d07411d0e962838c86b718a41ad471d9fca034a386c95f10860cbc64b46f7800e512c7908fcf00be21a447a85b501aa09a2201c1a108050c6613683188d8719a431645b18c721a2c22d85b1043d1afe066868f084201c487346a3a0864ea45de46a183161752217c1a7085d02f6003814501791a5e0fa941f09c11a162a39081001d19b627b803504fa07c40e5465f800e4f3a1dec1e50779197627e85448c43001c08f88f28bab001c4fb458b800e092a041c007010515ee02292ad0fe915e602292ad24fa02343f2453f80ce500228bc6630bba200227ac305060e13142c544df87fa2d3a26dc57b21e9133604d81ac88cb21dc3354459a2c208f4252445389ee09f42ea81ca885f011c0a7440b995a33b413e8c7e87eb06bc05290a8874738ac6c389b88577068c0b182ba82c3050c0b043799a6e35b46b4863323b50dce1b983db08b10dce6e483c519f50d9e34890c1171d0d961b2869125f50d96518868d14650d768b08b0a868323e499b425b98ba319c10a8c5a84533c7478683711e31075e1bb949a82ab3e9c7658eed07823bd207dc9db125e06cc4e6806f02aa26fc06680ef01f61ad44eb87750efe4b9c074838b13b9055612289db125e) (ReplayFast.packedGroup 6 0xa643d989950dce208c0fc825520fa070c8998149130e0a1c5ed4139845626a420981ce81a304e44ca80d1135e073c003892912de0abc4c382df1366134c22c4139839e0ab44b740d18456073c30580d1026a413c83e896f048a1a04157897f130e0b4409c8285050e2664105814b03fa44cc4758d0d03ca365a068c22b133a07340e789a90bde10f44b78245135a0abc4bf898705be0b444d989990d0e18e406889a70976038424c42559f9e473c007422b845615040e78255087e26722a0d4691359147612a81ce8457001c49441cf936225bc28e8007125206cc0e789af0d2226749f8881312fe269c8b782e30bf6109425041cf8a3a26c41248929036625bc2a08245059a25fc4ca80cd039e26741c589a91f5a105435786b50dde1dd41158671096d1506124892900e2267228ec9b1268e26b228cc509090513c6062880a89c72d34816917c89a74d1c4d8859104a911664d791511359095612a899d135e14a430585471dc909564ce89af0a5225bc157898705a20b7c4cc89b30c7243543cc87950b96095221ec007125210fc4d7843d0fda261a21fc1b3048a25bc35f897e887b0b7c4d9868f000e24a4210918b0eea1e7429490d4874f4f0478143799c2e07a474e430d82b20c3a070c0e1087a10fc18642e39faa187404e835d20920b14473414d8996017c896814f2162418409884d1029a0b7c97b86a316250536265814f034e44b40a6906109a222c428c851d2162180431887f306f24214171845903862fea1bcc6310fe621441bc84d30cce0e9c24b44cb80be131e023808286130494169830888b3103489691ab20c21344119814d11621034896814f02624bdc171860108b1128e3b787750e261ad48d182bc8943001c00b8137202e41040a780611fca03c224fd1b30c65106627988610caa1b5a20bc417083210542108ad6893b0ddc6f442d7806a4b52114c28d05ae0e620ebc1d704510a7e14f81ac891f18ac2a08644862f0c5c401802306c2043221bc09122c90146440886b00a109a621b82870b6a0b549268269002a00740418fce886f001c14391c3057e10dc6c8417382e63b8a21bc2d50b6a0a1c17088f304d10ece27d87ab0a85077e26581de87373d7c6ac83cf1e390d861178208869b0a7428e81e1003a0e6219ac249002e138a006c00d28b10c7607c80268053088c0148648862f08c49a5431582860514013400380063f2a187c0030d990c0e00186ca833f000c0cf4289800619e211fc0030f0d062e0018782821738141f08d08820708fc18640fb80ce078206ec0fb13a1023e001812f05d21dcc3b7875b0d3a3c4c3ec408d97562b3423d899e80cb13ec2d7839a800701945d08003011a123c0c5400380062e3403283b317421c745bf808f01ba2e741e787da81bb01945d0871d16fe062c44683e11655023e5d4808f00ca2e8438e8b7f067a2cf42768b6d00de21c41d9818b01ba2e741fb888d10f60ee459580fd083e1a5c745927f01ce0da40b891f281bb0f3c595828904de4b5c3a68102811f0374580406580ca0f6c04740dd811a246c1d9408f8e3a2dfa032cb2b00ca0d32046c0031719019606e8b2b011e0ecc00380170216012c001808d005a01945c6408f8766001c18181a1011e152a181c18b0b663f0482d40dd87822e72001c30301ba1c741d98b7f17422ebc1968003172a0e141e98ba486072ebc18180dd0e3a2dfc5d0832d00062e547f583b286070c0c06e871d0b82062c5bf8ba1173a2c0427880030b6616245ca86950e421db41ed8377165641945d2430381ba1c741818b85066a2be2181c0dd06620cb4583400389461284278836d0b0a000c7e383170e424b3a06ec71d0b820ecc0c58b7f173a037426384fb175e2ea459e832f062a1cb434a87370e4216149468b9506ee1bfc5d240dd81ba2c0418e872d0e6e19b438e8b7f0766001c5d785850e690376336818b0b822e7438e8b7f061e0ecc24f849d006e0cc42c486950e421cac5d4862b23922ebc278872f06062e541bb8093174a198c21b8801158e03741b0472b8e3a2dfc2c487310d5a0cc401b8ff103ea2cf2336c71d16fe19b458080370662162434a87210e5519b618e872d0e6e1c745bf83b302922cac5d783e10b0a2e941c28b94863b1c745bf818b063a0c5433647358ef62e52395c369060613c45d7471d831613fc7db83b28b830ecc2e0804d21f2062a2e0cb7f07822e841e383cf0e3a040c3a5872b0b811c7659582898766062c5af8ba505124d022e0c315063a062c2e08ba9250e0524591466d96964a1c5d443d58f5615121d9c71d162d0d360c5924316fd040e2d681030765062e38e8bb5175e2c5c1ea87f916fe0f641f28ba11656012c0c58149000e02f458082fd06d22db459e8b95069a1cd433647f98e3a2c5c96383d5974a2ed438e8b1707aa0f8c5d087db96561f4e0c485d48e3b2ebc10c8b3c863b128c250831c8c1310ec26645c18b122c0218ac32f0629162625184a100ae0cc418b458586da0d32267c0071fc9082e105884d1012133c26b81351239160e9a48a750ada2a6a12bc4fb23cd06669548dd282c712a45b440bfa1a612f42c18ccd028e001c05f84bd0b063334899819902c6108c2138a870b120b742f28257262e41ac25d82d315622ad45578ab9154e204422a83ab0ffa05743e94257999a12f42c191330b12)) (q (ReplayFast.packedGroup 6 0x43e483141c383ba1d9c13987b882c7182c340867b038611640e483290c4e058c87c8b910b7515568ab904e8613076482741db830604940ed830916dd154e08f8123024a02fc22a8457110e05948a583a08a7b3dd47b88cd918823d0c2749264881309cc20441ef806e07ba0dbc1170aa906ae0db81aa89bf19ec26f4303845a30ea09fc553027d043e087830285af010c16b44af89fe188a04dc1a7013512ae0038016875f24e41d74161802e0582239c80f116502f60d386c88097012c05e43a790b60a741614349874e0d2423944939a66124c0f981ed19e5124e68381e51a2511f60349080880307cc8ea84e08607100446993f283bb1efc22c83031909006e00d81dc88e72cbc7054463920622221a7c0a5128d07f60558476804b02a4055892a8033006450c8463146e15ac505802512f202ac1a78a3b05be07f423c837f0e7605f21a7c02512f2001c49e81af003228642318a370ad602ac23e8689069e40444fd87c305a2198407444638032286401289790156282c1248245127a27240d791010d621ce42318a3b0ada4c32231c02512f2092449e81af0032286405582451392440435886c105be07f423c817c803300645198463199a25e2231c019146605c42398463146d11ce00c8a331a0a28ec25d847f145a1da424941fd81d200645198a87023625e2012c019017e28ca00cc1fd095a00944688a3b12f211cc51b8249127a006487f819b0f4a1dc2239c025147607f41cf8978804b07f44bc846f0049102e0528a43057342cc8904025804a28dc0fe8979000e29dc49e40a78d4e40642574025849224f415c8a1903fa25e423980a70dea1c6412289c9019a009416a89fa8573092449e81fd12f2029415c8a1f22421abc06782d513f6163c25542b9849224f412289c9057228b43219142857307f44bc80a50362440435886c115fd07f60fe8a1905a60b844fd8a3b0c72124c121c1b321c507f61218a37049224f4170824505a60b740d98a3b139227ec07481fd0816028405c88f122021abc38987650571102e1218a3705c20b4c4fd82dd01d209144e481fd0a7a092449e81b3147618e42f2937108da22f420582191c0d14f651d8487145a4dc42d8424384860b8451d450d8462083c32084a4848714344e4824322a224f2286c79705a627ea255c2451391118e4bc8249127a118c85a8d05097a28b451d842302b6289485f876b0d8e4ff2231c46f08c628cc85a8a2c8927001c49e439f836211d42b489eb0cea518a182c5ab240501ce8e7807306090df627e859f04b50dd67f1916086b74fbc007434f8ace27ba0c0c0f9018102c60588865030218841d0431188f22e0a181c27318dd0a9633d88d7054a0a144f242c7a6ae20120d2cc551dc105ce4488d6b1a920f7479c4069800e035403484250a7a2164475801706b614ec8e584270c5610343008fe5235a05cc1a7944b07322b6c14680dd062229c20b9c53b0a7a18a43a9864706ea18ac6038493103501a66c88007059a14f442c80d500d2216c9a38601235a14ec00b84ab0b0a0df43dd94610ab620bc1cf9015083e29745368a7314de251c3ae8a4a80d314f442c8007059a1804a5290e501aa14ec00b850d00d212ac1638399051901a600393470a7a216416690b10c0203548d6853b002e090416892f705ba0b7c03281a5202a0e34181849b0e3637a403481728c03011c041854f048a100c6c84129800e03540238083110a04a22f8c459049d00f601e8043007632da01ec03d1b8d17bea1583a481e3005c47c86e5074a17c40309461286603c482045e38bf218c22e0c5b311b516ee64b895f108601b4283888e8b1f1bbc38980248887110c9334589870e48cc00790df16b916162529043095618ba2c0c62b285d15ee00880f9255a153a2a5c9cd0ba627c2204c6f91f760a440f6878f001601fa09bc137094210222a0c007059a23cc9b3451d850e16d413485e889eb18ac7938645124e517a269c51307ee46dc191801d20ae13242dd91f52856202a24cc62b238e3c9c28985111626341488d447795d203420d2c45510aa069216cc6a905b2178a22fc04308bd0f56020803f2549096e40583d48427271c12d8d090426346a165c819059511ae61e8ad91ed5044e089932a858712941618802865311ac23b8a34860f0ca418391591ebd0ca61fb84f4860f43bc8ac8305098a0c1c008832907ee334410c8de488b309f43ac4297809a0a5a21fc03518810e7ea15839e83c3146c0f0443d8b022e6c2988307060a2e4c21d801509924c6a1b0c42520ad0c4618881e51b8e2c246f743119c6a343c1f28e4a86070e3480a80d0853303e42bd4255804e13ec315868484570afc58c809109ae0d8460c41f9a1c246c400741dd83ba2374a398b5280cb18942a98064839f073c431866e839f2f7c92b8bce8273390c0f28de6804b05640fe802481c344bc18140d18a3a09240708139039e182c068852103f2403c41441f992de0344290806f10e1034628e8249125203844d681cf01a208ac4d485ef0b1e2672070c1390a3a0924494896f039e08ac4d4899d0a5e01c4122897f01c2269c188874481c314740e7813912de0924494899d00e214bc06880e105be261c2e881c31806187a070c51d097a073c09c896f045626a42f782491252267425d824512fe01c429780d113661264343933501c2) (ReplayFast.packedGroup 6 0x6342b8889480bb065403987c71e2e016c27d865f00ba354c1f083cf1ec63d6428b91c90b6601f407b405d8516016e0ca80730cbe001c037852100ba0034068805b1dc204e450a8a17126e233459a92a728121d3c2b88111141d016e0ca80730cbe1f1c150805b077e151c041807d1192017c20880f703ca39041e18e4a80b701740ca80730f8e001c29090ed054a016c2a380f1155a2ad45598b1512a90a960ca808285433b141ec8ee880bb065403990e500ba0a34086912d05a20a3497b839909920d0202ec19500ba020a133c9d314e629d44a394090a1629b48b78a3e80bb017c02e801d032a01cc32f8007077e151c03e88f902f24f5c133812714e629d44a38a5d14de430c53640738cbe1f1c003848f02920efc2a380d51fca1fd40418adb06c201f4314805f0de22a7c03989d2832b004c0228547032a18a41ae8d90832b065402382a110ea0a944e98a7314ba106c09c42a58a8e0a8489188f9008e0efc00a87ef25ed0a8602390e50a8e004c00384fb0c4a1c0c9a281c386ba30920cac04514e104e609c8de7008a2a3a09cc08300be04e20bec9e1139e27344eb819513b105b60b6897705c228e40b68977017e28c42368007127606cc16982dd13f2277431c85d3054a453a0b6c007127606bc150801902da27e40be8a3108de1ed43b886c104a2070c16389dc82db05f4150801905a227742e8811b0556288c2098007127606bc0b88a3106ca11bc3da87730ee21d443ca83e905aa0ea41d58a39145605b432d42a185b60a8416889dc85430b6c1558a23268e28c42078171000e24ec1758a390d161d242e982a114563fa41d4816d82da193c227864b0cea126c1a2835522b62872175c2d505b70aac51193471462103c2378007127606bc4fc82db13ba440c81a42db93f20aac51193471462103c003893b058e06bc5cb901903850aae0be8007127606bc518846f055628e416d89dd05c600643da87710d8240d416a89f885c710940c1c5fb03050b6e15582c785be28e2155ca31000e42dc49d42a588362822150cb9728922e62142c00d07cd05f69a3801902e2001c49d88c7035e05f451c868708f6172c2348495145627e416889dd0bca046c6ad9307142e11fc18a891919d905f69a3801902e2001c49d88c71a0a285c25e840d1412072418082df13ba174408d817d0eaa0faa127c1fd111509362bb869122b5082e1168d90840b21045cd81491a9a081497681fd1622082c127824d04af086465b424da5da07f401e8b11049a397436a869904ae14a42ab8af084af07f45fc424da5da4c3c0fe824c849f4bb498781fd003209360f98bf8841707f4987803d25b24bb4588860b032e23fc0f988e916390816987827b25d907f614c8b9a83b711ec24a401f89f6007c28b81da82873dd43b382190fbd02ee0068143008e001c3ff80ba83f318cc00c41df90e21c0c9cb41db8c562c4c12b41d186460c94268941a8307128403e412f88ee07f41a74127849e17c4958412196f20c4448840d385c645ba03bc7010c61006e122801b01a612f4213807681a712f400d900f048a09240a38fe50532034c58d4087936a084c1f08c9680ef0a64a038b0f1b2101ce03b891e803702fc013808700e6341485a81db00360b4428d82a080e7021c1228249018201cc070c00f019b23a46c8407380e6471c8944087804e109c122818305be0b4410580871f9e17540938121050a38dc83e86051862173c483901b216a473c5b286f31389021e1228027084e060c168820b05be006421182490b22074448480c1010e22fc64d408792121fac04385cb127e272c4f88a2713fa06bc17580cd025e056407041d1804e1034211842703060b7c16882450416092485a84bb05da266c22a8589001e07445ab837d280e47d4328408792121fac0ef892d127e021c42f41df835e077c4e589f1144e27f417580cd025e0c320efc1af0d0e12544e189f513e603342b686b906fd060e013801b001e109c0ef91c709fa060c1be8d0506ea0b6c06b41df848a009c00d800f03be3f3c0a5812b084e00642118249201e10340fc89bf13a2275c49789cd09b627520fcc1f9040a24c44f489e713c627040d780a5019e0dbc3579100840b0aac08d8d3283f3248c4b2897312da25a426d897083bf092410291b1201e0b1a00dc24500363f3c09a87cf274e0a940ef41db801e44a49f784fd06fa0dd433941c983920b848158328839311e40e4902b12e907261b48b34838711d405290c6831b09b413785e90b6a3aa20c1c62b1e4e2454301412581220d72091c007034227b4834411f849a240c5f040df95ca0062006c2d3062a047c0918007030606b406f81db049600343fa9243001d0036006818d062a047c0918183035a037c4048125031226d41708007049624840ed855522aa02fc0b181c301d2072415687e508da293a0e4cb7d08da27820e1c0070c5a1fd40fc416388b2070a006c12505c20c5408f8123030606b406f8809031224840ed855522aa00342f281c908b2058c3b3801905524c4c55241c98d0219ec0c68315023e048c0c181ad01be20240928189136a0b8405f84570aa6110c968416385560abc22c854b0ecd0036340867b031a0c5408f8123030606b406f8809024a06244da82e1000e092c49081db0aaa455400b8763017e0e2c006885324ce115c0b181c30c4e)))) (q (q (q (ReplayFast.packedGroup 6 0x371c78e8219196e308c26e880b03f6080618e869a83f72c0c7368dc71e3a086465b8c2303ee13744058065013507de0fb8b031cda371c762940703ca31a471a41f783ee00640328f1f160639b476286171e2e501c84d891310d507de2a3800f160623a473640038c1a184430a800283a325448b241c5838a36fa0e6c27b04de34b20ddc099110106de19b899083330a3416891c4832b18cc572812701d104a616f8128831b001c06a409ba8d6026c78f83dd1a7d04e69d88c1e8147190ca16407d9dce36d45ac8219012232a2032c065053204e2032c007002e123c27d807d0a26151405181532132490c0c6859f001e019448b418d89f64eac03e40a38a2601a42a1407d891e13ec051815300fa11f4381407d891e028c0a991ad00fa38d472183db1a1d028e09c807d008e020c02f8e49191608646c0407d891e13ec0ca815324861a142478195213213ec2f7848f032a054c0e6944b00fa490c007818d01464e5c2908a0302da278c50383b3140215dc17485f30d2218d40014195800e123c27d91ad10b23f940cc819500d212a4603805a832b123c27d88590332001c7f291ad002e501c2a385ff097a06520ccc00727ae10bc1d2419589f615142888753091e501c6038363202a105c42e418d891e12f20c0c2d91a6505ce1ea8cfa82cf19a425d4139804e095487c8499002a13d208ec00724f9042e245810a818b092400b80c50951042e5aa866682070d142cc40ff8aee212a079c00d01e503f6006883281e30fdc0e840e7836a06ec6d3409b86d651aa03dcf1b1c6a4984615407580c20832039c233107203ea020cc210b41007e474821a8017010435e86dd23f604741f283db079e03f400f8eb1001601cc75991eb00ea36ac7708fe724e242c475d40758d7a01048fd801f07b601cc36e8e1d1b5613e41de8ee080e71af41f2804123f6007c758811d01fa0f3c1f086dd022e123c03a8073091e47ac43d83ed1d56513c02082ff25b201ec96b8379077a49c4710407b85fe4b646d78d7b1b4a368c6d8836d065e0be47fc4075891e03f403a85b323d6517c04d83f900f636b475f927101fd01ee21c843b020501d624780739d6e36a49388e9680171af41f2804123f6007c758811d01fa002c1e783db07c21b74356807300ea3acc608807b250e3adc93b8da880f7304417f8e1b24b2059c75b40758d7a01041f291fb003e3ac436e83db022e16cc03a809b029501d660980f11b5501ce75c8c151d6a16cc8f5945f10f60fe475283311b5a49dc1388ebf1c3e160427d862b20ee190c26a401f80821af408e80fd00ea042c08b86dd07c20f3c073801f027221ec00586ad00f613d4039407b89ea01ea09cc2ff188a416435481f125ad007e08580750b6a010435e811d01fa04e48f5945f07f210e40b9801f09f613520b9c6ad0dba1af41f083cf0082047400580fd00ea039c085813910f621c4039c2ff25ae2f8403941398216039c03a80410d7a047407e83cf0dba1c4434f820105fe0a3c09c816702e6136496b417397d2360c9028df482cf003c00f4139851e16d414e817317d236dc0b382b10c1604e20b3c1f702ce37d20b9d2d702e630749388167188d05ce93b81f11dde059e00f85810cc61d4a085c0e7004d03c696b81f11dc1039e03a80410d7a047407e83db01e2039c08582650435042e1a591eb257a080207bc7372815039e35e80750082047407e80f128be0f8436e848f01ee4b5c085843901ce123c0b383af043210c20b3c933062604e2085c3a3069626d4640882b02ce3f7c22840f780ea123c17f92d900821af408e80fd01e221ec8f583ed00160f8408b80f71bb2380c0858507065e0c6c34a8721093a4da207bc6bd0082047407e807501e221ec247945f05fe513c21d854f24f603da09cc287207503de63b92ed071a0a1c52e40f180ea010435e811d01fa0f3c1f086dd022e379407880f7091e3bc49388f8081ef0bfc6b140f1842a08641328e87193a039e143903b031e150203ac07507ca3dd4073821907ca0a6466d40e787ca37ba03ac0f100820f3c1f286ad05fe01d45f988cb1bf216fc1dc811507ee10ec6ef81991fe237040f588271b16382c28a8063099901d636e86bd01e2010408e800b079e0f941f086ad25ae01d462581f11de501d61f292d70082045c17f85bf0772045404d83f707f203dc4538c271db210e49d9927700ea3c0c0738753049608b4088c81f1e0903de96b84f924e20ef40f88c5718a6300421c843b0ea6316410c8215179a303c4338fcc81e3009c17f811707ca0f6c70081b7000e05cc10c821519ce3a3402288ac80f303e421b4073808201e45f78bed17d213aca2791eb10f60fb45f1850706361a543908b9f26d1016e02d93470a8d016e3f8805a80bb03f493f405b8f8e016c80a87a700ba001ca198bb10a8e3f94945840680bb016c00387c7202a2ec47f28c5f06c5016e02d84fb032a01cc32f8007002e017407892b30bfe105a078c0f100b6065403980070bba03dc00b800d1fca219207bc49b1222060405740f180ba016c0ca865f000e1f1c29081fb00fa189407883bf0f0903c632682e10bae0344133811b01ee03c46998ec520b6152207bcdc719fe0f0482d8de481e307941378269112a24cc70c405d80b613ec0ca8073000e148402e81fb1bce18947708139142a285c49b89d3287e) (ReplayFast.packedGroup 6 0x329a07ac00118c232dc1f18cd519b208ac43086d309ee0f4466887291996153417981b5198a141c3be85a71b22329c15f88e9104103266548cb7045600e438f86d309da148403781b523b2236459380ad21f2005443d8cd105ea0f2c34980c902ae18da073c381286102d60ac847b0d16103c05286ea811f1ff4047868700362b3a047c01b15a1022692a8aba8103003499440499d1601246f5404f998a2f1c66b886f0aad012674588731ba900be25283fd00e90086471894e803b02d479080890972001c00e8013002a00bc027804d0092054c870814b20d21034212920701ce008407a8877051a3fd407b83a5010225145308a6714ca292452f8985016606bc97380cf049a201c1a2808e81030bfc11580810112182c235832111360f2461c83610b46114c32a853c81ef043c05940f582a641a40108153062613fc1ba8d908043109404484b9000e19f429b943123d6113c01091d7071d008629b80170dda008405740e7803a013c044804902a60054733848f084a23ac059401da12a43e431980e7003a008c37d82ff0002020c96d40e78df6132487c808905fe0d8400080b2816b02d417f8000816b092c12c84250772022405a91ad08ca039c04484b905fe08ac2338a0481cf02d418584c905a6039c0d182cd1869039e02480d5800e1fd205ac089000e005c0a59069016a06442028de2816b022412c8425077243848348fcf01aa092c502810d0496022425c80b50041035622791990b7a30d205ac66b1f9e18fa044c089016a18cc92184ff0616054a05ac08909fa46bc12c4089811218a405a867d0ea6399a05ac089235a46c484a8015002613f417f80b50e0643843148007038502d640590e120d2123c3148427084a1034003801709e204b429d8647092e3f3c455853f06ba08a47fa8241037e05f2044c4250112035405a90e101ce03d41d28381060d039e29b943121f20e044dc40d5a36614dc07340b5a35e473c92184c5070214dc9e84089a58e2fe496382ff000228441158425016a182c06a8ded1baa31e427387c901122f9a06ac4ed084a02d496382ff0c1608ac0008a1101aa32a476980890f92306a06ad2c705fe0004508822b09da109405a860b01ee3184662827b0f924b7c5e391b301a903de96382ff0002284411584ed084a02d43058089043203da044d1b3011103de7a187c918810356212853701aa039c07a83810e520c1c29840f58dca4f4407a90e081cf44cc185838127b5035621292c705fe02d4000822b04ca44cc185838109ca02246308cd719b231e46628cdb199621841e88507036a0bc42a686d319a21df41dc85a7194d022618584c909ca44cc1c0836905fe000421280b501aa37ac67f8ded1baa37bc6f0850707a20bc4044854d1bca0ee41da80e7152a10ac07b878081ab0c2c26482ff000e000410c8d591eea0f4406a8f5e84cb109405a92c715e60c8212cc153235a127a12bc3e5079a3542101c8af07ca23920f2c1e51801035606a836084033d0c5618e4883f3417c19e8bf883a7080c1ae41958ad228d2089c3fb035a044c26b82ba824f18241dd40df8a5214b400c4001806a08ac0009243024e46c406f41278fa6033207ec9131b2103ce4748d948103310c7a28def036e3dca000c22b006a000404080f30c26490c20691b103f103ce921804f23fe035c0c4884e81bf18cc06f4081881a46c44de820117f100162738dec800300d400080050fa6490c8ff403b8c423fca002d2431ed1000601a804f01e600d48d880010fa63b842e18e4315ca3aa46f382570e164022000c5c3006a08ac8d8800101fa049c00280e71d5a386474a8da7194e3a9c27486150a1200ec17a85a508a6120c0e586d30efa157c757400594e2170c8d8819501fa09cc0e9861504b203a41518005191600ec04041d39bd6391c66b8f5d0522074a12cc2730c2a03a41518d81000b09cc8644001806a08ac8d8826d000236d46f58d811b4e185420482910f15000613691b104b2000401d8ca91916329c66b8291000a1b8403f425984b2329c10c8eae84b309b427b81cb0da646c412b826d236229a4040c4f703961b4c37c8fbb0102391c148825921b23d744508f40810313dc0e586d30812020464542579eca390c2048ee084ab37bc7b981f5188508ae01a822b00921e7c01a822b235a25aa125c4ff0a3908ae0df8035272e08b403d822b042a397c0f88c08845721c49cb807b045a36549f7821718f1086e54c8f70841b4fbc6c841bf806a06fc8d6884712d507a674081e91c2107ee7408e850c2639f20dfc035037e4e5a0fbce8103ea30220dfc87109fa47b486f407b95063b9a01acb031cda07dc01a88e91bfd00d678e8dc704ae2c0c7368dc7006a09b41158ea104de3b1201acb031cda308c0fb8f1b1b8e06fc61592770da63eec03d81fb006a19a40834035837e371c615803503ee4b6476288f7032d07ee5818e6d037e371c0fb8f1b185649dc3698fbb00f6156c0488f1907122dc469f81fb07c63c7a0fdcb031cda02440df8dc703ee3c6c61592770da63eec03d855b07122dc469f8f190ab2308c08383cb07ae225478a8f1707f21702083c55923f20c4c013407b83ee2c0c7369269020e01ea0dfcb031cda03e434d8d3f01224a6402281bf0af622b40168f190712514c11783cb0d063c5203dc22300f507de5818e6d03ee)) (q (ReplayFast.packedGroup 6 0x246c00280330a4226da01bc521006202440204031800a00cc10c8038800b14841248037048a00f45f3800506420cfc6f380310806403c46f83fe806300dc6c8400580ae08ac01b8039007a2f9c0188033000a164410b8d9511d2013a02bc037007a2f9c01c80330b223bac0f7821701e63602027c5331b0100de01b806919fe09242bc40378a42015c0348cff0b222f9c438800105fe013c01b887301c2003a034c069015a4b1c01a40ad81ce36d40348057000a1644253836926d21c8c34c834b0159039e07a80e7006903d6963806881cf148443880690492039c1b4905081cf2f9c2c88057022e0c7c00285331b0221cc070cc311ba901a66f4806901930f8401a40ad8a42360447f8f7880d337a414180570066001412485911bde02b401a82971bc201a41e58de4815b0f7c6f740698caa15341b883df0ade08ac3c8869923de3de425f8dd51b02184c1a38de680af14849e5824900ae01a45f392e1067a0cfc14b80011bce33fc9638de9079637941fb8fb70992236a034c91b00af028429092170492093c19090711baa00041998cff1bce46cc0e88db5164237bc16e8b62809f0bfc019824903820bf424e40339bda013c07380691882015c070804f006a13b406480331c9101a602b8ee7009e00d429082492366288400088b915b61f9c72440579dce013c115803509da09242c880011ab200fc02b8c41236628847ba85191c91015e027803500ae013c0008d5901c213b405680691c91039e0008d5881c33d9c027822b0a42485c77385210c3218c400c404f9dce038402782ff01ce246c00740e79dce30c4070cf430a0e0bfc6f6804f014214841278043000a09242c881f3080221cc6ac8369189d03260028ded01923dd41418056819301bc290821b0b22218436a869923de3d0c1e883471ebd02b603785211e8e0cf41a380351ebe4b1c1418f6d07923dd2034c06f0a4200cc7a3833d006a4b1c1418f6d1eea0f247af900f01e100ce0378521043600cc2c8853280af00e410c8ee7048a3644476803d00ae2fe4030c4fd0b3e096c0134057807a417c17f8001007208646ac827b006208ac2c8800509c206dc36d86d51e861aec34c8b871ece015c05292e323f63d7c45b8eae80af00e410c82ff0002356413d803d20be08ac0db84e10db61aac12291f10401013e17f80e1007b00f4034940704923f94122825c800b13b4002403d9b2209247f28040807300f45e3805719b600e400482ff00ca013c1028da10b41013e02b8cdb0072019466b8d9111d2322c284843119b216440048c7909f206d417f82ef163e3de41b490130f4e158c3c4904910ae1df415f8cd10b5a329a01ec05719b603dc03780390b22002463c84f905fe00f46c8806519ae4bcc299804f2846322a02bc057178e170c01c8c7900120bfc1ec849119a632a40078101068e331202bc05719a60f6400440578292039a01cc58b001200e4669805707b6318202bc03919a6002405680c900c203d403280568193088c01c8061198a032407b84cb178d03de63c81f1195103d601c8061198a088c26580c999a631e4645884500120cb437183ed07de334488b80ac80c300e4013803919a6002403083db098e3182056c3d919b500e607a860b019202b45e3800918f20bfc654810919b609f407b92f309a600e2084cca90c1602b45e38c7900120bfc24792f301ee09b41378ca7021209ec630410984d2189c7d28109288e0c24161858d064d03de63c81f1001213e417f803d03ce072c64586d908c23eaa056c00900c205240418c61002a32a4056887b079e3342056cc7919b602b41e88cd702323342064ccc501ea182c63c800901ee123c66d8ca902022f1c0a480c882030cc441e40f7998a088c00482ff040a082c66b8c79191610c47ed86df059d03d607a8c790012151c66b80f700c205240418c61002a32a40f98019079e21fc43d8cd081ef151c63c8bc7166205b4654854719ae33640048d910ad623a433f8c8a81eb151c66c800905fe081466b8cc518f236444748bb904a6322a02bc00905fe08146628c7909f200f45e3804f00ae44aca0840e7801203261f28c60815b002466d804304fa171c0f991bb0da6331401c834707ee322c20483b9194d00e624680098022334c0008c6100120f7466d400980ca31e466b800918f200046308275015a329a004ccd9196e000463080390022334c115871f0da61b6c1e283d71f8e1aac8d990f92862334466a8bc7002a0da41c0833f0e7e517c66580090fad02b61258cb68023000465b8c610022123c8d98cd7178e31e427680c9198a02b402b91d9195103266548c61002232dc87c801510f63344080830706d233642478cd718f246cc5e3827b09c20f2c06486d319aa002402a8fc701ce322c665806b0a9a45da008cc7919b632dc0088cd101ea46c41e88c6081eb335c07a8cda8023336c00880f519ad004665b8cdb045646c48d6909518c22f1c00a88610da63eec00883b9022a16fc1fc80f70f96197464585030a1e458c1478ffd04d503de65b91b119b608ac630886105021b64387860b056632a2008d095002246dc66286f92362318427b8ca70b4e09e466c83e3051e33543948ccb0a9a06aca008c8a81eb08ac0008c6110c21b4c65b84f707a233440da83e319aa1ca46658cd905e6153407a834707ee322c1dc8509220e) (ReplayFast.packedGroup 6 0x1dd4a1f86b50f3a19d40759353042e128a0aac1b305c2103404d80c5014a05543ba86b501d603b4038819b13b205b42ca87bd1669055604d92e709622a3422a8fee81bb07c464b40c5814a07aa04dc065018a026c486857c8137026c24781550b4203720aac5db0bae0cd406ec3b1013701942ed830b0cd212e42ee863116ee178c0f685fd20c209a40aa82010136011c103833b01b908061d18dff07a6393a04dc129013507b60c691ea818b175c2ed8335018a168202cc1ed00b102e605c80b083fb1a041a6404b801a012a0fdc3191fe907de136870683eb006c2c541f184260f940a141ef801a054a004c00921de00d20f5c15b08ba1ec20f4c45d14ed079e86b92b707fa22d47f341e5846a0e9a07cc5b7025e00e2012c02501a2029407c40a9956e02a407941db88b60872024c04914190746431947904fe33ea0e6c50d041105f60b7843b0889026e267817c801f019400791ad0135003e8d68035000a06341df854706c2003a08ad0ef104204541c1859c837b00142a38f72830f228c699415fa8324a42057d01523ba1e9a039c005001a057c16982e1017e02bc0c884870bca511c3a382e3099e061c107858b00ca01cc036418782da06542b480cd13fa06cc5178af5144d02be0c380ae82bf0b4c170800d000a160c2f282cd0df902be00680af05a606440af883705c24ae405f91b3083e0e4c0de417388be0b5c0b941cb90f23742003c00706bd0086003802080af001c02b4077895601da0e2c0070fed02c625580b0804b001c012412f800e04ba06ec00701b9070e00389088383001c9ac4161800e0582072c00701c906fe0038716836f001c11c41b5800e286a0d5c0071105069600388f28313001c19c4183895610120bfc007246505f6255886482d712ac38a4157800e4ab209dc4ab027504e60038942826f001c4a9412d800e2512093c00712990466003892e8223001c4a0410f800e256a084c00712690406003896081f3001c4ae40f7800e252207ac007129d03ce003895881cf001c4a340e1800e2492066c007127d030e00389628183001c4a540b5887a14d429840ad815a07ac0f88cf2815b2f445e740ab82223702047c62f00ca18c2044c1a5114e2f6c341812680ff44a4032807f184e07945f9407fa76604e2034c893039a0712030c03b000e01bc56f852b0112256202ec0050a8d0166148805900fd013e1098b6302850126003893512da42dc503403b80764d1c564800712ae00ec02482e300ba2b044d0846f009e2b440bb80b50ee22aa436082d114ce20ec0bf404f959201744d0846f00760b8c560800712ae013c16a82df15520b3441d8a6715424bac384914c809f2b24027805d800e0b84568846d05a62aa431c895703660b7402490c514cd013e564800712ae00ec4d082e31582013c53382df05a22b4405a8aa8809f00ec0b682a9059a2a82024c03b081a103c0c18ac080772b3c01d8049009e299a024c049134201740038957107606bc56782df05a22b440478aa90b96076a02ecacf00922684564841d00ba299c16f8ad10b9620541688aa880bb2b3c01d804f855e05b201dc04913422b3c01d8ad1009e2b243ee87710d820b7c16a8a6704a22aa2027c03b15a201244d08acf1a0a0b7c55a8a6708f202ac08d85d1000e34cc0608cb3072e32b201dc04913422b3c32986870b9611ec0038957035e20ec24a8aa905a2299c2f2811b196600ec699404980920b845684049959e02fc564800712ae1d7c31c82d3155101168d9838c80872d1c1894041808a030a01ecafd188100de07c81d0806746cc386402d857e0c5a00bc149026d003e12b9464800b00dc0028017048a00f46c88bf911da01840074017806e00cc0028249002e01047b889bd1bd63b94048869b09e6355c13d802d001e0134362402d8122005c022857b086e00b40b8805c808300dc14c835a806f0924066803700ca145447480d70d9e24643c9820d009d00de00288e9137900ce01b8065008214540198d9101ae08ac12486cf12320f943c940418066364411582ff0532003a019c22b05fe23a4019800e806f00144de88e912d500ce14c803c80630a640134005848a00c40348041014200dc00280330a42092410a80ad018223cc1b480e11cfe0124021879305164702024c1f7069607a2021c5210066001410a8035008616441ed83cf1cfa39ec43d8b59049e09ec02440e1849200cc002803700d202b4060836911e648cc10a8035002e164422a83890e2a30240f787e11c222b0c73940ad806a06240c7879307c210ca034c2830081015e00b816b21b648ca020c037000a00cc1248041052e085417f822b000a00cc1248591000220fc0734041808200dc00280330492164401a804300ae085406b806920a20da447d8e5e80af001402b8037006614842d08933042a07a202bc041006e001401985210b22015c070831f01e600d4056821503ed03ce0708005006609242c882ff052e08ac10a80e79a323a1473f8e790a9a0dc420c40e18002001429080e103ea09541ef8c3c81c3001402180330b2202b610a80699d0a39fc1bb865505f5015e0208037000a00cc29082490b22015c350827706d20e1c01a928d0e461a6410a81f703f612fa02bc03704921e4c06b883f009f0f9401a4041806e010417f8001049220fc3c980d707c610ca020c52103fa))) (q (q (ReplayFast.packedGroup 6 0xe454b801b024e031c52a82d30172276c03880b4818f031c0ef8039152e1e5c52082b505ca18e409381df003600e454b89db00e202d40508229050a04cc22a80ff14f9031e0ef8039152e01c44ed86390ad21a242068a650a5a4d4c17182cd0f361e645428a4d0e661d6c3ca83430fb20f3432c40b581d615a435886b70dd21e8411081f321a900e609382e1131a02e40d7877902b200e4062809b004e448c335806f08aa42aa01cc77913b6049c00d82e1131a06bc05c81df01d21f9405a80ed01d6031c0378839024600e205ac52b0d1a056435986b10d6e1eb436087a1218e05d411281170cee44b41f1840d0c3501c603881268037049c00d8c1b00e3299403889da81671ebc09e40af8f2e04e204bc1a700c60a9a045d26100aa2302027d07d209e09a472640418a5e037a004cd05097a12eca34804f00822a1c04b808b05fe06ac004408b950e013ca3484bb009612042db86690115025e1808097016a0c1c01a40978602471c01a408ba02a022c057880709ae025a045c86d06f600d2027c4bb0902010416f8a87268e51a4025808b22b2471c183857f1872013a045c05d0cd2022c08d8a5d12162ada045c2030069013e08d8ab1155e0eac6a8404185be2a1c02d934728d212ec25e804b226603640a382050082013c08d8ab711ea31940b38186809f44cc02d84bb0902012c9a382df202a44fc3349211009d0216683827f1c1501661c284ba80af00340c8403f887e37b2000c28305fe000409d803f009a035c427822d11dd00fe09d90ef07063d3c6ad83871eea37bc01f82ff0456013456d8e5d0da63eec7e38059010a022c0e08e850166308c477822f09ba1a0c0898057076d016609d8ee91c963dd487783831e9e15341c38f6f06d20d4c1a8842d072a3d84078811527de3d1475880591ee504ee3e990ef07060e1c026814f08663554427809111de08bc1e884dd11863d6c02b813b100d053e8778383070e01341f18793109e0244477822f09ba230c02b813b100e28a2087c10f03b104c653b897a821f04dc54b937d1501034e0468569007502e65928126811b023456680b914d62834069934715a5034e01d860b055e14ac9f6805d0bca3c0a05cca0d011a2b3405f89a5021e0b440fa8aab014a05640698abd0172033c56982470c6d034ea3480d28173043c0468acd017e26940d7803b157a033c3d18b8e811b12b405c808d0436269205cc10f036600ec05c840d25ce1dcc382819d084a2b141698aab05ba0b345358aa3229a0aa450640b9821e00ec11c81ef00de02e43d4874f148e033c55e813102670b4c0294131821e07bc037803b01722eec05289a4817312b4046845503de06740a7828501720074098813302d6075c55c41ef847607bc5d5423b821e06cc01d90290eea1ad43b886c103de054c4d281170f9908e60ce82298bfa023a0cecad3083a043c01d8ad3036608a43f4819c84532b4c50682af14d608a410d82dd134908a616e8baa8437043c53b803a829f00340a740df81be05b208dc0d102362972002c005065500ee002803a803b001400e4021800a008202dc00500b505b6002816c813f001404f4219800a160a10ac0050cad08360028b2c841700145e54209800a0efa103c00517610806002823a83e300144c741ed800a295a0f1c00514fd0406002810081eb001407a41df800a2a4a0ecc005153506de0028a7482830014546413d800a162a077c4870101032e06580ee825f16bca1a4067836e019c14f81e281532d4449081430372210c30a87c8809f013c490407d8ad212ec773845509c609f46f6401b80363b9a030cdb5043201f49488038803736d410c82990071005e1d780188023005c896812f000a006c17f90ef2862004411588170032070c1708b2d2539006e00b8fcf003600142c5812f002e44b420687f1059a018410582f680c31fc401c858b22de08140df80a905c224144088f7100c2195a097c005002e04f200dc017003604bc09ec05b1f9d04be09e82dd037e07d409792bd01a6097a09ec12f257a006c09e81a3034e05e4153867b169e151c05f81be827b28f4097c01b028204bc09e82c116ea08d42c5413d803604bc14d81f0825f006c00b858b03b202fc097877f1f9d04be00d858b046a08cc09e80170b6e04bc0ef8065116621b20efc13d21ae06fa097c141027a435c00b812f11ea08140328ff4828304d416e813d21ae006c0a085fd0a8e06fe2db8039038623d411582ff040905060fa8233035a08d416e85b705a20b7c00d84a5097600e4164844103861e7c81b81de827b20b400bc13d05c604f40a081bf0c0e003400b80050a8e07b209ec04b059a10a47d18047099e020c06a879f0de204f42dc886883e306b4119858a83d7026c319404b83d612f402581c5017e07b601c8871038507ae25e842700b907160a484bc833b50fc9738677033905ee15c8b4882ab026c23240c585be10340aa82d505c2026c528812d038a26145328159273e031452e87bd14c5055616f800505aa0b84206809b02aa26340938a5513b62a4c0d780a502b201c429683f501d6045c35986b10e661b041a1890102f50556170840d0136055407a80e102720464348852d03620564a3884b7254e039c3b787750cea1ef4389879d057a03049a9821723050556170840d036605544c18967131e066e03892e70a5a) (ReplayFast.packedGroup 6 0x14c035c003074e058a029c13d046a145402d802705ba0b4402e8011101603ec22481e0802b20ac4908143042609fc001828d002a145409e806305a208d4086839903fa04fc2a840159056050c109892104fe000c029879f00be0054130801125ed014e415895f178217ac02980a9060e054a029c82b01b900c6069839a8043006c170800b000a179400180210fa202f466081f6804317943139447031e000c0008dcd04f609bc0108d29106e470c04b810c8043000401a85e5078e349416691c28037000c56d800b801a175405d8026800b00c43e980310002028416982d505a206940bf8003006e002c247801b000a04f4010805322de00e601c896c80a7064c15f811e807305b45008a0d016e0422010c2d105aa00842239447064d008616284df0249001609e82d105aa000c01c8069000a047c0108faa80730b440f2402185a2435c0f28fe680370b4416a803105a600dc005848f000606940009129027a079411a80690b5e034c08f851f1f56079c035400b806200041688003027a0b4c16a81fb034a3fd40f2844709de088c2db836902fe073c005801b1afe0f9403f401b89de006c39283e50155006e43181d104fe362c33f87271c1641346ef400b839e34cc43181d1015a33cc33f8727010a413467e4003800600249a385e50016006c0ec931300ba082c7b9401b800600249a385e501d214ac00d822b05fe000c004934709761794a34808d00ba227c2f38204801727440b6800300124d1c2f280e90a52002c00dd3130379002e001800913c1001e82180652245000e001800702e2006c1cf800b026e0b9453b8455118a1174548873d0b3a2a041a2840a8017000c00d8691000e05c416a8053004200e409c815900de039c1aa808f044e028c3de84850016484c0b484af02fa0284a36406f85aa00e409c801b000e05c400181b5014d002e001808f0015008602982d50006006c3488007004204e406081590c7a411c3ab876f068a1c4c87b8fd50221014e00d80070006014c03785770042030408c845d245e148429580e9018a07aa037c0f703d229ea029c03901ee000c003801b0aee14e4073808f01d2046429594088073000c003801b004311bc53b401b8006001c0d8817101ea008400d81e3216e44840ec86b105aa1b040f6846f218d006e0038171004203d400181b10036009c03790b701d6076435882d50d8207b4863846f0005006e00381710042000c2068039016605040ad83ad0b9a006a01cc00702e2008407a8003036e42dc9cf81d902b20b540f6401b83b2031407440078006006c00380f503e20b8416981d903da18e412181b7027a1ebc09e800701ea000c0f882e103b20b4c0f6801b0282116c0ae8039081a05dc3b78761223a427201cc00703e204f4169801b001a44b402940078072001c07082e1026d001e01c807105c2278401c807105a60b8452d8003000e02340cd841508422a2417180e880e300e400d899305aa260c038898b098225f42c680e312ce02040d283a5100606942c6815f00a650644388fe702de243a040c00700e200e44c982d51306262c260897d12ce03e431e815d00061a4400d8fd504560d141ac835705fe10d422a90a080e300e44c980f90c86006c1aa87bd090a023c22584af071100e6003801b0006194c2b491790072087422a807113160b9439e88c480e3000c01c821d0ca6006c09e845701c611540b28081035a060c4434039800e000c2b480e105a604e431c88bc800f006c00181b301ea038417082d3026e02bc09c85690222038c08c800707e61f043ce93530259001e09b800308aa001c238808101ce060c461401b8006006c07a80f701c215dc17082d3026e04e431c846d1095006e00181b3007201c40f889890d2215dc06784b301a2006c22a848513d6264a00dc00303e215dc0d98691019e12cc068801b011e264c172856902061672047c09b0f79006e0f8800301d2006c1b3896680e3000c1708071011e4544540408f800601c434882d305c206cc2bb80cf096602d405080ef14f208645298b4d21e22eb431c879d081a0a2400d85ed011d02d603882e1000606cc88f912103fe1a9408793490d5e1adc290840d0e821e845218345261227848218b8f01d101c60b282d305c2000c0d981ed03c6076431c90e3036e121c236868b019e225c05080568073000c0d9803900e20b8405a81ed03c605040ec863902ba033c345918f08b645e43b78897042e45b205ac003016a2a040ed8a7a816b15dc05c87a1016a2d3454840b980061a440d9877708ae12d205ac0cf0aee000c34881b30e321e845a693f70b3622944548a5b0aca1584173815d0c7a087c800823f042e16a4282810f02f60c3c261860f07e20a542fa4071800606cc01c82e503e226244c589830d2215dc0ae863d05ce259c03887a1047e166c5c785ed0a4203a4361815480e3033c0f8869103661ddc35b819f096e401c095840d02a100e616982d503e2262c47e89928037000c005c41d01d1000e0ef8039152e15a4344801b1132227403880e9016a05c41698a5505ce18e44ed87e50a56165c3cd8799001a1ccc3ca8fcf225a1964037840d000617242e28a6500ba15d42b986d10686002c6b940b580e2077c01c8a970ad21a2400d8127131a02e40d78769220a1a945458a4114fa4ae407189db035a04d43f2407183be)) (q (ReplayFast.packedGroup 6 0x2fc0a2804b110220644c082c502de412431d400180220024003860b0006179400180110012001c00780170c160174168800d004e000400989bd00220024118810716310006000895f046204ba001c011000e003c00b860b00ba006c002801900060b440068027002a00044af822f04623f3c455400d800e003c00b860b00ba133c14c882d12be0dcc006912c8033218c0424015800e182c02e80270022003c00b800305ba00542db80591faa081407887c4802b001c00780170c160174009c1f9180900160088007001e005c305805d056e071c25e80051632000411784d701110046003800f002e182c02e89bd045e001c305805d00220034009800b000a02448348fcf1f820dca009c0070c160174007801717f100460138299000e003c00b860b00ba0adc4d5861708420054009801112724e3a009c00f000e182c02e8017004e0a644d58421056e005416f8021147a00aa008c0150026004421882af055a0d24052800305160b748968996802306540b6400f803a0054007844700220b7c16e801e8023003c5ac803b003a00542238a010aee001c305805d0006009464c823700220064069808d1ee201f410a4019802a41f4003860b009e09a408587b6801f0074003860b00ba00541178023140e003c01680251d2a3b94773821505c2006403080268033001c305805d1dca00ec77385930ac2148c2928b6b002a389c00e8109036620c441a868d0446103400693f50ede1dd435a8c1b0032015414983050315003e16f82dd001d009651e8c9880470074003860b00ba088c00a8009097a034c0068f71188200fc0458e48803b001c30580208033498406581d4802f182c020400d8f1a001c30580170032083c00682e105ba000c01691091fe9006616980178f1a4584118822f00f221ac01782c5209206fc00380450739004e06185690201001e003802300163642003c01d0046006400b802500ca004c0038631004e21042fd807480270a2c313835d012a004c4064025803a006400b80250c5a14dc73785010bee17e483793d30409009600e80230016006401280270c520d7404a81ba804b016c023882f1226035200ec01d0031008e00c801d004a000c011803100ca006400b813d099e063414c82cd05c64d9c014835d0c3a00ca014c62728c2118c987402580460064018809b00ca4d1c16885df05ba00a40c6803500f241241c88121004900d6043857b006e05ac2ae807680531154012c0190062176416e85df04da008c04d8065268e005409e84cf031a0a6401482e311d6284401280391bfe01b424983db06ba189c2444025a5b200541d787d5032e072a011c03100ca4b6400c809b268e005c00a813d02e644a40138627004a0d7411781d30462008c04c8819013a036c41b83130b5e11cc328844d08aa00d413682dd00724b2c0cb92c8807305b42b481950262033201ac003288e4adc08f403180320054a25801b006a0b44018803d034e00e201ec019006200d40cc82110c5200f400d82dd05a206b4165813d046e0e640d28d90807b006c00c803505a200c400a81a1034605e401cc209186900d656d80028063006400b88771cde18b440b85f70036149c5a78204804b26f401e8d91067a0cfc01a8001191d006600c802180ba00544b5401780424d1c00480d3002a017400b40218042009417080d305ba000c1698031031a0034166826300d100c6170808d01a600ec03d810922a2281a012c021001e0b7c04d82d50062009c0018015059a00e400591550dee07740128189039a18a489440398036438456e40318136063409482cd04c6006a007c01501a6012401884cf031a4a441d7800f040e03f40238149074100c602480d300f500960b18920804300940108acb00ba03cc01d801505c2039400c8e911775009656580f3007645440464021959611bc17089a2803f062401c4015803e508c00a401f803e005600a8d90803f08b411e88ed0806080403389de802b009402187d3000a0c0c00a85b70b0e0084699872507c206a200ac01f00861f4c0128065002a0e243a18669006e04f411a823308e621f401840438696009a012c01f234a000425e804d004e02c40a6401f802a04f4474800b000a08d4119801b03fa12940868399053615440c287ff003e16dc0e08388803f0b240ab401b851a3fd400140158036005400f8383070a20ac3c980c90865008616e8020803f20ac6c8401b90563644049811c802b006c09e8233002a007c2db88c305ba0b8430186ce803f005400f801b027a08cc11a8065105600942f58043103a0e5c00489b5039228540068b34808704f411a8fcf029641a436787e3098a19942f0402580be46cc0088083119e014433d813e803f006c09e8233046a0054032882b004e16bc02f8feb003e24844af8619003207cc021806f004a002433489bb18fd010e09e82d305ba05840018c1900e601a200dc01500ca006c013805f0d45006e9a38015013604f411982351056189c021813f035a02f400d89b500ae048200dc5b72842002c16e80210301005600a85b705ba006a00ac82b00a600540a1892112be185409e823504660414031826d05ba0b7c0378817212e01aa037c025013e00640f98c8280d7257c7d5906110862d5c0dc85eb0a0e070c10687fb1905018e035892080a7005441589210a2a04f40318235020a) (ReplayFast.packedGroup 1 0x13d002200040e28001000e003c00b860b00ba002c4af822f020a08c4008802708e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27995 : (runProg 6 (evenMask 217) (s27995,get4 s27995 0) p27995).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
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
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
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
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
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
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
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
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h40 h42 h76 h82 h84 h86 h88 h94 h96 h100 h104 h106 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u96 (R u79 (R u76 Z790 76) 79) 96)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u92 := (R u96 (R u94 (R u88 Z1643 88) 94) 96)
  have u128 := (R u96 (R u94 (R u88 Z1647 88) 94) 96)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s27995 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4130,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u22 Z1032 22),(R (R Z5269 u84 84) u100 100),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2230,Z6778,Z2230,Z2230⟩,⟨(R u127 Z3057 127),(R Z7286 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z178 76),Z4366,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1308,Z5565,Z1308,Z1308⟩,⟨Z2377,(R Z6914 u82 82),Z2377,Z2377⟩,⟨(R u127 Z3257 127),(R (R Z7471 u40 40) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4644,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u42 Z1723 42),(R (R Z6003 u40 40) u104 104),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z7047 u82 82),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3563,(R (R Z7685 u92 92) u118 118),Z3563,Z3563⟩⟩,⟨⟨Z702,Z5098,Z702,Z702⟩,⟨Z1955,(R (R Z6544 u40 40) u104 104),Z1955,Z1955⟩,⟨(R u127 Z2840 127),(R (R (R Z7181 u40 40) u82 82) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3769,(R Z7840 u118 118),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4194 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R u22 Z1102 22) u24 24) u30 30),(R Z5299 u84 84),(R (R (R u22 Z1102 22) u24 24) u30 30),(R (R (R u22 Z1102 22) u24 24) u30 30)⟩,⟨Z2259,(R Z6825 u92 92),Z2259,Z2259⟩,⟨Z3096,Z7329,Z3096,Z3096⟩⟩,⟨⟨Z247,Z4410,Z247,Z247⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z5614 u100 100),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6943,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3335,(R (R Z7590 u40 40) u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u76 Z488 76),Z4732,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1810,(R Z6104 u82 82),Z1810,Z1810⟩,⟨Z2647,Z7098,Z2647,Z2647⟩,⟨Z3632,Z7754,Z3632,Z3632⟩⟩,⟨⟨(R u79 Z747 79),(R Z5154 u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2025 u104 104),(R (R Z6635 u40 40) u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R (R Z2906 u104 104) u118 118) u128 128),(R Z7217 u82 82),(R (R (R Z2906 u104 104) u118 118) u128 128),(R (R (R Z2906 u104 104) u118 118) u128 128)⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4232 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1181 u95 95),Z5427,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2331,(R (R (R Z6867 u40 40) u104 104) u118 118),Z2331,Z2331⟩,⟨(R u127 Z3152 127),(R (R Z7377 u40 40) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z297 u86 86),Z4460,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u94 Z1479 94),(R Z5776 u100 100),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2514 49),(R Z6999 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3452,(R Z7643 u92 92),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z557 79),Z4799,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1843 u40 40),(R Z6212 u82 82),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R Z2695 u84 84),Z7131,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3680,(R (R Z7779 u40 40) u104 104),Z3680,Z3680⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5209 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u42 Z2138 42),Z6713,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z2961,(R (R Z7237 u82 82) u92 92),Z2961,Z2961⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4330 u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1265,(R Z5545 u100 100),Z1265,Z1265⟩,⟨(R u42 Z2354 42),(R (R Z6894 u40 40) u104 104),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R Z3203 u30 30),(R Z7429 u92 92),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4572 u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u96 (R u94 Z1542 94) 96),Z5814,(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R u113 Z2539 113),Z7027,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3500,(R (R (R Z7668 u40 40) u92 92) u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z646 79),Z4898,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1919,Z6428,Z1919,Z1919⟩,⟨(R u22 Z2757 22),Z7160,(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3733,(R (R Z7822 u40 40) u104 104),Z3733,Z3733⟩⟩,⟨⟨(R Z967 u84 84),(R Z5234 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u42 Z2154 42),(R Z6754 u82 82),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R Z3012 u106 106),(R (R (R Z7265 u40 40) u82 82) u104 104),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4138,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1070 u86 86),(R (R Z5274 u84 84) u100 100),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2240,(R (R Z6786 u40 40) u104 104),Z2240,Z2240⟩,⟨Z3068,(R (R Z7290 u82 82) u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z201 1),Z4374,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1324,Z5576,Z1324,Z1324⟩,⟨Z2384,(R Z6920 u92 92),Z2384,Z2384⟩,⟨(R u63 Z3266 63),Z7480,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4684,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1761 u100 100),(R Z6024 u118 118),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2598 49),(R (R Z7051 u82 82) u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3578,(R (R Z7734 u40 40) u104 104),Z3578,Z3578⟩⟩,⟨⟨(R u94 Z714 94),Z5107,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6564 u118 118),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u127 Z2849 127),(R (R Z7186 u82 82) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3793,Z7845,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4202 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1153 u24 24),(R Z5303 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R Z2289 u100 100) u106 106),Z6839,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3105,(R Z7338 u92 92),Z3105,Z3105⟩⟩,⟨⟨(R u22 Z263 22),Z4419,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1396,(R Z5669 u100 100),Z1396,Z1396⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z6975 u40 40) u92 92) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3355,(R (R Z7613 u40 40) u104 104),Z3355,Z3355⟩⟩,⟨⟨(R Z510 u106 106),Z4759,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R Z1815 u100 100),Z6140,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2664,Z7103,Z2664,Z2664⟩,⟨Z3642,Z7758,Z3642,Z3642⟩⟩,⟨⟨(R u79 Z753 79),Z5159,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2083,(R (R Z6643 u40 40) u104 104),Z2083,Z2083⟩,⟨(R u49 Z2927 49),(R Z7221 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3855⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4240 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R Z5511 u100 100),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2341,(R Z6872 u118 118),Z2341,Z2341⟩,⟨(R u127 Z3163 127),(R (R (R Z7381 u40 40) u104 104) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z302 15),Z4480,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u94 Z1483 94),(R Z5783 u100 100),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2527 113),(R Z7007 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3460,(R Z7647 u92 92),Z3460,Z3460⟩⟩,⟨⟨(R u76 Z606 76),Z4818,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1885,Z6256,Z1885,Z1885⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z7135 u118 118),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3686,(R (R Z7797 u40 40) u104 104),Z3686,Z3686⟩⟩,⟨⟨(R u22 Z881 22),(R Z5220 u84 84),(R u22 Z881 22),(R u22 Z881 22)⟩,⟨(R u42 Z2142 42),Z6726,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨Z2976,(R Z7251 u82 82),Z2976,Z2976⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4338,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1286,(R Z5549 u100 100),Z1286,Z1286⟩,⟨Z2358,Z6900,Z2358,Z2358⟩,⟨(R u94 Z3222 94),(R Z7433 u92 92),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4588 u100 100),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5865,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2543 49),Z7031,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3528,(R (R (R Z7672 u40 40) u92 92) u104 104),Z3528,Z3528⟩⟩,⟨⟨(R u79 Z657 79),(R Z5060 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1924,(R Z6456 u92 92),Z1924,Z1924⟩,⟨(R u22 Z2768 22),Z7164,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3739,(R (R Z7826 u40 40) u104 104),Z3739,Z3739⟩⟩,⟨⟨Z974,(R Z5241 u84 84),Z974,Z974⟩,⟨(R u42 Z2159 42),(R Z6758 u82 82),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R Z3016 u106 106),(R (R (R Z7274 u40 40) u82 82) u104 104),(R Z3016 u106 106),(R Z3016 u106 106)⟩,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4156,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1075,(R Z5279 u84 84),Z1075,Z1075⟩,⟨(R u42 Z2244 42),Z6812,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3084,(R (R Z7300 u40 40) u104 104),Z3084,Z3084⟩⟩,⟨⟨(R u65 Z226 65),Z4392,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1343,Z5580,Z1343,Z1343⟩,⟨Z2394,(R Z6930 u118 118),Z2394,Z2394⟩,⟨(R u63 Z3272 63),(R Z7486 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4700,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1770,(R Z6056 u92 92),Z1770,Z1770⟩,⟨(R u113 Z2622 113),Z7062,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3587,Z7744,Z3587,Z3587⟩⟩,⟨⟨(R Z719 u80 80),Z5113,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1975 u118 118),Z6580,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2859,(R Z7192 u82 82),Z2859,Z2859⟩,⟨Z3811,Z7850,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4213 u84 84) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1159 88),(R Z5307 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2312,Z6847,Z2312,Z2312⟩,⟨(R (R Z3122 u92 92) u128 128),(R Z7342 u92 92),(R (R Z3122 u92 92) u128 128),(R (R Z3122 u92 92) u128 128)⟩⟩,⟨⟨Z282,(R Z4432 u100 100),Z282,Z282⟩,⟨(R Z1418 u12 12),(R Z5756 u100 100),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R Z2476 u40 40),(R (R Z6980 u92 92) u118 118),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3393,(R (R Z7617 u40 40) u104 104),Z3393,Z3393⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4771 u84 84),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1822,Z6168,Z1822,Z1822⟩,⟨Z2669,(R Z7108 u92 92),Z2669,Z2669⟩,⟨Z3651,(R Z7764 u118 118),Z3651,Z3651⟩⟩,⟨⟨(R u15 Z762 15),Z5163,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u42 Z2089 42),(R (R (R Z6648 u40 40) u104 104) u118 118),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u113 Z2943 113),(R (R Z7225 u82 82) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3863⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4248 u84 84),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1238,(R Z5522 u100 100),Z1238,Z1238⟩,⟨Z2345,Z6878,Z2345,Z2345⟩,⟨Z3175,(R Z7390 u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z320 15),Z4500,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u96 (R u94 Z1527 94) 96),(R Z5787 u100 100),(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨(R u113 Z2531 113),(R (R Z7016 u40 40) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3467,(R Z7651 u92 92),Z3467,Z3467⟩⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u92 92),Z4824,(R (R (R u76 Z616 76) u80 80) u92 92),(R (R (R u76 Z616 76) u80 80) u92 92)⟩,⟨Z1894,(R Z6304 u92 92),Z1894,Z1894⟩,⟨(R u49 Z2719 49),(R (R Z7152 u40 40) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3710,Z7804,Z3710,Z3710⟩⟩,⟨⟨Z925,(R (R Z5225 u84 84) u100 100),Z925,Z925⟩,⟨(R u42 Z2146 42),Z6732,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u42 Z2981 42),(R (R Z7255 u82 82) u118 118),(R u42 Z2981 42),(R u42 Z2981 42)⟩,Z3885⟩⟩,⟨⟨⟨Z160,Z4350,Z160,Z160⟩,⟨Z1291,Z5554,Z1291,Z1291⟩,⟨Z2362,(R (R Z6905 u82 82) u92 92),Z2362,Z2362⟩,⟨(R u63 Z3234 63),(R Z7451 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4608,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5964 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2547 49),(R Z7036 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3538,(R (R Z7676 u92 92) u118 118),Z3538,Z3538⟩⟩,⟨⟨Z671,(R Z5065 u84 84),Z671,Z671⟩,⟨Z1932,(R Z6472 u92 92),Z1932,Z1932⟩,⟨Z2806,Z7169,Z2806,Z2806⟩,⟨Z3759,(R (R (R Z7830 u40 40) u104 104) u118 118),Z3759,Z3759⟩⟩,⟨⟨Z984,(R Z5246 u84 84),Z984,Z984⟩,⟨Z2197,(R (R Z6762 u82 82) u118 118),Z2197,Z2197⟩,⟨(R u63 Z3025 63),(R Z7278 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4176,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u22 Z1095 22),(R Z5283 u84 84),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2250,(R Z6820 u92 92),Z2250,Z2250⟩,⟨Z3091,(R (R Z7325 u40 40) u104 104),Z3091,Z3091⟩⟩,⟨⟨(R u65 Z237 65),Z4405,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1366,Z5584,Z1366,Z1366⟩,⟨(R Z2399 u106 106),Z6937,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3320,(R Z7573 u92 92),Z3320,Z3320⟩⟩,⟨⟨(R u42 Z469 42),Z4716,(R u42 Z469 42),(R u42 Z469 42)⟩,⟨Z1788,(R (R Z6076 u40 40) u104 104),Z1788,Z1788⟩,⟨(R u113 Z2633 113),(R (R Z7075 u40 40) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3595,(R (R Z7750 u40 40) u104 104),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z731 15),Z5129,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z2001 u40 40),(R Z6624 u118 118),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7197 u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4220 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1167,(R Z5311 u84 84),Z1167,Z1167⟩,⟨Z2327,(R (R Z6863 u40 40) u104 104),Z2327,Z2327⟩,⟨(R u63 Z3128 63),Z7359,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z291,Z4450,Z291,Z291⟩,⟨(R Z1469 u30 30),(R Z5760 u100 100),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2501 u104 104) u128 128),Z6995,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3399,Z7623,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z550 79),(R Z4780 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1832,(R Z6196 u82 82),Z1832,Z1832⟩,⟨Z2673,(R Z7114 u92 92),Z2673,Z2673⟩,⟨Z3672,(R Z7768 u118 118),Z3672,Z3672⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5187,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2133 u106 106),Z6656,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2953 113),(R (R Z7233 u82 82) u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4316,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1259,Z5530,Z1259,Z1259⟩,⟨Z2350,(R Z6883 u118 118),Z2350,Z2350⟩,⟨(R Z3199 u30 30),(R Z7411 u92 92),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z335 79),Z4512,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u94 Z1533 94),Z5807,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u113 Z2535 113),(R (R (R Z7020 u40 40) u104 104) u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3493,(R Z7659 u92 92),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z621 15),(R Z4866 u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1901,(R Z6404 u92 92),Z1901,Z1901⟩,⟨(R u113 Z2744 113),(R (R (R Z7156 u40 40) u104 104) u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3718,(R (R Z7818 u40 40) u104 104),Z3718,Z3718⟩⟩,⟨⟨Z960,(R Z5230 u84 84),Z960,Z960⟩,⟨(R u42 Z2150 42),Z6742,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z2995,(R Z7261 u82 82),Z2995,Z2995⟩,(R Z3982 u84 84)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4358,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1298,Z5558,Z1298,Z1298⟩,⟨(R u42 Z2366 42),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨(R u63 Z3247 63),(R (R Z7461 u40 40) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u88 Z391 88),Z4628,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5991,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2551 49),(R (R Z7041 u82 82) u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3553,(R (R Z7680 u92 92) u118 118),Z3553,Z3553⟩⟩,⟨⟨(R Z694 u30 30),(R Z5071 u84 84),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1942,(R Z6492 u92 92),Z1942,Z1942⟩,⟨(R u63 Z2815 63),(R Z7173 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3763,(R Z7835 u118 118),Z3763,Z3763⟩⟩,⟨⟨(R Z996 u24 24),(R Z5255 u84 84),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2218,(R (R Z6772 u40 40) u104 104),Z2218,Z2218⟩,⟨(R u127 Z3049 127),(R Z7282 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4132,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1063,(R (R Z5271 u84 84) u100 100),Z1063,Z1063⟩,⟨Z2235,(R Z6781 u92 92),Z2235,Z2235⟩,⟨(R u127 Z3061 127),(R Z7287 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z4368,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1311 u30 30),Z5572,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2378,(R (R Z6915 u82 82) u118 118),Z2378,Z2378⟩,⟨(R u127 Z3258 127),(R (R (R Z7472 u40 40) u104 104) u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4648,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1735,(R (R Z6004 u40 40) u104 104),Z1735,Z1735⟩,⟨Z2594,(R Z7048 u82 82),Z2594,Z2594⟩,⟨Z3572,(R Z7686 u92 92),Z3572,Z3572⟩⟩,⟨⟨(R u94 Z703 94),Z5103,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1957,Z6548,Z1957,Z1957⟩,⟨(R u127 Z2841 127),(R Z7182 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3771,Z7841,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4196 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1129,(R Z5300 u84 84),Z1129,Z1129⟩,⟨(R u76 Z2275 76),(R Z6826 u92 92),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3097,(R Z7333 u92 92),Z3097,Z3097⟩⟩,⟨⟨(R u22 Z259 22),Z4412,(R u22 Z259 22),(R u22 Z259 22)⟩,⟨(R (R Z1389 u92 92) u95 95),(R Z5616 u100 100),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6945,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3341,Z7596,Z3341,Z3341⟩⟩,⟨⟨(R u76 Z496 76),(R Z4751 u84 84),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R Z1812 u100 100),Z6107,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2652,(R (R Z7100 u40 40) u104 104),Z2652,Z2652⟩,⟨Z3633,Z7755,Z3633,Z3633⟩⟩,⟨⟨(R u79 Z748 79),(R Z5155 u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2027 u104 104),(R (R Z6636 u40 40) u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2912,(R Z7218 u82 82),Z2912,Z2912⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4234 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u96 (R u88 Z1216 88) 96),Z5429,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2338,(R (R Z6868 u40 40) u104 104),Z2338,Z2338⟩,⟨(R u127 Z3153 127),(R (R Z7378 u40 40) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z298 u86 86),Z4466,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u94 Z1480 94),(R Z5777 u100 100),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2524 49),Z7000,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3455,(R Z7644 u92 92),Z3455,Z3455⟩⟩,⟨⟨(R u76 Z593 76),Z4814,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1844 u40 40),(R Z6220 u82 82),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R (R Z2696 u84 84) u100 100),Z7132,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3682,(R (R (R Z7780 u40 40) u104 104) u118 118),Z3682,Z3682⟩⟩,⟨⟨(R u22 Z875 22),(R Z5210 u84 84),(R u22 Z875 22),(R u22 Z875 22)⟩,⟨(R u42 Z2139 42),(R Z6714 u82 82),(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨Z2965,(R Z7248 u82 82),Z2965,Z2965⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4332 u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1282,(R Z5546 u100 100),Z1282,Z1282⟩,⟨(R u42 Z2355 42),Z6895,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3209,(R Z7430 u92 92),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z346 79),(R Z4576 u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u94 Z1545 94),Z5816,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u113 Z2540 113),Z7028,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3505,(R (R (R Z7669 u40 40) u92 92) u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z647 79),Z4900,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1920,Z6436,Z1920,Z1920⟩,⟨(R u22 Z2763 22),(R Z7161 u118 118),(R u22 Z2763 22),(R u22 Z2763 22)⟩,⟨Z3735,(R (R Z7823 u40 40) u104 104),Z3735,Z3735⟩⟩,⟨⟨Z969,(R (R Z5237 u84 84) u100 100),Z969,Z969⟩,⟨(R u42 Z2155 42),(R Z6755 u82 82),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨Z3013,(R (R Z7270 u82 82) u118 118),Z3013,Z3013⟩,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4140,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1071 u86 86),(R (R Z5275 u84 84) u100 100),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2241,Z6790,Z2241,Z2241⟩,⟨Z3071,(R Z7291 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z213 1),(R Z4384 u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u94 Z1333 94),Z5577,(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2388,(R (R Z6925 u40 40) u104 104),Z2388,Z2388⟩,⟨(R u63 Z3267 63),(R Z7481 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4688,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1762 u100 100) u106 106),Z6028,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2609 49),(R Z7052 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3581,(R Z7739 u118 118),Z3581,Z3581⟩⟩,⟨⟨Z715,Z5110,Z715,Z715⟩,⟨(R Z1972 u104 104),Z6568,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z2850 127),(R Z7187 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3794,(R Z7846 u118 118),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4204 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1154 u24 24),(R Z5304 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2295,(R (R Z6841 u40 40) u104 104),Z2295,Z2295⟩,⟨Z3111,(R Z7339 u92 92),Z3111,Z3111⟩⟩,⟨⟨(R u22 Z267 22),Z4420,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1398,(R Z5671 u100 100),Z1398,Z1398⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6977 u92 92),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3357,(R (R Z7614 u40 40) u104 104),Z3357,Z3357⟩⟩,⟨⟨Z512,Z4766,Z512,Z512⟩,⟨Z1817,(R (R Z6143 u40 40) u104 104),Z1817,Z1817⟩,⟨Z2665,Z7104,Z2665,Z2665⟩,⟨Z3644,Z7759,Z3644,Z3644⟩⟩,⟨⟨(R u79 Z755 79),Z5160,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u42 Z2084 42),(R (R Z6644 u40 40) u104 104),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u49 Z2930 49),(R Z7222 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4242 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5512,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2342,Z6873,Z2342,Z2342⟩,⟨(R u127 Z3164 127),(R (R Z7382 u40 40) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4484,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1491,(R Z5784 u100 100),Z1491,Z1491⟩,⟨(R u113 Z2528 113),(R (R Z7009 u40 40) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3462,(R Z7648 u92 92),Z3462,Z3462⟩⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z4821,(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,⟨Z1887,(R (R Z6267 u40 40) u104 104),Z1887,Z1887⟩,⟨Z2700,Z7136,Z2700,Z2700⟩,⟨Z3699,(R (R Z7799 u40 40) u104 104),Z3699,Z3699⟩⟩,⟨⟨Z888,(R Z5221 u84 84),Z888,Z888⟩,⟨(R u42 Z2143 42),(R Z6729 u118 118),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u42 Z2977 42),(R Z7252 u82 82),(R u42 Z2977 42),(R u42 Z2977 42)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4340,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1287,(R Z5550 u100 100),Z1287,Z1287⟩,⟨(R u42 Z2359 42),(R Z6901 u82 82),(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R (R Z3224 u118 118) u128 128),Z7444,(R (R Z3224 u118 118) u128 128),(R (R Z3224 u118 118) u128 128)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4592,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5868,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2544 49),(R Z7032 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3531,(R Z7673 u92 92),Z3531,Z3531⟩⟩,⟨⟨(R u79 Z659 79),(R Z5061 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1929,(R (R (R Z6465 u40 40) u92 92) u104 104),Z1929,Z1929⟩,⟨(R u22 Z2769 22),(R Z7165 u118 118),(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3741,(R (R Z7827 u40 40) u104 104),Z3741,Z3741⟩⟩,⟨⟨Z978,(R Z5243 u84 84),Z978,Z978⟩,⟨(R u42 Z2162 42),(R Z6759 u82 82),(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R Z3017 u106 106),(R (R (R Z7275 u40 40) u82 82) u104 104),(R Z3017 u106 106),(R Z3017 u106 106)⟩,(R Z4012 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4160,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u22 Z1082 22),(R Z5280 u84 84),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u42 Z2245 42),Z6813,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3085,Z7304,Z3085,Z3085⟩⟩,⟨⟨(R u65 Z227 65),Z4400,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1356,Z5581,Z1356,Z1356⟩,⟨(R Z2395 u106 106),Z6933,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3317,(R Z7488 u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z450 65),Z4704,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1782,Z6064,Z1782,Z1782⟩,⟨(R u113 Z2623 113),Z7065,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3589,(R Z7746 u118 118),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z726 15),Z5114,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1976 u104 104) u118 118),Z6600,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z2860,(R Z7193 u82 82),Z2860,Z2860⟩,⟨Z3813,(R Z7851 u118 118),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4214 u84 84) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1161 88),(R Z5308 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2318,(R (R Z6849 u40 40) u104 104),Z2318,Z2318⟩,⟨(R (R Z3123 u92 92) u128 128),Z7353,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨Z284,Z4436,Z284,Z284⟩,⟨(R (R Z1420 u12 12) u32 32),(R Z5757 u100 100),(R (R Z1420 u12 12) u32 32),(R (R Z1420 u12 12) u32 32)⟩,⟨Z2477,(R Z6981 u92 92),Z2477,Z2477⟩,⟨Z3394,Z7618,Z3394,Z3394⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4772 u84 84),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1826,(R Z6176 u82 82),Z1826,Z1826⟩,⟨Z2670,(R (R (R Z7111 u40 40) u92 92) u104 104),Z2670,Z2670⟩,⟨Z3654,Z7765,Z3654,Z3654⟩⟩,⟨⟨(R u15 Z767 15),Z5164,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2109,(R (R Z6649 u40 40) u104 104),Z2109,Z2109⟩,⟨(R u113 Z2946 113),(R (R Z7228 u82 82) u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3864⟩⟩,⟨⟨⟨Z88,(R Z4250 u84 84),Z88,Z88⟩,⟨Z1239,Z5523,Z1239,Z1239⟩,⟨Z2347,Z6880,Z2347,Z2347⟩,⟨Z3177,Z7392,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z328 79),Z4502,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u96 (R u94 Z1529 94) 96),(R Z5788 u100 100),(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R u113 Z2532 113),(R (R Z7017 u40 40) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3488,(R (R (R Z7653 u40 40) u92 92) u104 104),Z3488,Z3488⟩⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u92 92),Z4825,(R (R (R u76 Z617 76) u80 80) u92 92),(R (R (R u76 Z617 76) u80 80) u92 92)⟩,⟨Z1896,Z6312,Z1896,Z1896⟩,⟨(R u113 Z2738 113),(R (R Z7153 u40 40) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3713,(R Z7813 u118 118),Z3713,Z3713⟩⟩,⟨⟨Z926,(R Z5226 u84 84),Z926,Z926⟩,⟨(R u42 Z2147 42),(R Z6736 u92 92),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u42 Z2984 42),(R Z7256 u82 82),(R u42 Z2984 42),(R u42 Z2984 42)⟩,Z3886⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4352,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1292,Z5555,Z1292,Z1292⟩,⟨Z2363,(R Z6907 u82 82),Z2363,Z2363⟩,⟨(R u63 Z3237 63),(R (R Z7454 u40 40) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z380,Z4612,Z380,Z380⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5968,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2548 49),(R Z7037 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3540,(R Z7677 u92 92),Z3540,Z3540⟩⟩,⟨⟨Z689,(R Z5067 u84 84),Z689,Z689⟩,⟨Z1933,(R Z6476 u92 92),Z1933,Z1933⟩,⟨(R u63 Z2808 63),(R Z7170 u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3760,(R (R Z7831 u40 40) u104 104),Z3760,Z3760⟩⟩,⟨⟨Z985,(R (R Z5248 u84 84) u100 100),Z985,Z985⟩,⟨Z2212,(R Z6763 u82 82),Z2212,Z2212⟩,⟨(R u63 Z3037 63),(R Z7279 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4180,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R u22 Z1097 22) u24 24) u30 30),(R Z5284 u84 84),(R (R (R u22 Z1097 22) u24 24) u30 30),(R (R (R u22 Z1097 22) u24 24) u30 30)⟩,⟨(R u42 Z2253 42),(R (R (R Z6822 u40 40) u92 92) u104 104),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3092,Z7326,Z3092,Z3092⟩⟩,⟨⟨(R u65 Z238 65),Z4406,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1381,Z5585,Z1381,Z1381⟩,⟨(R Z2400 u106 106),(R (R Z6939 u40 40) u104 104),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3324,(R Z7574 u92 92),Z3324,Z3324⟩⟩,⟨⟨(R u42 Z478 42),Z4720,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1789,Z6080,Z1789,Z1789⟩,⟨(R u113 Z2634 113),(R Z7080 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3596,(R (R Z7751 u40 40) u104 104),Z3596,Z3596⟩⟩,⟨⟨(R u15 Z732 15),Z5134,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z2002 u40 40),Z6628,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7199 u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4222 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1168,(R Z5312 u84 84),Z1168,Z1168⟩,⟨Z2328,(R (R Z6864 u40 40) u104 104),Z2328,Z2328⟩,⟨(R u63 Z3137 63),Z7361,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z294 u86 86),Z4452,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1470 u30 30),(R Z5766 u100 100),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z6996,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3418,Z7624,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z551 79),(R Z4781 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1833,(R Z6204 u82 82),Z1833,Z1833⟩,⟨Z2678,(R (R Z7116 u92 92) u118 118),Z2678,Z2678⟩,⟨Z3675,(R (R Z7776 u40 40) u104 104),Z3675,Z3675⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5188,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2134 u106 106),(R Z6668 u118 118),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2955 113),(R (R Z7234 u82 82) u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4318,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1260,Z5531,Z1260,Z1260⟩,⟨Z2351,(R Z6884 u82 82),Z2351,Z2351⟩,⟨(R Z3200 u30 30),(R (R Z7416 u40 40) u104 104),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4556 u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u94 Z1536 94),Z5810,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2536 113),(R (R Z7021 u40 40) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3495,(R Z7663 u92 92),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z622 15),(R Z4867 u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1906,Z6412,Z1906,Z1906⟩,⟨(R u113 Z2745 113),(R (R Z7157 u40 40) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3719,(R (R Z7819 u40 40) u104 104),Z3719,Z3719⟩⟩,⟨⟨(R Z964 u84 84),(R Z5231 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u42 Z2151 42),Z6747,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3002,(R Z7262 u82 82),Z3002,Z3002⟩,(R Z3984 u84 84)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4360,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1302,Z5561,Z1302,Z1302⟩,⟨(R u42 Z2367 42),(R Z6911 u82 82),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3253 127),(R (R Z7468 u40 40) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4632,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5992,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2569 113),(R Z7043 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3555,(R Z7682 u92 92),Z3555,Z3555⟩⟩,⟨⟨(R Z695 u30 30),(R Z5072 u84 84),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1943,Z6536,Z1943,Z1943⟩,⟨(R u63 Z2826 63),(R Z7175 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3764,Z7836,Z3764,Z3764⟩⟩,⟨⟨Z1023,(R Z5256 u84 84),Z1023,Z1023⟩,⟨Z2219,Z6774,Z2219,Z2219⟩,⟨(R u127 Z3050 127),(R Z7283 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4134,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1064,(R (R Z5272 u84 84) u100 100),Z1064,Z1064⟩,⟨Z2237,Z6783,Z2237,Z2237⟩,⟨(R u127 Z3062 127),(R (R Z7288 u82 82) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z194,Z4370,Z194,Z194⟩,⟨(R u94 Z1320 94),Z5573,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2382,(R Z6916 u82 82),Z2382,Z2382⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R Z7473 u40 40) u104 104),(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩,⟨⟨(R u65 Z434 65),Z4676,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1759 u100 100) u106 106),Z6008,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u49 Z2596 49),(R Z7049 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3575,(R (R Z7687 u92 92) u118 118),Z3575,Z3575⟩⟩,⟨⟨(R u94 Z705 94),(R Z5105 u100 100),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1959,Z6551,Z1959,Z1959⟩,⟨(R u127 Z2846 127),(R Z7183 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3773,(R Z7842 u118 118),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4198 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1150 u24 24),(R Z5301 u84 84),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u76 Z2278 76),(R (R Z6827 u92 92) u118 118),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3099,(R Z7334 u92 92),Z3099,Z3099⟩⟩,⟨⟨(R u22 Z261 22),Z4417,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R (R Z1390 u92 92) u95 95),Z5652,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6959 u92 92),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3351,Z7601,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z497 76),Z4754,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R Z1813 u100 100),(R Z6124 u92 92),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2658,Z7101,Z2658,Z2658⟩,⟨Z3635,Z7756,Z3635,Z3635⟩⟩,⟨⟨(R u79 Z750 79),(R Z5156 u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2028 u104 104),(R (R Z6639 u40 40) u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2920 49),(R Z7219 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4236 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R Z5464 u100 100),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2339,Z6870,Z2339,Z2339⟩,⟨(R u127 Z3154 127),(R (R Z7379 u40 40) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z299 u86 86),Z4468,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u94 Z1481 94),(R Z5778 u100 100),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2525 113),(R (R Z7002 u40 40) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3456,(R (R (R Z7645 u40 40) u92 92) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u76 Z595 76),(R Z4816 u100 100),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1871,(R (R Z6228 u82 82) u118 118),Z1871,Z1871⟩,⟨(R (R Z2697 u84 84) u100 100),Z7133,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3683,(R (R Z7781 u40 40) u104 104),Z3683,Z3683⟩⟩,⟨⟨(R u22 Z876 22),(R (R Z5212 u84 84) u100 100),(R u22 Z876 22),(R u22 Z876 22)⟩,⟨(R u42 Z2140 42),Z6716,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨Z2966,(R Z7249 u82 82),Z2966,Z2966⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4334,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1283,(R Z5547 u100 100),Z1283,Z1283⟩,⟨Z2356,Z6898,Z2356,Z2356⟩,⟨(R u94 Z3210 94),(R Z7431 u92 92),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z349,(R Z4580 u100 100),Z349,Z349⟩,⟨(R u94 (R Z1551 u86 86) 94),Z5858,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨Z2541,(R Z7029 u118 118),Z2541,Z2541⟩,⟨Z3506,(R (R (R Z7670 u40 40) u92 92) u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z648 79),(R Z5058 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1922,(R Z6444 u118 118),Z1922,Z1922⟩,⟨(R u22 Z2766 22),Z7162,(R u22 Z2766 22),(R u22 Z2766 22)⟩,⟨Z3737,(R (R Z7824 u40 40) u104 104),Z3737,Z3737⟩⟩,⟨⟨Z972,(R Z5238 u84 84),Z972,Z972⟩,⟨(R u42 Z2156 42),(R Z6756 u82 82),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R Z3014 u106 106),(R (R (R Z7272 u40 40) u82 82) u104 104),(R Z3014 u106 106),(R Z3014 u106 106)⟩,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4144,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1072 u86 86),(R (R Z5276 u84 84) u100 100),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2242,(R Z6791 u118 118),Z2242,Z2242⟩,⟨Z3075,(R (R Z7292 u82 82) u118 118),Z3075,Z3075⟩⟩,⟨⟨(R u65 Z221 65),Z4388,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1338 u82 82) u92 92),Z5578,(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2389,Z6927,Z2389,Z2389⟩,⟨(R u63 Z3269 63),Z7482,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4692,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1763 u106 106),(R Z6036 u82 82),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2610 49),Z7058,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3582,(R (R Z7741 u40 40) u104 104),Z3582,Z3582⟩⟩,⟨⟨(R u94 Z716 94),Z5111,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R (R Z1973 u104 104) u118 118),(R (R Z6575 u40 40) u104 104),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u127 Z2852 127),(R Z7189 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3799,(R Z7848 u118 118),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4206 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1156 88),(R Z5305 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2300,Z6842,Z2300,Z2300⟩,⟨(R (R Z3119 u92 92) u128 128),(R Z7340 u92 92),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨Z275,Z4422,Z275,Z275⟩,⟨Z1403,(R Z5753 u100 100),Z1403,Z1403⟩,⟨Z2454,(R Z6978 u92 92),Z2454,Z2454⟩,⟨Z3359,(R (R Z7615 u40 40) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z525 15),(R Z4769 u84 84),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1820,(R (R Z6144 u40 40) u104 104),Z1820,Z1820⟩,⟨Z2666,(R Z7105 u118 118),Z2666,Z2666⟩,⟨Z3645,(R Z7761 u118 118),Z3645,Z3645⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),Z5161,(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨(R u42 Z2086 42),(R (R (R Z6645 u40 40) u104 104) u118 118),(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u49 Z2932 49),(R Z7223 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4244 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1235,Z5517,Z1235,Z1235⟩,⟨Z2343,Z6875,Z2343,Z2343⟩,⟨(R u127 Z3165 127),Z7387,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4492,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1492,(R Z5785 u100 100),Z1492,Z1492⟩,⟨(R u113 Z2529 113),Z7012,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3464,(R Z7649 u92 92),Z3464,Z3464⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4822,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨Z1892,(R (R Z6268 u40 40) u104 104),Z1892,Z1892⟩,⟨(R u49 Z2706 49),(R (R Z7138 u40 40) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3704,(R (R (R Z7801 u40 40) u104 104) u118 118),Z3704,Z3704⟩⟩,⟨⟨Z917,(R Z5222 u84 84),Z917,Z917⟩,⟨(R u42 Z2144 42),Z6730,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z2978,(R Z7253 u82 82),Z2978,Z2978⟩,Z3883⟩⟩,⟨⟨⟨Z139,Z4346,Z139,Z139⟩,⟨Z1288,Z5551,Z1288,Z1288⟩,⟨(R u42 Z2360 42),(R Z6902 u82 82),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u63 Z3232 63),(R (R Z7446 u40 40) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4600,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1659,Z5870,Z1659,Z1659⟩,⟨(R u49 Z2545 49),Z7033,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3534,(R Z7674 u92 92),Z3534,Z3534⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5063 u84 84) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1930,(R (R (R Z6467 u40 40) u92 92) u104 104),Z1930,Z1930⟩,⟨(R u22 Z2773 22),Z7166,(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3756,(R (R (R Z7828 u40 40) u104 104) u118 118),Z3756,Z3756⟩⟩,⟨⟨Z979,(R Z5244 u84 84),Z979,Z979⟩,⟨Z2189,(R Z6760 u82 82),Z2189,Z2189⟩,⟨Z3018,(R (R (R (R Z7276 u40 40) u82 82) u104 104) u118 118),Z3018,Z3018⟩,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4168,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u22 Z1083 22),(R Z5281 u84 84),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2247,Z6814,Z2247,Z2247⟩,⟨Z3086,(R Z7305 u118 118),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z232 65),Z4401,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1357,Z5582,Z1357,Z1357⟩,⟨(R Z2396 u106 106),(R Z6934 u92 92),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3318,(R (R (R Z7571 u40 40) u92 92) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z452 65),Z4708,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1786,Z6072,Z1786,Z1786⟩,⟨(R u113 Z2624 113),Z7067,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3591,(R (R Z7748 u40 40) u104 104),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z727 15),Z5118,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1977,(R (R Z6603 u40 40) u104 104),Z1977,Z1977⟩,⟨(R Z2881 u24 24),(R (R (R Z7195 u40 40) u82 82) u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3823,(R Z7852 u118 118),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4215 u84 84) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1162 88),(R Z5309 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2319,(R Z6854 u118 118),Z2319,Z2319⟩,⟨Z3124,(R (R Z7355 u40 40) u104 104),Z3124,Z3124⟩⟩,⟨⟨Z286,Z4440,Z286,Z286⟩,⟨Z1447,(R Z5758 u100 100),Z1447,Z1447⟩,⟨(R Z2478 u40 40),Z6993,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3395,Z7619,Z3395,Z3395⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4774 u84 84) u100 100),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1827,(R Z6184 u82 82),Z1827,Z1827⟩,⟨Z2671,(R Z7112 u92 92),Z2671,Z2671⟩,⟨Z3661,(R Z7766 u118 118),Z3661,Z3661⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5183,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2130 u106 106),(R (R Z6651 u40 40) u104 104),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2947 113),(R (R (R (R Z7231 u40 40) u82 82) u92 92) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4252 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1247,Z5528,Z1247,Z1247⟩,⟨Z2348,(R Z6881 u118 118),Z2348,Z2348⟩,⟨Z3194,(R Z7395 u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z331 79),Z4504,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u96 (R u94 Z1530 94) 96),Z5803,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u113 Z2533 113),(R (R Z7018 u40 40) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3489,(R Z7654 u92 92),Z3489,Z3489⟩⟩,⟨⟨Z618,(R Z4859 u100 100),Z618,Z618⟩,⟨Z1899,(R Z6344 u118 118),Z1899,Z1899⟩,⟨(R u113 Z2739 113),(R (R Z7154 u40 40) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3715,Z7816,Z3715,Z3715⟩⟩,⟨⟨Z940,(R Z5227 u84 84),Z940,Z940⟩,⟨(R u42 Z2148 42),Z6738,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨Z2987,(R (R (R Z7258 u40 40) u82 82) u104 104),Z2987,Z2987⟩,Z3915⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4354,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1296,Z5556,Z1296,Z1296⟩,⟨Z2364,(R Z6908 u82 82),Z2364,Z2364⟩,⟨(R u63 Z3238 63),Z7458,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u88 Z382 88),Z4616,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5980,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2549 49),(R Z7038 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3542,(R Z7678 u92 92),Z3542,Z3542⟩⟩,⟨⟨(R Z692 u30 30),(R Z5069 u84 84),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1934,(R Z6480 u92 92),Z1934,Z1934⟩,⟨(R u63 Z2811 63),Z7171,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3761,(R (R (R Z7832 u40 40) u104 104) u118 118),Z3761,Z3761⟩⟩,⟨⟨Z986,(R Z5249 u84 84),Z986,Z986⟩,⟨Z2214,Z6764,Z2214,Z2214⟩,⟨Z3042,(R Z7280 u82 82),Z3042,Z3042⟩,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4184,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R u22 Z1098 22) u24 24) u30 30),(R Z5289 u84 84),(R (R (R u22 Z1098 22) u24 24) u30 30),(R (R (R u22 Z1098 22) u24 24) u30 30)⟩,⟨(R u42 Z2254 42),(R Z6823 u92 92),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3094,Z7327,Z3094,Z3094⟩⟩,⟨⟨(R u65 Z239 65),Z4407,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1382,Z5586,Z1382,Z1382⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6940,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3325,(R Z7575 u92 92),Z3325,Z3325⟩⟩,⟨⟨(R Z480 u12 12),Z4724,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1791,(R Z6096 u118 118),Z1791,Z1791⟩,⟨(R u113 Z2635 113),(R Z7095 u92 92),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3613,(R (R (R Z7752 u40 40) u104 104) u118 118),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z738 15),(R Z5148 u100 100),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z2016,(R (R Z6631 u40 40) u104 104),Z2016,Z2016⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7201 u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4224 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1171,(R Z5421 u100 100),Z1171,Z1171⟩,⟨Z2329,(R (R Z6865 u40 40) u104 104),Z2329,Z2329⟩,⟨(R u63 Z3140 63),(R (R Z7363 u40 40) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z295,Z4456,Z295,Z295⟩,⟨(R Z1471 u30 30),(R Z5767 u100 100),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z6997,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3420,Z7626,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z555 79),(R Z4782 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1834,(R (R (R Z6207 u40 40) u82 82) u104 104),Z1834,Z1834⟩,⟨Z2684,(R Z7117 u92 92),Z2684,Z2684⟩,⟨Z3677,(R (R Z7777 u40 40) u104 104),Z3677,Z3677⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5189,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2135,Z6672,Z2135,Z2135⟩,⟨(R u113 Z2956 113),(R (R Z7235 u82 82) u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4320,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1262,(R Z5542 u100 100),Z1262,Z1262⟩,⟨Z2352,Z6886,Z2352,Z2352⟩,⟨(R Z3201 u30 30),(R Z7424 u92 92),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4560 u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u96 (R u94 Z1538 94) 96),Z5812,(R u96 (R u94 Z1538 94) 96),(R u96 (R u94 Z1538 94) 96)⟩,⟨(R u113 Z2537 113),Z7023,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3496,(R (R Z7665 u92 92) u118 118),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z634 15),Z4874,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1912,Z6420,Z1912,Z1912⟩,⟨(R Z2750 u118 118),Z7158,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3721,(R (R Z7820 u40 40) u104 104),Z3721,Z3721⟩⟩,⟨⟨(R Z965 u84 84),(R Z5232 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u42 Z2152 42),(R Z6749 u82 82),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨Z3004,(R (R Z7263 u82 82) u118 118),Z3004,Z3004⟩,Z3990⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4362,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1303,Z5562,Z1303,Z1303⟩,⟨Z2368,(R Z6912 u82 82),Z2368,Z2368⟩,⟨(R u127 Z3254 127),(R (R Z7469 u40 40) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z406,Z4636,Z406,Z406⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5996,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2570 113),(R Z7044 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3559,(R (R Z7683 u92 92) u118 118),Z3559,Z3559⟩⟩,⟨⟨(R Z696 u30 30),Z5088,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1944,Z6540,Z1944,Z1944⟩,⟨(R u127 Z2834 127),(R (R Z7176 u82 82) u92 92),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3765,(R Z7838 u118 118),Z3765,Z3765⟩⟩,⟨⟨(R u22 Z1025 22),(R Z5257 u84 84),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2223,Z6776,Z2223,Z2223⟩,⟨(R u127 Z3051 127),(R Z7284 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4122 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4136,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1065,(R (R Z5273 u84 84) u100 100),Z1065,Z1065⟩,⟨Z2238,Z6784,Z2238,Z2238⟩,⟨(R u127 Z3063 127),(R Z7289 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z200 1),Z4372,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u94 Z1321 94),Z5575,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2383,Z6917,Z2383,Z2383⟩,⟨(R u63 Z3265 63),Z7475,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4680,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1760 u100 100) u106 106),Z6011,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u49 Z2597 49),(R Z7050 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3577,Z7733,Z3577,Z3577⟩⟩,⟨⟨(R u94 Z707 94),Z5106,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1968,Z6552,Z1968,Z1968⟩,⟨(R u127 Z2847 127),(R Z7184 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3774,(R Z7844 u118 118),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4200 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1151 u24 24),(R Z5302 u84 84),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u76 Z2287 76),(R Z6828 u92 92),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3100,(R (R (R Z7336 u40 40) u92 92) u104 104),Z3100,Z3100⟩⟩,⟨⟨Z262,Z4418,Z262,Z262⟩,⟨(R (R Z1392 u92 92) u95 95),(R Z5663 u100 100),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6964 u40 40) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3352,(R (R Z7612 u40 40) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z499 76),(R Z4758 u100 100),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R Z1814 u100 100),Z6132,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2660,Z7102,Z2660,Z2660⟩,⟨Z3641,(R Z7757 u118 118),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z751 79),Z5157,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2029,(R (R Z6640 u40 40) u104 104),Z2029,Z2029⟩,⟨(R u49 Z2921 49),(R (R (R Z7220 u40 40) u82 82) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4238 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1218 88),(R Z5472 u100 100),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2340,Z6871,Z2340,Z2340⟩,⟨(R u127 Z3162 127),(R (R Z7380 u40 40) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z300,(R Z4476 u100 100),Z300,Z300⟩,⟨(R u94 Z1482 94),(R Z5779 u100 100),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2526 113),Z7004,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3458,(R Z7646 u92 92),Z3458,Z3458⟩⟩,⟨⟨(R u76 Z600 76),Z4817,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1873,(R Z6232 u82 82),Z1873,Z1873⟩,⟨(R (R Z2698 u84 84) u100 100),Z7134,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3684,(R Z7794 u118 118),Z3684,Z3684⟩⟩,⟨⟨(R u22 Z877 22),(R Z5213 u84 84),(R u22 Z877 22),(R u22 Z877 22)⟩,⟨(R u42 Z2141 42),(R (R Z6724 u40 40) u104 104),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u42 Z2968 42),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u42 Z2968 42),(R u42 Z2968 42)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4336,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1285,(R Z5548 u100 100),Z1285,Z1285⟩,⟨Z2357,(R Z6899 u118 118),Z2357,Z2357⟩,⟨(R u94 Z3213 94),(R (R Z7432 u92 92) u118 118),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z353,(R Z4584 u100 100),Z353,Z353⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5862,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2542 49),Z7030,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3515,(R (R (R (R Z7671 u40 40) u92 92) u104 104) u118 118),Z3515,Z3515⟩⟩,⟨⟨(R u79 Z656 79),(R Z5059 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1923,Z6448,Z1923,Z1923⟩,⟨Z2767,Z7163,Z2767,Z2767⟩,⟨Z3738,(R (R (R Z7825 u40 40) u104 104) u118 118),Z3738,Z3738⟩⟩,⟨⟨Z973,(R Z5239 u84 84),Z973,Z973⟩,⟨(R u42 Z2157 42),(R (R (R Z6757 u40 40) u82 82) u104 104),(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R Z3015 u106 106),(R (R (R Z7273 u40 40) u82 82) u104 104),(R Z3015 u106 106),(R Z3015 u106 106)⟩,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4152 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1074 u86 86),(R Z5277 u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u42 Z2243 42),Z6792,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3079,(R Z7295 u92 92),Z3079,Z3079⟩⟩,⟨⟨(R u65 Z225 65),Z4390,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1341,Z5579,Z1341,Z1341⟩,⟨Z2390,Z6929,Z2390,Z2390⟩,⟨(R u63 Z3270 63),Z7485,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4696,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1765,Z6044,Z1765,Z1765⟩,⟨(R u113 Z2621 113),(R (R Z7061 u40 40) u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3585,Z7742,Z3585,Z3585⟩⟩,⟨⟨(R u94 Z717 94),Z5112,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R Z6576 u40 40) u104 104),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2855,(R (R Z7190 u82 82) u92 92),Z2855,Z2855⟩,⟨Z3800,(R Z7849 u118 118),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z35,(R Z4208 u84 84),Z35,Z35⟩,⟨(R u88 Z1158 88),(R Z5306 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2302,(R Z6846 u118 118),Z2302,Z2302⟩,⟨(R (R Z3120 u92 92) u128 128),(R (R Z7341 u92 92) u118 118),(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨Z277,Z4424,Z277,Z277⟩,⟨Z1409,(R Z5755 u100 100),Z1409,Z1409⟩,⟨(R Z2475 u40 40),(R Z6979 u92 92),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3392,(R (R (R Z7616 u40 40) u104 104) u118 118),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z531 15),(R Z4770 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1821,Z6148,Z1821,Z1821⟩,⟨Z2667,Z7106,Z2667,Z2667⟩,⟨Z3649,Z7762,Z3649,Z3649⟩⟩,⟨⟨(R u15 Z760 15),Z5162,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u42 Z2087 42),(R (R (R Z6647 u40 40) u104 104) u118 118),(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R u113 Z2940 113),(R Z7224 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4246 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1236,Z5520,Z1236,Z1236⟩,⟨Z2344,(R Z6876 u118 118),Z2344,Z2344⟩,⟨(R u127 Z3166 127),Z7389,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4496,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1499 u95 95),(R Z5786 u100 100),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2530 113),(R Z7014 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3465,(R (R Z7650 u92 92) u118 118),Z3465,Z3465⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u92 92),Z4823,(R (R (R u76 Z614 76) u80 80) u92 92),(R (R (R u76 Z614 76) u80 80) u92 92)⟩,⟨Z1893,Z6292,Z1893,Z1893⟩,⟨(R u49 Z2707 49),(R (R Z7145 u40 40) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3708,(R (R Z7802 u40 40) u104 104),Z3708,Z3708⟩⟩,⟨⟨Z922,(R Z5223 u84 84),Z922,Z922⟩,⟨(R u42 Z2145 42),(R Z6731 u82 82),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u42 Z2979 42),(R Z7254 u82 82),(R u42 Z2979 42),(R u42 Z2979 42)⟩,Z3884⟩⟩,⟨⟨⟨Z141,Z4348,Z141,Z141⟩,⟨Z1290,Z5553,Z1290,Z1290⟩,⟨(R u42 Z2361 42),(R Z6904 u82 82),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u63 Z3233 63),Z7450,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4604,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5872,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2546 49),(R Z7034 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3536,(R Z7675 u92 92),Z3536,Z3536⟩⟩,⟨⟨Z669,(R Z5064 u84 84),Z669,Z669⟩,⟨Z1931,(R (R (R Z6468 u40 40) u92 92) u104 104),Z1931,Z1931⟩,⟨Z2774,Z7167,Z2774,Z2774⟩,⟨Z3758,(R (R Z7829 u40 40) u104 104),Z3758,Z3758⟩⟩,⟨⟨Z980,(R Z5245 u84 84),Z980,Z980⟩,⟨Z2191,(R Z6761 u82 82),Z2191,Z2191⟩,⟨(R u63 Z3024 63),(R (R (R Z7277 u40 40) u82 82) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4172,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u22 Z1086 22),(R Z5282 u84 84),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2248,(R Z6819 u92 92),Z2248,Z2248⟩,⟨Z3087,(R Z7320 u92 92),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z233 65),Z4404,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1364,Z5583,Z1364,Z1364⟩,⟨(R Z2397 u106 106),Z6936,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3319,(R Z7572 u92 92),Z3319,Z3319⟩⟩,⟨⟨Z459,Z4712,Z459,Z459⟩,⟨Z1787,(R (R Z6075 u40 40) u104 104),Z1787,Z1787⟩,⟨(R u113 Z2632 113),(R Z7070 u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3594,(R (R Z7749 u40 40) u104 104),Z3594,Z3594⟩⟩,⟨⟨(R u15 Z728 15),Z5123,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1989,(R (R Z6604 u40 40) u104 104),Z1989,Z1989⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7196 u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4216 u84 84) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1165 88),(R Z5310 u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2326,(R (R Z6856 u40 40) u104 104),Z2326,Z2326⟩,⟨(R u63 Z3127 63),Z7356,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z288,Z4448,Z288,Z288⟩,⟨(R Z1468 u30 30),(R Z5759 u100 100),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R Z2479 u40 40),(R (R Z6994 u40 40) u104 104),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3397,Z7620,Z3397,Z3397⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4775 u84 84),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1828,(R (R Z6188 u82 82) u92 92),Z1828,Z1828⟩,⟨Z2672,(R Z7113 u92 92),Z2672,Z2672⟩,⟨Z3665,Z7767,Z3665,Z3665⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5186,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2131 u106 106),(R (R Z6652 u40 40) u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2952 113),(R (R Z7232 u82 82) u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4314,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1248,Z5529,Z1248,Z1248⟩,⟨(R u42 Z2349 42),Z6882,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3198,Z7396,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z334 79),Z4508,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u94 Z1532 94),Z5805,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u113 Z2534 113),(R (R Z7019 u40 40) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3491,(R Z7657 u92 92),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z620 15),(R Z4865 u100 100),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1900,Z6348,Z1900,Z1900⟩,⟨(R u113 Z2743 113),(R (R Z7155 u40 40) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3716,(R Z7817 u118 118),Z3716,Z3716⟩⟩,⟨⟨Z941,(R Z5229 u84 84),Z941,Z941⟩,⟨(R u42 Z2149 42),(R (R Z6741 u40 40) u104 104),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨Z2992,(R Z7260 u82 82),Z2992,Z2992⟩,Z3980⟩⟩,⟨⟨⟨Z164,Z4356,Z164,Z164⟩,⟨Z1297,Z5557,Z1297,Z1297⟩,⟨(R u42 Z2365 42),(R Z6909 u82 82),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R u63 Z3241 63),(R Z7459 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u88 Z385 88),Z4620,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5984 u92 92),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2550 49),(R Z7040 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3543,(R Z7679 u92 92),Z3543,Z3543⟩⟩,⟨⟨Z693,(R Z5070 u84 84),Z693,Z693⟩,⟨Z1941,(R (R Z6488 u92 92) u118 118),Z1941,Z1941⟩,⟨(R u63 Z2814 63),(R Z7172 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3762,Z7833,Z3762,Z3762⟩⟩,⟨⟨Z990,(R Z5254 u84 84),Z990,Z990⟩,⟨Z2217,(R Z6767 u92 92),Z2217,Z2217⟩,⟨(R u127 Z3045 127),(R (R Z7281 u82 82) u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4188,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R u22 Z1100 22) u24 24) u30 30),(R Z5290 u84 84),(R (R (R u22 Z1100 22) u24 24) u30 30),(R (R (R u22 Z1100 22) u24 24) u30 30)⟩,⟨(R u42 Z2256 42),(R Z6824 u92 92),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3095,Z7328,Z3095,Z3095⟩⟩,⟨⟨Z244,Z4408,Z244,Z244⟩,⟨Z1387,(R Z5608 u100 100),Z1387,Z1387⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6941,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3328,(R (R Z7576 u92 92) u118 118),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z486 76),Z4728,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1808,Z6100,Z1808,Z1808⟩,⟨(R u113 Z2636 113),Z7097,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3620,(R (R Z7753 u40 40) u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z741 15),(R Z5153 u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z2024 u104 104),(R (R Z6632 u40 40) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u88 Z2892 88),(R (R Z7215 u82 82) u92 92),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4230 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1174,Z5422,Z1174,Z1174⟩,⟨Z2330,(R (R Z6866 u40 40) u104 104),Z2330,Z2330⟩,⟨(R u127 Z3151 127),Z7367,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z296 u86 86),Z4458,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u94 Z1478 94),(R Z5775 u100 100),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2509 49),Z6998,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3451,Z7627,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z556 79),(R Z4783 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1838,(R (R (R Z6208 u40 40) u82 82) u104 104),Z1838,Z1838⟩,⟨(R Z2694 u100 100),(R (R Z7130 u40 40) u104 104),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3679,(R (R Z7778 u40 40) u104 104),Z3679,Z3679⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5208 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u42 Z2137 42),(R Z6712 u118 118),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u113 Z2958 113),(R (R (R Z7236 u82 82) u92 92) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4322,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1264,(R Z5543 u100 100),Z1264,Z1264⟩,⟨(R u42 Z2353 42),Z6891,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R Z3202 u30 30),(R (R (R Z7427 u40 40) u92 92) u104 104),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4568 u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u96 (R u94 Z1539 94) 96),Z5813,(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨(R u113 Z2538 113),Z7026,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3498,(R (R (R Z7667 u40 40) u92 92) u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z645 79),Z4897,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1918,(R (R Z6423 u40 40) u104 104),Z1918,Z1918⟩,⟨Z2755,Z7159,Z2755,Z2755⟩,⟨Z3722,(R (R (R Z7821 u40 40) u104 104) u118 118),Z3722,Z3722⟩⟩,⟨⟨(R Z966 u84 84),(R Z5233 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u42 Z2153 42),(R (R Z6752 u82 82) u92 92),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z3006,(R Z7264 u82 82),Z3006,Z3006⟩,Z3992⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4364,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1304,Z5563,Z1304,Z1304⟩,⟨Z2376,(R Z6913 u82 82),Z2376,Z2376⟩,⟨(R u127 Z3255 127),(R (R Z7470 u40 40) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4640,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1712,Z6000,Z1712,Z1712⟩,⟨(R u113 Z2575 113),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3561,(R Z7684 u92 92),Z3561,Z3561⟩⟩,⟨⟨(R Z697 u30 30),Z5093,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R Z1950 u40 40),(R (R Z6543 u40 40) u104 104),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u127 Z2837 127),(R Z7178 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3767,Z7839,Z3767,Z3767⟩⟩,⟨⟨(R u22 Z1031 22),(R (R Z5268 u84 84) u100 100),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z2224,(R Z6777 u118 118),Z2224,Z2224⟩,⟨(R u127 Z3056 127),(R (R Z7285 u82 82) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4124 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27995 ok27995)
