import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s11552 : Store4 := (node (node (node (node (node (lf 155659) (lf 16711950489) (lf 131951059927056) (lf 891816087292264508)) (node (lf 10738704538) (lf 1675405039932162100) (lf 14362001448) (lf 10738704538)) (node (lf 16174817425) (lf 17248821441) (lf 131955757547606) (lf 16174817425)) (node (lf 516143) (lf 3424599) (lf 557068) (lf 516143))) (node (node (lf 1140973579) (lf 778331) (lf 10200973336) (lf 7785480260)) (node (lf 1237135) (lf 8255135803) (lf 1135024762163740712) (lf 1237135)) (node (lf 11437512784544503578646) (lf 3293461) (lf 1135030259721961548) (lf 11437512784544503578646)) (node (lf 178125984538690) (lf 3178861) (lf 103361341259796) (lf 178125984538690))) (node (node (lf 3422724115) (lf 66527500754985) (lf 1116978477548240924) (lf 3422724115)) (node (lf 12953329817) (lf 1056887) (lf 16107044916) (lf 12953329817)) (node (lf 136351858475160) (lf 3162411) (lf 4563566600) (lf 136351858475160)) (node (lf 1477237857281671176) (lf 3506553) (lf 91266713419814) (lf 1477237857281671176))) (node (node (lf 101165808427158) (lf 7584210991) (lf 7379517370382741323804) (lf 101165808427158)) (node (lf 10994736881380117200906) (lf 8658067553) (lf 117660629778496) (lf 10994736881380117200906)) (node (lf 68723570860085) (lf 3522881) (lf 7248314376) (lf 68723570860085)) (node (lf 1843415) (lf 12885450816) (lf 846774593728774194) (lf 1843415)))) (node (node (node (lf 4764803079) (lf 53332555817037) (lf 702645107438092312) (lf 103361878491196)) (node (lf 12617777309) (lf 7986896983) (lf 16643981352) (lf 12617777309)) (node (lf 16107700368) (lf 3219847) (lf 138553498501216) (lf 16107700368)) (node (lf 1564847) (lf 3375457) (lf 13556596748) (lf 1564847))) (node (node (lf 11745239183) (lf 1827035) (lf 113259898847256) (lf 108859436630086)) (node (lf 6509830173) (lf 2072701) (lf 1135043453861691432) (lf 6509830173)) (node (lf 101717107859607) (lf 3473689) (lf 778308) (lf 101717107859607)) (node (lf 98531217785703672605851654) (lf 3441009) (lf 7248314388) (lf 98531217785703672605851654))) (node (node (lf 3691192343) (lf 66527500509225) (lf 100066027552796) (lf 3691192343)) (node (lf 352291) (lf 115457138689183988937637950) (lf 109963377180726) (lf 352291)) (node (lf 94905178124558541550665754) (lf 3506479) (lf 11140382728) (lf 94905178124558541550665754)) (node (lf 42336231399437) (lf 3375485) (lf 103365502009386) (lf 42336231399437))) (node (node (lf 12550643867) (lf 16175194287) (lf 981870486714155036) (lf 12550643867)) (node (lf 1433647) (lf 8657969249) (lf 138551351017536) (lf 1433647)) (node (lf 68723839311901) (lf 3227973) (lf 108859436351496) (lf 68723839311901)) (node (lf 15101255833) (lf 85771570872336) (lf 11946229810) (lf 15101255833)))) (node (node (node (lf 40134926016521) (lf 51133398229021) (lf 83566373699608) (lf 108859436351556)) (node (lf 188431) (lf 2039929) (lf 900825483422728232) (lf 188431)) (node (lf 12483739827) (lf 3293449) (lf 900822184887795764) (lf 12483739827)) (node (lf 12953559225) (lf 3490145) (lf 950284) (lf 12953559225))) (node (node (lf 18143082815497) (lf 12987084341976450695200) (lf 138548666662936) (lf 950380)) (node (lf 4362346513) (lf 68727329235005) (lf 11677564974) (lf 4362346513)) (node (lf 9076653869361651826838) (lf 3440927) (lf 884831) (lf 9076653869361651826838)) (node (lf 14362935495) (lf 3539313) (lf 884756) (lf 14362935495))) (node (node (lf 12282175639) (lf 7181262891) (lf 113260167282716) (lf 12282175639)) (node (lf 88859811084653856798556166) (lf 2105567) (lf 136351656640566) (lf 88859811084653856798556166)) (node (lf 102816351084699) (lf 3424567) (lf 93465468026888) (lf 102816351084699)) (node (lf 59929625468941) (lf 3539325) (lf 93465736675370) (lf 59929625468941))) (node (node (lf 18143888187405) (lf 1657386792662171752) (lf 11677319208) (lf 18143888187405)) (node (lf 11745452175) (lf 17249050865) (lf 131954818023496) (lf 11745452175)) (node (lf 139100906021021) (lf 3293511) (lf 7248609288) (lf 139100906021021)) (node (lf 1843401) (lf 1134986279256391696) (lf 1507396) (lf 1843401)))) (node (node (node (lf 5033271307) (lf 68725987057693) (lf 981868287690604568) (lf 884804)) (node (lf 1319055) (lf 1693423836756607080) (lf 1135012667535654952) (lf 1319055)) (node (lf 64325524299827) (lf 3457297) (lf 9150485886046581620800) (lf 64325524299827)) (node (lf 565315) (lf 3309923) (lf 11945787412) (lf 565315))) (node (node (lf 1224996691971768328) (lf 942187) (lf 900805692213231644) (lf 1224996691971768328)) (node (lf 10805813393) (lf 140754468946108) (lf 13422362676) (lf 10805813393)) (node (lf 136901614297241) (lf 3211559) (lf 108856348868616) (lf 136901614297241)) (node (lf 40136939708425) (lf 3252619) (lf 12349390886) (lf 40136939708425))) (node (node (lf 1261025489527685140) (lf 1639378441600868428) (lf 136349911810076) (lf 1261025489527685140)) (node (lf 57727112241161) (lf 2023663) (lf 138550948364346) (lf 57727112241161)) (node (lf 1548349) (lf 3375425) (lf 12616957960) (lf 1548349)) (node (lf 1071978770998018190) (lf 10469269532) (lf 11409457194) (lf 1071978770998018190))) (node (node (lf 51131384569869) (lf 17181843694) (lf 12885426216) (lf 51131384569869)) (node (lf 8781505959233624260750) (lf 17249018081) (lf 16643981388) (lf 8781505959233624260750)) (node (lf 138551351550108) (lf 3457359) (lf 11945787404) (lf 138551351550108)) (node (lf 1646745) (lf 105562780467216) (lf 891816085010546748) (lf 1646745))))) (node (node (node (node (lf 9518817198302440800262) (lf 16711753881) (lf 136349106503696) (lf 12617220156)) (node (lf 103364831715482) (lf 1675407238955417652) (lf 14630469672) (lf 103364831715482)) (node (lf 12886327440) (lf 3162371) (lf 131956025983066) (lf 12886327440)) (node (lf 1581247) (lf 3490135) (lf 6979878924) (lf 1581247))) (node (node (lf 3154255887) (lf 778327) (lf 105563317338136) (lf 7785513028)) (node (lf 8191210140627507527822) (lf 16980599003) (lf 1080983764853276712) (lf 8191210140627507527822)) (node (lf 11437512784544503480342) (lf 3326229) (lf 778252) (lf 11437512784544503480342)) (node (lf 1630279) (lf 3244397) (lf 108856349327380) (lf 1630279))) (node (node (lf 29139004497941) (lf 66528037642313) (lf 1134992876326158364) (lf 29139004497941)) (node (lf 15100813457) (lf 1056879) (lf 16643981364) (lf 15100813457)) (node (lf 136352328261784) (lf 3195179) (lf 108856348934152) (lf 136352328261784)) (node (lf 1646790) (lf 3539321) (lf 11140956198) (lf 1646790))) (node (node (lf 3959660571) (lf 7449960495) (lf 7379535384781250838556) (lf 3959660571)) (node (lf 90068884532267569981440010) (lf 8658034801) (lf 123158187999296) (lf 90068884532267569981440010)) (node (lf 68723570860061) (lf 3547567) (lf 7785185288) (lf 68723570860061)) (node (lf 1761481) (lf 83572547584016) (lf 11945934898) (lf 1761481)))) (node (node (node (lf 22541666164743) (lf 68725987057755) (lf 85772107743256) (lf 103361878523964)) (node (lf 270359) (lf 7986667575) (lf 16912449576) (lf 270359)) (node (lf 32439284441139) (lf 3285391) (lf 136355548954736) (lf 32439284441139)) (node (lf 1441187619047702560) (lf 3408225) (lf 753676) (lf 1441187619047702560))) (node (node (lf 13892722831) (lf 1827023) (lf 123155503644696) (lf 13556875338)) (node (lf 2214797329) (lf 68727732084797) (lf 100067235512366) (lf 2214797329)) (node (lf 135802102669479) (lf 3490073) (lf 778332) (lf 135802102669479)) (node (lf 118211393167559) (lf 3457393) (lf 108858631045140) (lf 118211393167559))) (node (node (lf 5838675991) (lf 13282160193960348811304) (lf 102265050841116) (lf 5838675991)) (node (lf 417827) (lf 2105595) (lf 12214435894) (lf 417827)) (node (lf 94905178124558541550600218) (lf 3162419) (lf 93463052107784) (lf 94905178124558541550600218)) (node (lf 59928551710733) (lf 3391869) (lf 891806189405896746) (lf 59928551710733))) (node (node (lf 14698127515) (lf 16040714415) (lf 1008892084881031196) (lf 14698127515)) (node (lf 11142328850567594852366) (lf 8657969217) (lf 13422395464) (lf 11142328850567594852366)) (node (lf 68723570810909) (lf 3260741) (lf 851976) (lf 68723570810909)) (node (lf 16711868617) (lf 7379400270195359711248) (lf 11946262578) (lf 16711868617)))) (node (node (node (lf 40134926082057) (lf 68725718605853) (lf 900803493189976088) (lf 13556596804)) (node (lf 86441664369572614215221262) (lf 1693423836756623476) (lf 981890277923356712) (lf 86441664369572614215221262)) (node (lf 1491123) (lf 3195149) (lf 1135017065582231604) (lf 1491123)) (node (lf 12953526433) (lf 3514795) (lf 801731996492808212) (lf 12953526433))) (node (node (lf 1224988445433233416) (lf 12987084341976450695200) (lf 900803493190074392) (lf 1224988445433233416)) (node (lf 6509830161) (lf 114852675792889672658288700) (lf 123156980039726) (lf 6509830161)) (node (lf 9076653868811560468630) (lf 3490079) (lf 1826924) (lf 9076653868811560468630)) (node (lf 14362984647) (lf 3178869) (lf 950292) (lf 14362984647))) (node (node (lf 14429905047) (lf 68727060930637) (lf 117658213859356) (lf 14429905047)) (node (lf 88859811120682653817520134) (lf 2056439) (lf 105565599039546) (lf 88859811120682653817520134)) (node (lf 7010609527555859234970) (lf 3359035) (lf 1507336) (lf 7010609527555859234970)) (node (lf 1695823) (lf 3359103) (lf 891806191687614506) (lf 1695823))) (node (node (lf 33537050976269) (lf 1657395039200723052) (lf 426024) (lf 33537050976269)) (node (lf 16040452267) (lf 17249050849) (lf 136352864600136) (lf 16040452267)) (node (lf 139101174472861) (lf 3424585) (lf 7785480200) (lf 139101174472861)) (node (lf 2040033) (lf 9664102416) (lf 1507432) (lf 2040033)))) (node (node (node (lf 2885902347) (lf 68725718491165) (lf 1080947480969150488) (lf 950340)) (node (lf 1826977) (lf 16712130745) (lf 963880277192015912) (lf 1826977)) (node (lf 64324987412501) (lf 3490065) (lf 9150666030031676768320) (lf 64324987412501)) (node (lf 581699) (lf 3178857) (lf 97863514603540) (lf 581699))) (node (node (lf 10738606222) (lf 13060808272824844697634) (lf 963856087935942684) (lf 10738606222)) (node (lf 12953329821) (lf 140754468946108) (lf 14362001460) (lf 12953329821)) (node (lf 136902151184537) (lf 3227943) (lf 98312) (lf 136902151184537)) (node (lf 57729259986953) (lf 3375481) (lf 103365233573926) (lf 57729259986953))) (node (node (lf 1261025489527685128) (lf 1957999) (lf 138548935098396) (lf 1261025489527685128)) (node (lf 1333122667058085896) (lf 9445859000902036996286) (lf 109964048269376) (lf 1333122667058085896)) (node (lf 35738222026805) (lf 3440961) (lf 103361072824328) (lf 35738222026805)) (node (lf 1786070) (lf 10469531676) (lf 12349489202) (lf 1786070))) (node (node (lf 85837127663781805736280084) (lf 7852679219) (lf 13422362664) (lf 85837127663781805736280084)) (node (lf 12953444497) (lf 17249018049) (lf 123159127523406) (lf 12953444497)) (node (lf 532543) (lf 3490127) (lf 1507340) (lf 532543)) (node (lf 2039961) (lf 109960827043856) (lf 12617023548) (lf 2039961))))) (node (node (node (node (lf 1006706695) (lf 1117015867253129368) (lf 138548129792016) (lf 12617318460)) (node (lf 103364831715482) (lf 8121147479) (lf 15033172008) (lf 103364831715482)) (node (lf 16107700398) (lf 3187075) (lf 131956428636256) (lf 16107700398)) (node (lf 1564859) (lf 3244381) (lf 7248314380) (lf 1564859))) (node (node (lf 5301739535) (lf 778319) (lf 109961363914776) (lf 13288407110)) (node (lf 2214830105) (lf 16980598971) (lf 1135030259721961512) (lf 2214830105)) (node (lf 101717107957927) (lf 3375385) (lf 1826828) (lf 101717107957927)) (node (lf 47834058006599) (lf 3342701) (lf 557076) (lf 47834058006599))) (node (node (lf 1243022086067363858) (lf 66528037642281) (lf 95667980976156) (lf 1243022086067363858)) (node (lf 15101075617) (lf 1007735) (lf 16912449588) (lf 15101075617)) (node (lf 1531963) (lf 3244331) (lf 163848) (lf 1531963)) (node (lf 1687755) (lf 3187075) (lf 11141021734) (lf 1687755))) (node (node (lf 3959644179) (lf 7449731119) (lf 8265042150715703230492) (lf 3959644179)) (node (lf 1425579) (lf 8658034785) (lf 131954281152576) (lf 1425579)) (node (lf 35738221977629) (lf 3178821) (lf 13288128520) (lf 35738221977629)) (node (lf 2040023) (lf 684626311687372816) (lf 97863783186482) (lf 2040023)))) (node (node (node (lf 22541666230281) (lf 53332555816989) (lf 7379400274593406222360) (lf 13288128580)) (node (lf 270351) (lf 16712130743) (lf 1135002771930857512) (lf 270351)) (node (lf 92487031301390908245950482) (lf 3350935) (lf 138554572243056) (lf 92487031301390908245950482)) (node (lf 11806492703664705601568) (lf 3440993) (lf 851980) (lf 11806492703664705601568))) (node (node (lf 13892968591) (lf 1843297) (lf 131951596797976) (lf 884840)) (node (lf 4362346521) (lf 68727329366109) (lf 105564793733166) (lf 4362346521)) (node (lf 9076653869361651925158) (lf 3391773) (lf 1826908) (lf 9076653869361651925158)) (node (lf 117661570236615) (lf 3482023) (lf 753684) (lf 117661570236615))) (node (node (lf 3691175955) (lf 13282196222757367775272) (lf 105563585773596) (lf 3691175955)) (node (lf 1368103) (lf 2105591) (lf 123157516910646) (lf 1368103)) (node (lf 103916399648939) (lf 3227955) (lf 891806189405683720) (lf 103916399648939)) (node (lf 51132458639373) (lf 3416479) (lf 11409063978) (lf 51132458639373))) (node (node (lf 14698373275) (lf 1974385) (lf 1134992876326453276) (lf 14698373275)) (node (lf 11142328850567594819598) (lf 8657838145) (lf 113263120072776) (lf 11142328850567594819598)) (node (lf 106115557187741) (lf 3293509) (lf 884744) (lf 106115557187741)) (node (lf 14430052505) (lf 9664004112) (lf 11946328114) (lf 14430052505)))) (node (node (node (lf 9740205152083120300038) (lf 68725987057741) (lf 83567984312344) (lf 111057922768964)) (node (lf 1319067) (lf 1693419988264583272) (lf 1080969471201902632) (lf 1319067)) (node (lf 1523891) (lf 3326221) (lf 9298059835337991585850) (lf 1523891)) (node (lf 17248559289) (lf 3539297) (lf 846767993437601812) (lf 17248559289))) (node (node (lf 1224996691971784716) (lf 1585337444088922144) (lf 10469310492) (lf 1224996691971784716)) (node (lf 6510092321) (lf 114852675792889672121417788) (lf 12482723892) (lf 6510092321)) (node (lf 106115288719513) (lf 3522847) (lf 950367) (lf 106115288719513)) (node (lf 1646665) (lf 3277173) (lf 93469628776486) (lf 1646665))) (node (node (lf 1253401) (lf 1639371844329750604) (lf 123155772080156) (lf 1253401)) (node (lf 1425575) (lf 2056431) (lf 109963645616186) (lf 1425575)) (node (lf 9224227824150619963546) (lf 3440955) (lf 103358656905224) (lf 9224227824150619963546)) (node (lf 12322920488879339945998) (lf 3383707) (lf 11409358890) (lf 12322920488879339945998))) (node (node (lf 51129237020685) (lf 1657395039200723048) (lf 12214255656) (lf 51129237020685)) (node (lf 11745419407) (lf 17249050817) (lf 138551887888456) (lf 11745419407)) (node (lf 105565801365660) (lf 3359055) (lf 163852) (lf 105565801365660)) (node (lf 1843353) (lf 100065222246416) (lf 1507436) (lf 1843353)))) (node (node (node (lf 42333143965709) (lf 12839492374438441861196) (lf 1116976278524985368) (lf 7248511044)) (node (lf 1269903) (lf 140754200477880) (lf 1135017065582231592) (lf 1269903)) (node (lf 64325524299797) (lf 3522833) (lf 1008926169741606988) (lf 64325524299797)) (node (lf 1459208065542299714) (lf 3211625) (lf 1507348) (lf 1459208065542299714))) (node (node (lf 1543675923) (lf 7047274567) (lf 1008892084880736284) (lf 1543675923)) (node (lf 15100813469) (lf 16980590780) (lf 14630469684) (lf 15100813469)) (node (lf 105565532897432) (lf 3326247) (lf 6979420168) (lf 105565532897432)) (node (lf 57729259970569) (lf 3424633) (lf 846767997195878438) (lf 57729259970569))) (node (node (lf 1261025489527668744) (lf 7584211051) (lf 900805692213329948) (lf 1261025489527668744)) (node (lf 162734700568584) (lf 8658067577) (lf 12885524544) (lf 162734700568584)) (node (lf 35738222026781) (lf 3473729) (lf 108856349327368) (lf 35738222026781)) (node (lf 1540295950055694358) (lf 4496719912) (lf 103366038880306) (lf 1540295950055694358))) (node (node (lf 85837127663781805736280076) (lf 68727597867123) (lf 622632) (lf 85837127663781805736280076)) (node (lf 16174817455) (lf 17248952545) (lf 136353267253326) (lf 16174817455)) (node (lf 516155) (lf 3539279) (lf 12616957964) (lf 516155)) (node (lf 16711950537) (lf 117657408552976) (lf 103361072889916) (lf 16711950537))))) (node (node (node (node (lf 2617319431) (lf 16846119067) (lf 900799095143563280) (lf 12617416764)) (node (lf 12617752730) (lf 8121147447) (lf 16107044904) (lf 12617752730)) (node (lf 16107552912) (lf 3195139) (lf 136354475212896) (lf 16107552912)) (node (lf 1564855) (lf 3318163) (lf 108858631045132) (lf 1564855))) (node (node (lf 5301985295) (lf 1843423) (lf 10201169944) (lf 108858899759174)) (node (lf 2214830097) (lf 16846119099) (lf 1135039055815114792) (lf 2214830097)) (node (lf 101717107957911) (lf 3424537) (lf 1507423) (lf 101717107957911)) (node (lf 56630687899719) (lf 3285391) (lf 6979878932) (lf 56630687899719))) (node (node (lf 1243022086335799314) (lf 62129453998121) (lf 10469408796) (lf 1243022086335799314)) (node (lf 319523) (lf 974959) (lf 105565330604086) (lf 319523)) (node (lf 33539064487979) (lf 3359023) (lf 6979485704) (lf 33539064487979)) (node (lf 59928551710789) (lf 3219847) (lf 12349423658) (lf 59928551710789))) (node (node (lf 6107389979) (lf 16175194319) (lf 9298059818845317169180) (lf 6107389979)) (node (lf 1523883) (lf 8658034753) (lf 136352327729216) (lf 1523883)) (node (lf 68723839311925) (lf 3195205) (lf 108858899480584) (lf 68723839311925)) (node (lf 1761433) (lf 702640709391581200) (lf 11946131506) (lf 1761433)))) (node (node (node (lf 40133852274697) (lf 68725718605901) (lf 10200875032) (lf 108858899480644)) (node (lf 221207) (lf 16577650871) (lf 109955995041832) (lf 221207)) (node (lf 92487031319405306755432466) (lf 3211529) (lf 138555109113976) (lf 92487031319405306755432466)) (node (lf 1441222253865320480) (lf 3473761) (lf 884748) (lf 1441222253865320480))) (node (node (lf 1187857) (lf 1585320401457348640) (lf 136349643374616) (lf 950376)) (node (lf 6509830169) (lf 68727329366077) (lf 109962840309806) (lf 6509830169)) (node (lf 9076653869361651925142) (lf 3522845) (lf 884799) (lf 9076653869361651925142)) (node (lf 13826064583) (lf 3506545) (lf 851988) (lf 13826064583))) (node (node (lf 5838921751) (lf 7315742763) (lf 109961632350236) (lf 5838921751)) (node (lf 30239724216359) (lf 2105583) (lf 131953610063926) (lf 30239724216359)) (node (lf 138001394393259) (lf 3359031) (lf 11408850952) (lf 138001394393259)) (node (lf 59928551661581) (lf 3506557) (lf 93465468239914) (lf 59928551661581))) (node (node (lf 1286173) (lf 13577380161132323242088) (lf 9150666010240467468316) (lf 1286173)) (node (lf 11745452199) (lf 17249050873) (lf 123158724870216) (lf 11745452199)) (node (lf 139101174472891) (lf 3342661) (lf 950280) (lf 139101174472891)) (node (lf 16711868569) (lf 79168327188496) (lf 12617973820) (lf 16711868569)))) (node (node (node (lf 2885787659) (lf 53332555702301) (lf 963853888912687128) (lf 852036)) (node (lf 1319063) (lf 1693423836756623464) (lf 1116998268757737512) (lf 1319063)) (node (lf 33538661834773) (lf 3440913) (lf 8855337980866691924032) (lf 33538661834773)) (node (lf 9445602264933595545760) (lf 3162467) (lf 11408850964) (lf 9445602264933595545760))) (node (node (lf 1224996691971784712) (lf 140752589668512) (lf 864776894657396764) (lf 1224996691971784712)) (node (lf 10805813401) (lf 17181942010) (lf 12885426228) (lf 10805813401)) (node (lf 136902151184567) (lf 3162407) (lf 4563501064) (lf 136902151184567)) (node (lf 57729259987013) (lf 3309941) (lf 6936777503711955402790) (lf 57729259987013))) (node (node (lf 13745439023113) (lf 1639378441399517260) (lf 131951865233436) (lf 13745439023113)) (node (lf 1491111) (lf 2056415) (lf 131953878499386) (lf 1491111)) (node (lf 9224227823600260169882) (lf 3350935) (lf 891816085010481160) (lf 9224227823600260169882)) (node (lf 12322920488879339913230) (lf 3506559) (lf 11409391658) (lf 12322920488879339913230))) (node (node (lf 51131384569877) (lf 1657395039200706664) (lf 12482723880) (lf 51131384569877)) (node (lf 16040452263) (lf 17249018097) (lf 16107044940) (lf 16040452263)) (node (lf 138551351550138) (lf 3440975) (lf 11140382732) (lf 138551351550138)) (node (lf 2040009) (lf 102264245534736) (lf 12348981352) (lf 2040009)))) (node (node (node (lf 1207006483456303114) (lf 794719) (lf 1134990677302902808) (lf 7248609348)) (node (lf 1826971) (lf 8389615675) (lf 1080981565829988392) (lf 1826971)) (node (lf 1499191) (lf 3178773) (lf 1135026961187029068) (lf 1499191)) (node (lf 178125716103234) (lf 3309929) (lf 12616957972) (lf 178125716103234))) (node (node (lf 1812111379) (lf 7047274535) (lf 1080949679992406044) (lf 1812111379)) (node (lf 10805780625) (lf 17181941948) (lf 15033172020) (lf 10805780625)) (node (lf 136352328261814) (lf 3424553) (lf 97859890479112) (lf 136352328261814)) (node (lf 1477237857281687560) (lf 3449251) (lf 11140628518) (lf 1477237857281687560))) (node (node (lf 12416458905) (lf 7584211023) (lf 85767007666204) (lf 12416458905)) (node (lf 10994736874783047434250) (lf 8658067569) (lf 113262583201856) (lf 10994736874783047434250)) (node (lf 33539064504349) (lf 3506497) (lf 557064) (lf 33539064504349)) (node (lf 12618104422856248573974) (lf 12885426211) (lf 846774593460338738) (lf 12618104422856248573974))) (node (node (lf 103364831715482) (lf 68727597867061) (lf 13825065000) (lf 103364831715482)) (node (lf 16174669969) (lf 17248952513) (lf 123159664394326) (lf 16174669969)) (node (lf 516151) (lf 3359063) (lf 108856349327372) (lf 516151)) (node (lf 15101141145) (lf 123154966773776) (lf 103361341325372) (lf 15101141145))))))
set_option maxRecDepth 524288 in
private def p11552 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xac1c9415782ee05e403481568c4b005c12780de82430a1c090460d802619b22aec55d0c1a18940dd86168c1b1a3c2af455d8c1a1a3c2ae460d8c1a18960de81b90c491a3e2b581b70ac91a36012825f03ad1a2e16782d5056d065e05d8196821b09ec086468986fe0eea0b8c17105710c5618a801e8d0f06f40ce4685847e001c06c80d08d070c540ce46818322042233fc025077d19f6172823106d70ef414b430b86160daa289c14d02ed0eb60e6863a86430c84141436f832205e219ac3ad04e90c8e13d8041033e0d941b7836b06960c8c19a42a7850a012c173812306b60c9c1c0839f00b6077c0dd829680db0a9c03681548657085414983bd046109de195824a812b025413b434d81960d34289467b85b209e233cc12501ad0ce611f8666847b08f40dd824c80070ce40014335866a032c1e381630505000600080ca87870d841e1430d861a0dba33bc63b0746095233ac0150622092a1b8c23d04950c3e0cf830f002908ee1b8823a8ce70cdc02c4641802e007a289c24f0c8114461a7835888bb117428981630a210ad614f82b483ab02cc01281d5046918f631e81228cc302cc3304671816608d2337c04b050a07721aac35106a901f60b1807c84df0a5c163826e821f0124143810e8953090c25443b1848a0ec2336c0af00b519ae1428292837f091c0df466985ca19560578654830b061403480a2851709ac01681d8809f013c14543d3816a0f4a1dfc0b3077e00da333c00701a50de6007805a83ab07541bc838e80cf042c033432f812200da145c28b024101f6031829f065e01f2332c33f01b50c5618a836e86570c241b341a98656048a062c0c5035105ee176817a8cb302f432c46638156003401b4661804a00d20a5c06302c6052a32fc06b01090e9e1238011074d1946328803680bb08d41db805c8cbb0b3416982ba874b0c541d2465b871e0e1c18c8389065a008c130863f044a036401b414b853e052a32cc2fd046d0ed617983b48caf003c01b431386120c4a32ac235076e016a329c2f3079519461938316878b003c1e2464f831a0cae195805a8c9b009c0eb43d18516013c0ef432f856a0cbc1e8464b85fa0f2a324c26904f10b0e008803684ef027401d4273877209ca138c277058609c231ec31b06bd185605a83d785da06341eac35f054208d21e9c2ed03190f3618c80368797030c11b43c580720efe18c838f04690ee61d68234876b02f411b432b86560d7a1d8c25f04e90eb615083ae87330e6401b43ab84ca03b21d3c03704ea0e6618e83b08727099c0ec437b83f2050a1b1c26704f10c06012803682f705ec31e41a1839e0682112c1810c2906a61138300831f0bbc15c412382f6063a070c0c901c1038e06480e281bf032406f410f82fe048a069c0c701a5034606380d081db060407640cb8196043a0c5c17b031506760cc819c8337066c0d441d5844a0752183c363060d0d861b18360863b0d8c18e40938726024a1abc39306f50c6e1c9831a86570e4c195431586ae0c521c3c3ad07550de61d6837887030efc1c04373877e0dca1c2c3cd07950cc61ea833086ff0f541bf437587aa0dd21a9c3d506a50d3e1ea834e866b0e9c1da433387720e12111c3c504450b261eb82c886630f4c164423b873208ea049c33301250c1e19a809286070cc40494003860e000a111c303000505260be8148829705f40a541dd844607720efc22303bd075e11281d68463087c118422f843e08ba119c183070d08ae059823281130bb4044406782fa019a07cc18901f1076611581d8825b061c0964131830e04c2099c1870265055e0c2815682a706140a941978306065a11bc227046d04be0c3812e863f01040868047863e011a323c059076f0e34193c3bf064d0cfe1df833e87070e4c1c14351877e0d42140c281033e0db61b683b6808b0104022432186420eda0cfc199033d0cbe1b1832e872302d41c84645817e018211ac21f04690ef61c6839f877e0ef2022c199008a163c0cf4391843e0bb4118839103190436065810c870f0bd40cb4311873e0e1c1884615804603b20aac18502a90ace16e827f0565094612782510c291906064801701c118ae0de819e860b073c12781990192005c182436d870e0db2190c3870641184e0cc81cd00ea06841e3858f86de0c8e1ab832286030c0411b40eb84c2060401180ea8467087c1748232863f0c7c1a5c3c50695162605f802b007504860bf8120861f0c3c1b3408982f602221a3c359065b0f541a341c9879a0cb20e3c1c70c32190430941c78b1207240e3858e8b1318ac0e785888c870a8c15d46418396071c2c0463f84c209d231ec21f016a0224119839186be0a861c98390811302d40c740678542019c0a44087810e0254044439784760e5c12b43c782360104023430f878e0c3a1d0c2f1056d0e5e1d083c5072d18ee0cc81a08783093c12a4259855e09621d1c36906830ee41d1430b86160ed4141430581c20d041828365034104be1478053025d0cf6025828500b60a5c19bc32b07260f0215fc63b066d0af615e82cb057d0c36186833c86e30e1c1b846398c720d0231dc3c507350e761e2834086130c241ce4639878a0e8219cc3c706710d0e19c83c7068518de1e28336869b0d341a2c3b9068918d611f824c86330eb418c4633804600da1e4c35307aa0f220c6c17b0319) (ReplayFast.packedGroup 6 0x6e42d541b785f206f40db854285f315040dd85a2846f0be411b43118ae20c442b081b70acd0e9e20883a70ba615321d3c1b703721542169c555074e17e214ec2d305960a721d3c601037a155a190c007047e19d216dc4c5088e12dc1c884be830b02e40c242d7815e004c0df410d8236043215cc3c70b1e067a0b7c2a502de0ae2168c28d0d590096012825f074d05b605d806902da01fa0c3c4f109d6094c27a409b8136061a0c2c09b03090a2604d82da8147026c051422985120772113c0af050a19f210cc42d0d42133a04dc09b0a59011608d8044842705cc084420b897a12fc10584c4841b046c19041d18486091c22040b7804e099405b409f850a012c361808881370b5c168809b013e020415b81d1044e08a410685210a3a084c235420d841a11b41058468841b083410c851e83a314cc0e885248733045409942d9842a05ea000c27b055e093c14183b3073a0d2c000423b85ea05cc321406b80d6020a0cdc23b03350b3e16c82cf05390e2e055800f07320d5a143c2870bcd0236171808c868f02bc2e540b1804a02c2030c13500c10cae057832a80b305ac02c40b787a60d1c0764083816e020a19bc0bb0cbd0ac602582e1050a0cdc33682b10715183e170823483af06941ba837f03ae0b1c307463f84f60a022fec6c90d121a922adc57d0c0601d42cf45558ab615540dd85fc8ab706e40db855a8ba706f42e9419782da065a2c3c0ad0b0d179e12486728353012c0d44231815e08c22b2c1a50ac9173e12286c8851f0694147415380d2054a0d4c0ad05ce06a212ac2550746067219ec0b3006908ce05d8173046509de17182450679058e08d866a8297058c0a540d181a21632015c02b0389038611f82768003051c00080e0837f0dc41c68373037d172e123842585d218fa1aac0b30c8d0306060835507da004c1f143558022003c20740c188f60fec006842480c3030403042b384860aca033c10b00ce0d54027412f83a2179a046c2850d8100e608a812e806700cc04680388a970b8c1ad835d073e0e1c362829685670ba41594433828604c21ddc0d9052d0c3e0de830e8243058409041ab85f606aa181c2e9066a1b1a068c617039e18b2001c00301a107660648017044504860858287053e04841dd869c82430d3c1a98120817b01ac05e8082835704dc0cb40658056076201fc1ab0725006e1ce801b01c20194111403d807e00f40208302830f061c14682da867b02ac006833c8823172c2e781bb0a950fbe1f7800f0821101e219800d080d0f96009801107c90eae27a84b904fe13ca0a7c14f01cd0b0e21c800d081902c605882c285db009c1d540b585da02d2367c2eb01691b36091809106b60c9c1bc46cb8346077a31ec0b10c791b2614282968c7b18f401b46a580961a9231fc3b90c7d0de605583788c4f004c31346c785d219c2362c2c704e91b0e1ad838103b91a7e178827886430f1c13d832086af0b8c34f401584be0b8c121827507520ebc1c0801480c30144030401586ae0052360c243052d1afe16a82cb04f11a8e17186a287ab0b9c05ac0b507a919361238270851f09943264053851e014a195c2dd06551ace3598370866717d42bd81cf0be1087610e833306d108be057822e8d7b00a401d46bb8026016a35cc4790c2a121229cc539036e14f2314c1bd037218a2153c0ad054d1ade2f985b901b2154a357c5f10aa606f42f9454f8d5e153a35ac5590c0a06f42fd46b385d20cd2351c37104860cd234fc24304e9161e175812287ab0f5404443b78372161a139c0af01430ba41394097812e028401d41218242023c0a4414b876e052a1b5c2e5050a0daa339c0b3057d118e0b0846282ab055408a418d85ce06321e1c2e70785005614281a5002a077a1e4c10b009d08c616e821504610ede1e482b4852709fc172829282bb0a140258673052d012602482870d3d056e0ad844702ba12d20adc16502b6112a02cc2e10086086402c43038d460c0a03dc2dd015201ea1c5c3b7046107261de829480f705ac3594059814a08c41c6838b064e072403d80588d67086413f8293852608c234bc16b08990e16353828506fe0eec14b429984860924243429585320b0414a42b3850e1a5c085836b0776022c1a7812085270e341c5839f070a0a4c16282b28c1b01243064573809615ca358c04905c21952323c2e5046908be323822e8d5f17540de85cc8d5b04dc14e46ab8a7616340de8580872308640b483908d53012432a46a780960694352c28503bd0dc61748234802b02440eb4009801200541b8462785d2195219bc2e500b60cdc149405380a604c22b8c5710c3e06e4313407b811e01ea351c3510241193e1738573815a193a15fc2e506d5092e11f8685057e092a087c2e7015a043a1e1c18d07860a5a2b4c27f0cd5158e2b48573036e158a350c0af050e01241728235071a1a7e1938351073e048402c811b05251a7616e827f05251a6e1728511815e08d2087c10f0a2206321ebc0ad07ad183e0d281de862306ec0de860e802b0c4400a4699800e0c3a1b5c36b04691a5e14382968d2b0e7c1d444d98d2a059c0ad84d88d2b134c0b084e88d2702e403f469180961952065c27b0082032a13bc27703390436020810c8d1f122c21a816908f10176057805c878b02ac1e2433981b20ce20d0c199034118ae0cc862a8727)) (q (ReplayFast.packedGroup 6 0x2cc21a8245036106de21a838f063200041f480b301fa056e2228023006e00440ad41b186d6079c229415b83f2113a0a8c683003d032e08d80ca81df03bc072412785ca0ba42854095858e0afa03fc0b9012a01fa051c12702a2028a036c15b00da089a090c4b909ea132409084d4833701cc2c24187877a0a5a0bfc243052904ae07b812a82a3054408a415f82361822000c289000105562d4811d0c4500fe12b83a30c75009e01f8026825f092c23940018002104205fc1c302aa0a640bf406d89a6057c2264001817e07e40f380550012099409a80fb01ca06c408982bd0002061c17c81c700da076a000c3a703720b4c0db831103360004039811d025e117a05fc0bf0d7a09ca13ec105014509ce0c8810284cb02fc01dc26500750536076814c84cb00a408141c389120a6423d41b383ee07e40a182ff03c60d8c0d981c284c7174400b858484c3165408d85b684ab046408e8592849711dc245847502421222105c3c70886085c2524139841604e2120c01d08f9089e0ad84b68417156c03cc07700f215d2101c2010b3e181c08d85dc8403075c2cc81ef823a17b20ebc117023216ca04ec30d0671026604e809900fd074612182710d2a0a5a0e3c45d038e118c23341c782d6057c28a41ad8a96161a0d4c4a9094d066e2b186290c2206ec310418b8c720f02024c473009211e20c4c24f0ced061613686af06661adc2f985f101c216e20c1c42708f105fe123850a82f7121c245825308f905e6084810302df0bf4324402d84d600b407c40f381e603920b4c421001a0fca082c1830209059613080a0820b0624081c105020502361cf808c829b14641228516820b002408240ed81da05320aac47b09e60914278409b813604f2076c24901da146a0a6c0ed092904e6301858b00e616b2087c347099d0406130827281ff07442378249087d03b61238243092d033e0288398800304640004083839e020a063c2f502dd02de0a680e68007031c0014083849e095200dc0c9003500f60bf803c80d70b8c1d8405f81b2092a024c1670915009e2628027096d00fe024869709d100ae22784f509de0e4426d400b82f206140bb40098c9600242428101016a11e2004c00b03ea0404004800b005600fc25b815909d213640b5844d00d2020a015c03f00120404015804905b500ae005800902b20404035805f02f600aa02fc15904161a4c03484d8804f05a4223400b8202009c00584db00be0b3c05b84e6804f192c01340b7849217ca013c00902b20aec00480b50055002e0f88101004e017c0fb800b09d200fe00481590575002e080842309c6139c07f84ad0a4e06d4005803f09be02dc1768349054208c426e40b7819a033c02984c68017040421184e3015e139c17280ff095a06041f083df001209b401784e105620a1400584dd042a08c41958227071a0e24150827d05560c841208381065a0b2417686a504c6066a013c1f700be02d407f8507096610ac05b82e7015a00fc09184fb06b20994013832d01da033406780530999017e02f8440816f03fc28384b3085613fc05b82e7015a0a14091835b06b20e041cf832d0d4a0eec0d182ed072613ea05bc507085606a427f405f816e040402f81f309c502de0f2810f0726017c0fb80ff03e613bc215801309de12cc21584ff09f602b405b410f83ca043a02fc1e503ee04040878393016a136c02f84e10aca137a087c1f705ee0eda05bc04b004e016c0eb83248093059c0b2845a805714240b384be801301240158009091202dc080802b07aa11e2004c10f027200ac1008485020211e423a83d306b60e04004820308f60b4c0d183d103de1202087c101005611e4207810f09120b9c05b8101005611e4056818b06be0a84288410f8056103c08781f30909043e080802b07ae11e205bc64b090900ae0158049801217ba015c0ff01aa02dc0248009020203fc09f80e500a2025435f82cd005502de08081430093002408080ff009204e4100820303de02dc2c481ac816f0e4c16984db095e132427780b709d90126004810101fe0a6c23480e5027a025c04a86bf005705540994009821e0024080847903ea109a004c10f08e6040423c802b04da00bc20780ad03160d6c234843309120b9c0248009038d10ce087843288d303fc06a400985ce02b40c5835b073e0e0415386a50d9200242b94433820211e40f98427816a1212087c02b08220404213802b01fe035404b82cd066610cc087442780560b3e17b82cf04f1071e240805308e9043e25884dd09f2132c0878426805700ac1788101051206be0ba82a5056d020625f80b5096d00ae0d7802b017e04040bb8069010100ae080802b028506be080817880bf108c0098478805704040bc805f01720bdc1b1803b035e00ac2ae81c709d51106080814280bf04040bc817700d207dc02f8142844f138c27084e7044e108a1e3c215078d104604b86448513025414443c7843610f216ac04b0c9d02de06780b683d718b40de8618835f07ac0d742bb85e209e416a82ba876f0d8c0d642cd859a19ea087c0cf021d0c8606c83208767129430a849885f3182c2ff85a1008a178214bc2e3052d017e02f8080852702bc14942d185f60b42144c0b9010106e60dc8539037a0eda0f5c1c303d606ca04dc2ef013506e62bf8583037614da095c12b051106de0db85a70a8e) (ReplayFast.packedGroup 6 0x28a050c105025502660558656812b0534076849080eb1a8c1218094807f04740e782af007d01962bd81910af9008601083c0808f0bdc324400380ca01d40348003008e054c04c816d0d2619e4050407580ea04542f2407580ea011c2e880030bfe051c25a4065800601942ff4075800605542ff406580ca0052023c5610c3e03bc2e080d9000617fc0aa84728007161400185a900ea1872001c5a901a6179402080030c46039c08d8145008e032a001c56104c6034c2f280410c3e188c139811b04f603a400185c101ae047c18f4003800e08fc06c83dd0005034e30f8561016e19e42e882630b82044c08a8007047e036408f814501a60cec1a2827301d200b407181c504a1024e0048001083501f60de813880c7036431a400580c60ad403e814b079e076400280928293021c00a40e1837a036407041218352127201fc121047200fa09cc30b033d048e16183ea82430a0c1b681a0821f064403f805c8217004c06d4103818a1412080c10f095503e6004802f01d612142388101090d03ae207800107d9030e061823681bb005412083ec8163048427940a18212040c13480f8811f042c23b4065833616a202ec139002901360f88506806f01cc00a403383921a6a010c3a50c81007e14e82b68037000408440158036102c0fa84550042006c205800107d202cc00a845b0c1e0e3c18c801f08ae03f40ad8434802b007c22b82f1002a09e200fc01f08b2006c0d8840a803f007c00dc06508aa006c010c0b50899006e00d8459004206e200dc4350036115c0328455015e09140198425088900ce019845b0036115c21a824500ca1154010844f05c200dc1c6839f0d92070a01bc01b08ae019422a86c70099008600d845700ca1154019845b05c202bc288839506c2008421a8347024600dc222402187d2003c03284550066116c170801b08ae14441c7838706320e341b98435048e198c13883c50382068401082530629006e032800907d21154019845b05c202bc11a838f063210d400680b5089a03f400d403380ca115405784350142113c009803300120fa402e845905ca1a6c32a838f01220f3202ec05d03ca114a02ec06508aa028421a80b5089a0b44224844f015e0234192834f018e112c1e48446806710d4050844f0026019422a82a9015e0f6c1ec845705d20d1c16b824706e211141c6838f072a0dcc1c08319070e0d840e08123089a017422c80fb03ca0fa4229864d00661acc02581a7039e0974114839680bb019422a80af086a0ba40508371072a0d84091844d089e0e34123801307120d4c1cf82a9057e05fc313805d058a023c10680c7057a112c0ac8148814307dc22c843500ca115417280af046a0e341cf80a108ae091414b82c70d650286032845503ee116417280af046a0e3c18c843500120fa4006832f0ca902263348091077d01960f8844f0112111403283e9001e008c05581e108a6012c328837880cb10d403281f308b101960048457048e0784229801505c60e142fe845103460192044c0a107d2022422680ad03c2114c025843503e2113c1bc832506520c9c1bf831906b602c4091845105821b2c14540a18112113405681e108a6002422b82eb086a161c1ad8327073e023422781fd0b9e1162046c04b0d75022602680fd08ae07cc22c81e108a609dc21a404d81f60fa201bc0fb0899006e3198444803302ac00782e70d9a18f200ac01b089e00dc22c801508ae002413383e908a201342058019001e02ac180831707021a9c0f08452809b005422b8269088a099c228800907d200dc22c801b089e022422a81e908a60a140d2828f06ee0df41c0831d03be022c02683008113005422b826708a200241f4803708b2006c22782e50cfe01360088434802b00dc22c801b089e096c1ab83af054201341f4808d0816022400a845303d21b1c22a408d809a0fa401b845904b6006c2278357075e0c6c00780ab07160c040118256809b00dc22c825b0036113c1ab83a904860004205833f086a004c06e4037806e07cc22a4037845a006400fc1fb0815006e0e3801b003e00040ff845508a200dc1f4401f83da023200dc40b03e2006622a804d08b2007c22b801b00320fa200dc1f70035007e22a804d08b2002413381f7003d013622a804d08ae099c1258450809b02bc12d86a3089e02841f4803700990286057800903ee115c22c8435048a078c050406b85d20ee403540a186d6114a046c45303a6099c0f8845508ae071c142804d07d20004205869b071a10d41cf8245052d0226228840b0112013422a408984ce115c12d81ff03d2113c2298357011a0ea2026c45104d61114133845705c602cc1aa865b086900de059803706020134113840a809b0d541ca8361036e0224226403786320e3c1aa401f87d21144227800f0cfe0b84345845a803710d4004845705d2096c2278511048e0cd200cc0af05d2096c1ed83d90d8e02841c4838f072a0cb41ba8319070e09d4132801b088a09ac228867f03aa1a3433081cb003208f4189801e803702bc10f818100460894075833d006e001c11f824f002e003c126839b0c6e088c00d8667009a0c1a132c38f0632003432d830104af11141358450849700241f482e50cfe089e0068434838f07dc22c41c383c6114a0dcc1f7089d06de0d8845700020fa405982e5036e08d20d8c00107d2))) (q (q (ReplayFast.packedGroup 6 0x18b406885f3027e16bc317811f0c760d941b4839d06960d04312810d04b217542f480b70c0900a62fa86250b8d008e0c485970bb200fc2e4400b8af6163400585810aea164429d86ab0046011408f81130af1002e2bd858b00160a4402a814300720192011c581033e02741b28577069619e40868578801714ec2c8857b0b1a1aac2ba8581033e02241b385790612018c33c8576800f0564027818e800b17c401985810c36169430c8007032209cc00286810052173400080970016053c079809a800f17c430d855f0b4a185c00385bf01b20024239811d0bf606440bc86b8800f17c42d2861b0c321604077867901aa17342f180fd02de001403c8080800b001413980e900a60d0c31240058cf2178c08d804104f60d340a2819104e605dc0ba80f70d3e0a2410940038a5e000c2eb862d0b6218c40f580c9002e001c2e186790bd6046c1918004800f067c1b3830906ca18dc0cc80d9000e1a1404e8635061e088c011803080b305a42394057820a15ec03985ee80a7185c2df86850abd013e03682a5004d012e0b580d2806b121420784730916004c23d401b836a02fa007c04f0982141401a84f7042e003c280801b085a012c021822e806b005401a84e500a6019c286405380ae014a01ac0570a1600d402c850c806b00541da803480b301640f9850480b30b6427b4057802a003c280801b085a0164282805d09ca0a9c02b405d802a040c02cc0590a1a0174272806782e60af202ec01b085a003c04f850080b30b9400d842d001e140427b8231071a0e7c2b484c080a7142c0298015009e1414260801b00b210b2029c4c1009e1414029850d003610b400981f709e1014e02e805309820bec0078501046608ec05581370a06135c03384ce80bb014c260815900ba0af4286405d82c205b426b405380a6013e027805783e213c2027c01b085a003c28080c509ca0a9c0f9850a803707d4260801b0a0a000420081fb0a16015c282800f0a0207ec2858127003600042008671071a0d441cf804f00c2133a027c59d02c6013a02bc135090e133c14381f909e1003e00781e70859003e00781e500ae13940f1810f017e17ca02bc1e10069014e2728035816a1412007c1e1080214140f28127001e078c278401d81aa061200cc019003a00d40b98337076a120c1048484806b007415e8019003a05641da86b8803b00740628034803b007401ac0350915007600e81090cb20062024c1f70911007600e8053094a000420f80af0012129c024817b02ca03ec246404980920eca029c01d006b0854242401d818a000400481f103e6122400e84a7083e126409081ac803b00640f9848903e203140008009041e0074029809503c2012402e835b070200d4337849a806b01741ad83810486127c16a81bb0d4900760f98489018a0004004801d094610640d68492803b07cc24481f1018a000400481e1009200d400e84170256104c14281d10125007616e805d003a0d6c1ae849f073e0e1c129826e806b002424a82530c59007614280ad0786056405e40198032082c00e8009000203140f88035043610fc20484370872030c07f81ad091100d600c820b003a07c406280010012110c253841f09320bac052807d018612241428121078601dc0ae401d8032082c00e80c500ad007600c820b04360fc403e801d03e60fc424480c503ea12643478035083d015e21b81f5081207cc043848903e20a9c21c403580ba0a1401a835e8033022c24282f30796031400c82110212015c2414019811610f40468653018a12240f8843907ce07d42048019086d023604581f30879022e10b8014810f078421d407d83c2128201ac38306360774048808b006901e60eb811b0b3d01c603885b30b3e04642cd407180e207bc2ef4071822e057a010c1cf00410176056818c80af0a8c1d04053883610741218412807b04e4203848e8073056403c81488067021c02e4031806200f2002c27b0332046c309804100fa067c15c8089008a0d9403882dd00ae0d2c00280ca80270aa4170815100b200540478013001e0fb401c8137080609fc1248032807301540da80c105c2003c1f6808d00a6033401c84010a22091c332838c80730bfc0cb8038811b01540da80c105c21a441fe4013821e14441c68327067e040417d828d01f6065c01c8013022a04b2009c009015e08b4066801302f603e2009c013011a036c1238500820314441c6833f036a043c004822d00aa081402980cd017e042c0a3408f82a2016400a82e1045a01540da8153001214441c68327073e023c0a6814b09a218340a3408f821e002417d80fb032e04442ed808f020211d2047c60d011d054e170800f07ea01540da80c10d610546170800f015e08b40a883710d9e0e3c1c384dd04a619340c1415182a2059c30a415189ca00241fc400f801e19c20a6c5050a160864260414b84fe05fa0a3c0010012121423d840f0912121c0578074813b0274315413987ca0fba04dc09b028504ae20f841b04a61052082c3330af6171c2f8801702a1022613d811b0501007e177801e80b70b940068088800b016c002403d80b600f2076c05b066102ae152817081330b2c178815680b7148c29a85310a560ab42948221043e0eb40e6821c801f003c055838d071e0c9c18c805b01220262073c27f0bed038e0d782bc81a7010c2cf40a3820a) (ReplayFast.packedGroup 5 0xcc00d856a802306d4019400980120094008800f002a121402080748023009402380090022003c00a804100ea009a008c0110ad50026012800500b20024023856a801305b4007806100ba0044004802700b6005a02ec06102da003c23b848508ea016e159800080b306d40128047006615aa012c031001e016c244850700420ba402c802503460a2c27e405b8a0e02cc010403d886200f40154059802206fa02bc0a7014a008a01fc03f0aa501560fc8022808f0a4400d403d8a1e122c02d8508805305ac3024001800a031425f8029007a1084023803d084212fc00782e90002079434884ba807b07ec26184bf005202cc01e40478986016c239403d801e12fc014804708e500e601e816b0071014e062800480a30914073404f801e10bc2158245008b02cc0224003800613c2007c003001d013600180be8037000c00d4047848a01161818371058e061a018c003006100160018004808302a40538026807f06442ac40018002016201ec001007900ee00080dc80730004091403380020302018c001020d00be00083ec80570004202402980020fca013c00107fd008e00083e280430004201401780020fd2004c00107ed001e00083fa800b0424000c001000a0084004803b027a02e4003801706dd00860878004802f0bbc07140058042008c0da8553005e005c00286990b71008e357847b00431adc00bc00501de171c2a980d501d217cc0108365073a008c06f80170015008e12785f480430ccc34340098012003c0108027048a139c05a802280430024007802f091211e407580210359009e00081430be5008e004800f017e0084122804c8043002405f81f10305001e00080210046001c04b81310cba01fc01340238042008c077859d0d5e015a011c001000f050c03f80068043001408f86b50c0e008401182910bde0494101863f0bb9008e00081430bdd008600286050ab202742dd4007800e009a00ec28b08fd000e00180210039000e010800b00460394001856c8047002c00281cf004209b4072827300450086136800b01d203f432480050062008401481cf005619e40778099004500ae005800501d200c40108029039e03f40238143027e0144134869f059a09b409980cf028a00ac07085450ade00fc0d98559060a0eac289854e8057073c2a485c5037a020c34385b506d2144c1a082590b7500a6002826d0ada06f4001805f01de170a010c3330062001400580e9004206d40ce8365073a0614077802880430014134869f02de03f41368033005617d403780210b8e03bc0c24033800a03a413681bd030a15b4077854f03161892018c005008e03f4074826d0016)) (q (ReplayFast.packedGroup 4 0xc00281910002002409d80110ab205b408a8200802f000c0028191001204ec00580110ab2003c123853d006e151a001c00503220af40018017000a064400084f5003200cc0b6855902c21352001c00503220af400b80050322000427a801b027607cc09b800300661562001c00305be05ac01c846108ca1aa4206401b800a005c27a8191000200540268028803304d409d816d0161005e00b8001000a06440b681f90016007408a8034802f000400c819103f207dc0f8800b003a00d40188193032205040058015002e015c01681150036031c025803c806b01c401a81d70bda047412a80d90a7d00d601f80d904c216f200ec01901ae06540c981e3006204a407a80a104fa081c0ed401983ee0dea00bc0f10145002e01a84850016006423e400b805e010420780170016056400082930091002e01d8005002e00540058043003a07dc097401d8076001400b80150356078c01d840f000a010400a80310912010c23b829f02fa003c1158389071a0e0416f84810d4a0a140d180ed04be0072021c0bb00d20212020c00b091500ee005848b006a005c242804900f6000201ac1f1002f005c0058034802f07cc00b400b800a019c01d800a804b0004021859c8037003c215842f00d610a2006c00d009d005e23d8009802e07d40044017836a) (q (ReplayFast.packedGroup 2 0x140058001005608cc00a800d0012001c0128054801b002c000801f00550006005802f001e00040068051004100360fb80010016009c00380130021002e00180170016003200bc1f7001b003c001800d00120134277804509e500360fd8016801707e4005800d0aa5005e0198552802307ec0114003802e) (ReplayFast.packedGroup 0 0x530006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11552 : (runProg 5 (evenMask 217) (s11552,get4 s11552 0) p11552).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h22 h28 h40 h82 h84 h86 h88 h90 h104 h106 h108 h110 h118
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u66 := (R (R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86) u90 90)
  have u114 := (R (R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86) u90 90)
  have u98 := (R u114 (R u106 (R u66 Z1758 66) 106) 114)
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u121 := (R u114 (R u113 Z2527 113) 114)
  have u97 := (R u114 (R u113 Z2528 113) 114)
  have u50 := (R u114 Z2541 114)
  have u116 := (R u114 (R u113 (R u82 Z2571 82) 113) 114)
  have u122 := (R u114 (R u113 (R u82 Z2576 82) 113) 114)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u82 (R u66 (R u65 Z64 65) 66) 82)
  have u70 := (R u82 (R u66 (R u65 Z67 65) 66) 82)
  have u74 := (R u82 (R u66 (R u65 Z69 65) 66) 82)
  have u102 := (R (R (R (R (R Z1976 u70 70) u98 98) u104 104) u110 110) u118 118)
  have u105 := (R (R (R u106 (R (R Z2187 u74 74) u98 98) 106) u110 110) u122 122)
  have u41 := (R u105 Z2083 105)
  have good : Claims4 f s11552 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R u108 Z2287 108),(R (R Z4796 u22 22) u86 86),(R Z7702 u116 116)⟩,⟨(R (R (R Z719 u70 70) u74 74) u110 110),(R (R Z2989 u42 42) u50 50),(R (R (R Z5202 u22 22) u84 84) u86 86),(R (R (R Z719 u70 70) u74 74) u110 110)⟩,⟨(R u88 Z1228 88),(R u127 Z3300 127),(R (R Z5405 u22 22) u86 86),(R u88 Z1228 88)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z3719,(R (R (R (R Z6994 u40 40) u70 70) u98 98) u104 104),(R u63 (R u15 Z1573 15) 63)⟩⟩,⟨⟨(R u15 Z302 15),(R u63 (R u15 Z2417 15) 63),(R (R (R Z4938 u22 22) u86 86) u90 90),(R (R (R Z7767 u98 98) u116 116) u122 122)⟩,⟨(R u79 Z751 79),(R u63 Z3140 63),(R Z5302 u84 84),(R u79 Z751 79)⟩,⟨(R Z1364 u28 28),Z3418,(R Z5813 u102 102),(R Z1364 u28 28)⟩,⟨(R (R (R Z1737 u2 2) u42 42) u50 50),Z3810,(R (R Z7126 u74 74) u118 118),(R (R (R Z1737 u2 2) u42 42) u50 50)⟩⟩,⟨⟨(R u1 Z414 1),Z2656,(R Z5071 u84 84),(R u1 Z414 1)⟩,⟨(R u79 Z790 79),(R u63 Z3233 63),(R (R (R Z5337 u22 22) u86 86) u90 90),(R u79 Z790 79)⟩,⟨(R (R Z1444 u84 84) u90 90),Z3517,(R (R (R Z6738 u68 68) u74 74) u98 98),(R (R Z1444 u84 84) u90 90)⟩,⟨(R (R Z1844 u40 40) u44 44),Z3863,(R (R Z7360 u98 98) u118 118),(R (R Z1844 u40 40) u44 44)⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),(R u63 Z2815 63),Z5117,(R (R Z612 u68 68) u74 74)⟩,⟨(R Z1048 u22 22),(R u63 Z3267 63),(R (R Z5367 u22 22) u86 86),(R Z1048 u22 22)⟩,⟨Z1507,Z3619,(R (R (R Z6846 u68 68) u98 98) u118 118),Z1507⟩,⟨(R u108 (R u106 Z2269 106) 108),(R (R Z4271 u22 22) u86 86),(R Z7586 u118 118),(R u108 (R u106 Z2269 106) 108)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2350,(R Z4904 u84 84),(R (R Z7731 u116 116) u122 122)⟩,⟨(R (R (R Z723 u70 70) u74 74) u110 110),(R u63 Z3030 63),(R (R (R Z5206 u22 22) u84 84) u86 86),(R (R (R Z723 u70 70) u74 74) u110 110)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z3320,(R (R Z5414 u22 22) u86 86),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z3758,(R (R (R Z7009 u40 40) u70 70) u104 104),(R u127 (R u79 Z1599 79) 127)⟩⟩,⟨⟨(R u79 Z334 79),(R u127 (R u79 Z2443 79) 127),(R (R Z4944 u22 22) u86 86),(R (R Z7795 u116 116) u122 122)⟩,⟨(R u15 Z762 15),Z3177,(R Z5312 u84 84),(R u15 Z762 15)⟩,⟨Z1375,Z3436,(R (R (R Z6543 u40 40) u98 98) u104 104),Z1375⟩,⟨Z1788,Z3828,(R (R (R Z7135 u74 74) u98 98) u118 118),Z1788⟩⟩,⟨⟨(R u15 Z518 15),Z2667,(R (R Z5075 u22 22) u86 86),(R u15 Z518 15)⟩,⟨(R u49 (R u1 Z830 1) 49),(R u63 Z3247 63),(R (R Z5342 u22 22) u86 86),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1470,Z3542,(R (R (R Z6772 u40 40) u68 68) u104 104),Z1470⟩,⟨Z1931,Z3873,(R (R Z7437 u40 40) u104 104),Z1931⟩⟩,⟨⟨(R u79 Z647 79),(R u127 Z2841 127),(R Z5160 u102 102),(R u79 Z647 79)⟩,⟨Z1129,(R u63 Z3272 63),(R (R Z5372 u22 22) u86 86),Z1129⟩,⟨Z1516,Z3635,(R (R Z6855 u68 68) u122 122),Z1516⟩,⟨(R u108 Z2275 108),(R (R Z4752 u22 22) u86 86),(R (R (R Z7615 u40 40) u104 104) u116 116),(R u108 Z2275 108)⟩⟩⟩,⟨⟨⟨Z160,Z2357,(R (R Z4923 u84 84) u90 90),(R (R Z7740 u98 98) u122 122)⟩,⟨(R u15 Z735 15),Z3071,(R Z5258 u84 84),(R u15 Z735 15)⟩,⟨(R (R (R Z1282 u73 73) u81 81) u90 90),Z3357,(R Z5522 u90 90),(R (R (R Z1282 u73 73) u81 81) u90 90)⟩,⟨(R u88 Z1643 88),Z3762,(R (R (R (R Z7021 u40 40) u70 70) u104 104) u122 122),(R u88 Z1643 88)⟩⟩,⟨⟨Z364,(R Z2477 u44 44),(R (R Z4951 u22 22) u86 86),(R (R (R (R Z7832 u40 40) u104 104) u118 118) u122 122)⟩,⟨(R u15 Z766 15),Z3196,(R (R (R Z5318 u22 22) u86 86) u102 102),(R u15 Z766 15)⟩,⟨Z1392,Z3463,(R (R (R Z6647 u40 40) u104 104) u118 118),Z1392⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z3832,(R (R (R (R Z7156 u40 40) u74 74) u104 104) u118 118),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩⟩,⟨⟨(R u79 Z544 79),(R u49 Z2719 49),(R (R Z5080 u22 22) u86 86),(R u79 Z544 79)⟩,⟨Z940,(R u127 Z3251 127),(R (R Z5350 u22 22) u86 86),Z940⟩,⟨Z1490,Z3575,(R (R Z6790 u68 68) u116 116),Z1490⟩,⟨Z1944,Z3879,(R (R Z7451 u98 98) u118 118),Z1944⟩⟩,⟨⟨Z682,(R (R Z2882 u24 24) u40 40),(R (R (R Z5193 u22 22) u84 84) u86 86),Z682⟩,⟨(R u88 Z1158 88),(R u127 Z3292 127),(R (R Z5379 u22 22) u86 86),(R u88 Z1158 88)⟩,⟨Z1536,Z3649,(R (R (R Z6881 u68 68) u116 116) u118 118),Z1536⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z4783 u84 84),(R (R (R (R Z7645 u28 28) u40 40) u98 98) u104 104),(R u108 (R u106 Z2279 106) 108)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z2364,(R Z4932 u84 84),(R (R (R (R Z7752 u40 40) u98 98) u104 104) u118 118)⟩,⟨(R u79 Z744 79),(R (R Z3097 u28 28) u44 44),(R Z5267 u84 84),(R u79 Z744 79)⟩,⟨Z1295,Z3395,Z5715,Z1295⟩,⟨(R u49 (R u1 Z1669 1) 49),Z3773,(R (R (R Z7100 u40 40) u74 74) u104 104),(R u49 (R u1 Z1669 1) 49)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R u49 Z2518 49),(R Z5063 u84 84),(R (R Z379 u24 24) u40 40)⟩,⟨(R u79 Z786 79),(R (R Z3226 u110 110) u122 122),(R (R (R Z5330 u22 22) u86 86) u90 90),(R u79 Z786 79)⟩,⟨Z1430,Z3500,(R (R Z6722 u68 68) u70 70),Z1430⟩,⟨Z1822,Z3854,(R (R (R Z7336 u28 28) u40 40) u104 104),Z1822⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R (R Z2779 u22 22) u50 50),(R (R Z5086 u22 22) u86 86),(R (R Z588 u28 28) u44 44)⟩,⟨Z980,(R u127 Z3257 127),(R (R Z5362 u22 22) u86 86),Z980⟩,⟨Z1500,Z3614,(R (R (R Z6832 u40 40) u68 68) u104 104),Z1500⟩,⟨(R Z2028 u104 104),(R (R Z4125 u22 22) u86 86),(R (R (R Z7473 u40 40) u104 104) u122 122),(R Z2028 u104 104)⟩⟩,⟨⟨Z691,(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z5197 u22 22) u84 84) u86 86),Z691⟩,⟨Z1181,(R u127 Z3296 127),(R (R (R Z5388 u22 22) u86 86) u102 102),Z1181⟩,⟨(R (R Z1552 u86 86) u90 90),Z3684,(R (R (R Z6964 u40 40) u70 70) u104 104),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u108 (R u106 Z2283 106) 108),(R (R Z4788 u22 22) u86 86),(R Z7688 u98 98),(R u108 (R u106 Z2283 106) 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u108 Z2288 108),(R (R Z4797 u22 22) u86 86),(R (R (R Z7714 u40 40) u104 104) u110 110)⟩,⟨(R (R Z720 u74 74) u110 110),(R (R Z2990 u42 42) u50 50),(R (R (R Z5203 u22 22) u84 84) u86 86),(R (R Z720 u74 74) u110 110)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z3317,(R (R Z5409 u22 22) u86 86),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z3722,(R (R (R Z6998 u70 70) u98 98) u116 116),(R u127 (R u79 Z1589 79) 127)⟩⟩,⟨⟨(R u15 Z308 15),(R u63 (R u15 Z2420 15) 63),(R (R Z4941 u22 22) u86 86),(R (R (R Z7768 u98 98) u118 118) u122 122)⟩,⟨(R u79 Z757 79),(R u127 Z3153 127),(R Z5304 u84 84),(R u79 Z757 79)⟩,⟨(R Z1366 u28 28),Z3420,(R (R (R Z6075 u40 40) u70 70) u104 104),(R Z1366 u28 28)⟩,⟨Z1765,Z3813,(R (R Z7128 u74 74) u98 98),Z1765⟩⟩,⟨⟨Z471,Z2664,(R Z5072 u84 84),Z471⟩,⟨(R u79 Z793 79),(R u63 Z3234 63),(R (R (R Z5338 u22 22) u86 86) u90 90),(R u79 Z793 79)⟩,⟨(R (R Z1446 u84 84) u90 90),Z3519,(R (R Z6739 u68 68) u74 74),(R (R Z1446 u84 84) u90 90)⟩,⟨(R (R (R (R Z1867 u68 68) u98 98) u104 104) u116 116),Z3864,(R (R (R Z7381 u40 40) u104 104) u118 118),(R (R (R (R Z1867 u68 68) u98 98) u104 104) u116 116)⟩⟩,⟨⟨(R u15 Z621 15),(R u63 Z2821 63),Z5128,(R u15 Z621 15)⟩,⟨Z1049,(R u63 Z3269 63),(R (R Z5369 u22 22) u86 86),Z1049⟩,⟨Z1510,Z3620,(R (R (R Z6847 u68 68) u98 98) u122 122),Z1510⟩,⟨(R u108 (R u106 Z2270 106) 108),(R (R Z4735 u22 22) u86 86),(R (R (R Z7590 u40 40) u98 98) u104 104),(R u108 (R u106 Z2270 106) 108)⟩⟩⟩,⟨⟨⟨Z149,Z2351,(R (R Z4905 u22 22) u86 86),(R (R Z7732 u118 118) u122 122)⟩,⟨(R u15 Z727 15),(R u63 Z3037 63),(R (R (R Z5207 u22 22) u84 84) u86 86),(R u15 Z727 15)⟩,⟨Z1236,Z3324,(R (R Z5415 u22 22) u86 86),Z1236⟩,⟨(R (R Z1627 u24 24) u28 28),Z3759,(R (R (R (R Z7018 u40 40) u70 70) u104 104) u110 110),(R (R Z1627 u24 24) u28 28)⟩⟩,⟨⟨(R u79 Z335 79),(R u127 (R u79 Z2447 79) 127),(R (R Z4948 u22 22) u86 86),(R (R (R Z7801 u40 40) u104 104) u118 118)⟩,⟨(R u15 Z763 15),Z3184,(R (R Z5314 u22 22) u86 86),(R u15 Z763 15)⟩,⟨Z1376,Z3437,(R (R (R Z6639 u40 40) u104 104) u110 110),Z1376⟩,⟨Z1796,Z3829,(R (R Z7142 u74 74) u116 116),Z1796⟩⟩,⟨⟨(R u15 Z519 15),(R Z2670 u50 50),(R (R Z5076 u22 22) u86 86),(R u15 Z519 15)⟩,⟨(R u49 (R u1 Z831 1) 49),(R u127 Z3248 127),(R (R (R Z5343 u22 22) u86 86) u102 102),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1471,Z3553,(R (R Z6783 u68 68) u98 98),Z1471⟩,⟨Z1934,Z3874,(R Z7444 u98 98),Z1934⟩⟩,⟨⟨(R u79 Z648 79),(R u127 Z2852 127),(R Z5161 u102 102),(R u79 Z648 79)⟩,⟨(R Z1153 u24 24),(R u63 Z3273 63),(R (R (R Z5373 u22 22) u86 86) u102 102),(R Z1153 u24 24)⟩,⟨Z1519,Z3637,(R (R (R (R Z6866 u40 40) u68 68) u104 104) u116 116),Z1519⟩,⟨(R u108 Z2276 108),Z4758,(R (R (R Z7616 u40 40) u104 104) u118 118),(R u108 Z2276 108)⟩⟩⟩,⟨⟨⟨Z161,Z2358,(R Z4927 u84 84),(R (R (R Z7741 u40 40) u98 98) u104 104)⟩,⟨(R u15 Z741 15),(R (R Z3094 u28 28) u44 44),(R Z5263 u84 84),(R u15 Z741 15)⟩,⟨(R (R (R (R Z1285 u73 73) u81 81) u90 90) u121 121),Z3373,(R Z5550 u90 90),(R (R (R (R Z1285 u73 73) u81 81) u90 90) u121 121)⟩,⟨(R u88 Z1649 88),Z3763,(R Z7055 u74 74),(R u88 Z1649 88)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z2478 u40 40),(R Z4969 u90 90),(R (R Z376 u24 24) u40 40)⟩,⟨(R u15 Z767 15),Z3200,(R (R Z5323 u22 22) u86 86),(R u15 Z767 15)⟩,⟨Z1393,Z3465,(R (R (R Z6648 u40 40) u104 104) u118 118),Z1393⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z3842,(R (R (R (R Z7157 u40 40) u74 74) u104 104) u122 122),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩⟩,⟨⟨(R u79 Z557 79),Z2767,(R (R Z5082 u22 22) u86 86),(R u79 Z557 79)⟩,⟨Z941,(R u127 Z3253 127),(R (R Z5352 u22 22) u86 86),Z941⟩,⟨Z1494,Z3589,(R (R (R (R Z6822 u28 28) u40 40) u68 68) u104 104),Z1494⟩,⟨Z1977,Z3880,(R Z7458 u116 116),Z1977⟩⟩,⟨⟨Z688,(R (R Z2883 u24 24) u40 40),(R (R (R (R Z5194 u22 22) u84 84) u86 86) u90 90),Z688⟩,⟨(R u88 Z1159 88),(R u127 Z3293 127),(R (R Z5380 u22 22) u86 86),(R u88 Z1159 88)⟩,⟨Z1542,Z3654,(R (R (R Z6882 u68 68) u116 116) u122 122),Z1542⟩,⟨(R u108 (R u106 Z2280 106) 108),(R (R (R Z4785 u22 22) u86 86) u90 90),(R (R (R (R Z7670 u28 28) u40 40) u104 104) u116 116),(R u108 (R u106 Z2280 106) 108)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z2368,(R Z4934 u84 84),(R (R (R (R Z7753 u40 40) u98 98) u104 104) u122 122)⟩,⟨(R u79 Z746 79),(R u108 Z3107 108),(R Z5271 u84 84),(R u79 Z746 79)⟩,⟨Z1298,Z3397,Z5750,Z1298⟩,⟨(R u49 (R u1 Z1675 1) 49),Z3793,(R (R Z7104 u74 74) u116 116),(R u49 (R u1 Z1675 1) 49)⟩⟩,⟨⟨(R (R (R Z401 u68 68) u70 70) u104 104),(R (R u49 Z2524 49) u50 50),(R Z5067 u84 84),(R (R (R Z401 u68 68) u70 70) u104 104)⟩,⟨(R u79 Z787 79),(R (R Z3227 u110 110) u118 118),(R (R (R Z5334 u22 22) u86 86) u90 90),(R u79 Z787 79)⟩,⟨Z1439,Z3501,(R (R (R (R Z6724 u40 40) u68 68) u70 70) u104 104),Z1439⟩,⟨Z1828,Z3858,(R (R Z7346 u40 40) u104 104),Z1828⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z2806,(R (R Z5087 u22 22) u86 86),(R (R Z590 u28 28) u44 44)⟩,⟨(R (R Z995 u24 24) u28 28),(R u127 Z3263 127),(R (R Z5363 u22 22) u86 86),(R (R Z995 u24 24) u28 28)⟩,⟨Z1501,Z3616,(R (R Z6836 u68 68) u116 116),Z1501⟩,⟨(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R (R Z4127 u22 22) u86 86),(R (R (R Z7571 u28 28) u40 40) u104 104),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121)⟩⟩,⟨⟨Z694,(R u49 Z2921 49),(R (R (R Z5198 u22 22) u84 84) u86 86),Z694⟩,⟨(R u88 Z1216 88),(R u127 Z3297 127),(R (R Z5393 u22 22) u86 86),(R u88 Z1216 88)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z3686,(R (R (R (R Z6975 u28 28) u40 40) u70 70) u104 104),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R (R Z4789 u22 22) u86 86),(R (R (R Z7690 u40 40) u98 98) u104 104),(R u108 (R u106 Z2284 106) 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R u108 Z2293 108),(R (R Z4798 u22 22) u86 86),(R (R (R Z7715 u40 40) u104 104) u116 116)⟩,⟨(R (R Z721 u70 70) u110 110),(R u63 Z3024 63),(R (R (R Z5204 u22 22) u84 84) u86 86),(R (R Z721 u70 70) u110 110)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z3318,(R (R Z5412 u22 22) u86 86),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z3745,(R (R (R Z6999 u70 70) u98 98) u118 118),(R u127 (R u79 Z1595 79) 127)⟩⟩,⟨⟨(R u15 Z309 15),(R u63 (R u15 Z2421 15) 63),(R (R Z4942 u22 22) u86 86),(R (R (R Z7779 u40 40) u104 104) u116 116)⟩,⟨(R u15 Z759 15),(R u127 Z3154 127),(R Z5309 u84 84),(R u15 Z759 15)⟩,⟨Z1369,Z3432,(R (R (R Z6076 u40 40) u70 70) u104 104),Z1369⟩,⟨Z1770,Z3817,(R (R (R (R Z7130 u40 40) u74 74) u98 98) u104 104),Z1770⟩⟩,⟨⟨(R (R Z483 u2 2) u42 42),Z2665,(R (R Z5073 u22 22) u86 86),(R (R Z483 u2 2) u42 42)⟩,⟨(R u79 Z794 79),(R u63 Z3237 63),(R (R (R Z5339 u22 22) u86 86) u90 90),(R u79 Z794 79)⟩,⟨Z1447,Z3521,(R (R (R (R Z6741 u40 40) u68 68) u74 74) u104 104),Z1447⟩,⟨(R (R (R (R Z1920 u69 69) u97 97) u102 102) u117 117),Z3866,(R (R (R Z7382 u40 40) u104 104) u122 122),(R (R (R (R Z1920 u69 69) u97 97) u102 102) u117 117)⟩⟩,⟨⟨(R u15 Z630 15),(R u63 Z2826 63),Z5153,(R u15 Z630 15)⟩,⟨(R (R (R (R Z1072 u69 69) u81 81) u86 86) u117 117),(R u63 Z3270 63),(R (R Z5370 u22 22) u86 86),(R (R (R (R Z1072 u69 69) u81 81) u86 86) u117 117)⟩,⟨Z1512,Z3632,(R (R (R Z6849 u40 40) u68 68) u104 104),Z1512⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z4737 u90 90),(R (R Z7595 u98 98) u118 118),(R u108 (R u106 Z2271 106) 108)⟩⟩⟩,⟨⟨⟨Z158,Z2352,Z4911,(R (R (R Z7734 u40 40) u98 98) u104 104)⟩,⟨(R u15 Z728 15),(R u127 Z3051 127),(R Z5221 u84 84),(R u15 Z728 15)⟩,⟨Z1259,Z3328,(R (R Z5416 u22 22) u86 86),Z1259⟩,⟨(R Z1630 u24 24),Z3760,(R (R (R (R Z7019 u40 40) u70 70) u104 104) u116 116),(R Z1630 u24 24)⟩⟩,⟨⟨(R u79 Z346 79),Z2454,(R (R Z4949 u22 22) u86 86),(R (R (R (R Z7830 u40 40) u104 104) u116 116) u118 118)⟩,⟨(R u15 Z764 15),Z3194,(R (R Z5316 u22 22) u86 86),(R u15 Z764 15)⟩,⟨Z1389,Z3452,(R (R (R Z6640 u40 40) u104 104) u110 110),Z1389⟩,⟨(R (R Z1812 u97 97) u115 115),Z3830,(R (R (R (R Z7154 u40 40) u74 74) u104 104) u110 110),(R (R Z1812 u97 97) u115 115)⟩⟩,⟨⟨(R u15 Z524 15),(R Z2671 u50 50),(R (R Z5077 u22 22) u86 86),(R u15 Z524 15)⟩,⟨Z917,(R u127 Z3249 127),(R (R Z5348 u22 22) u86 86),Z917⟩,⟨Z1478,Z3557,(R Z6784 u68 68),Z1478⟩,⟨Z1942,Z3875,(R (R (R Z7446 u40 40) u98 98) u104 104),Z1942⟩⟩,⟨⟨(R u79 Z660 79),Z2859,(R Z5164 u102 102),(R u79 Z660 79)⟩,⟨(R Z1154 u24 24),(R u63 Z3274 63),(R (R Z5374 u22 22) u86 86),(R Z1154 u24 24)⟩,⟨Z1529,Z3639,(R (R (R (R Z6867 u40 40) u68 68) u104 104) u118 118),Z1529⟩,⟨(R u108 Z2277 108),(R (R (R Z4768 u22 22) u84 84) u86 86),(R (R (R Z7617 u40 40) u104 104) u122 122),(R u108 Z2277 108)⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),Z2362,(R (R Z4928 u84 84) u102 102),(R (R Z7746 u98 98) u118 118)⟩,⟨(R u79 Z742 79),(R (R Z3095 u28 28) u44 44),(R Z5265 u84 84),(R u79 Z742 79)⟩,⟨(R (R (R (R Z1286 u73 73) u81 81) u90 90) u121 121),Z3380,Z5671,(R (R (R (R Z1286 u73 73) u81 81) u90 90) u121 121)⟩,⟨(R u88 Z1650 88),Z3764,(R Z7057 u74 74),(R u88 Z1650 88)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z2479 u40 40) u44 44),(R (R (R Z5057 u22 22) u84 84) u86 86),(R (R Z377 u24 24) u40 40)⟩,⟨(R u15 Z768 15),Z3201,(R (R (R Z5328 u22 22) u86 86) u90 90),(R u15 Z768 15)⟩,⟨Z1426,Z3467,(R (R (R Z6651 u40 40) u104 104) u122 122),Z1426⟩,⟨Z1818,Z3847,(R (R Z7300 u40 40) u104 104),Z1818⟩⟩,⟨⟨Z565,(R (R Z2776 u22 22) u50 50),(R (R Z5084 u22 22) u86 86),Z565⟩,⟨(R (R (R (R Z966 u67 67) u81 81) u84 84) u115 115),(R u127 Z3254 127),(R (R Z5353 u22 22) u86 86),(R (R (R (R Z966 u67 67) u81 81) u84 84) u115 115)⟩,⟨Z1497,Z3593,(R (R Z6829 u68 68) u98 98),Z1497⟩,⟨(R Z2001 u40 40),Z3881,(R (R (R Z7471 u40 40) u104 104) u116 116),(R Z2001 u40 40)⟩⟩,⟨⟨Z689,(R (R Z2884 u24 24) u40 40),(R (R (R Z5195 u22 22) u84 84) u86 86),Z689⟩,⟨(R u88 Z1161 88),(R u127 Z3294 127),(R (R Z5381 u22 22) u86 86),(R u88 Z1161 88)⟩,⟨(R (R Z1547 u86 86) u90 90),Z3680,(R (R (R (R Z6894 u40 40) u70 70) u74 74) u104 104),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u108 (R u106 Z2281 106) 108),(R (R Z4786 u22 22) u86 86),(R (R (R (R Z7671 u28 28) u40 40) u104 104) u118 118),(R u108 (R u106 Z2281 106) 108)⟩⟩⟩,⟨⟨⟨Z262,(R Z2369 u42 42),(R Z4935 u84 84),(R (R (R Z7764 u98 98) u110 110) u118 118)⟩,⟨(R u79 Z748 79),(R (R Z3119 u116 116) u122 122),(R Z5276 u84 84),(R u79 Z748 79)⟩,⟨Z1307,Z3399,(R Z5807 u102 102),Z1307⟩,⟨(R (R Z1735 u2 2) u50 50),Z3794,(R (R (R (R Z7111 u28 28) u40 40) u74 74) u104 104),(R (R Z1735 u2 2) u50 50)⟩⟩,⟨⟨(R u1 Z408 1),(R u49 Z2597 49),(R Z5069 u84 84),(R u1 Z408 1)⟩,⟨(R u79 Z788 79),(R (R (R Z3228 u110 110) u118 118) u122 122),(R (R (R Z5335 u22 22) u86 86) u90 90),(R u79 Z788 79)⟩,⟨(R (R Z1441 u84 84) u90 90),Z3506,(R (R (R Z6728 u68 68) u70 70) u116 116),(R (R Z1441 u84 84) u90 90)⟩,⟨Z1834,Z3860,(R Z7352 u122 122),Z1834⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R u63 Z2808 63),(R Z5105 u90 90),(R (R Z591 u28 28) u44 44)⟩,⟨(R (R (R Z996 u18 18) u24 24) u28 28),(R u63 Z3265 63),(R (R (R Z5364 u22 22) u86 86) u102 102),(R (R (R Z996 u18 18) u24 24) u28 28)⟩,⟨Z1503,Z3617,(R (R Z6839 u68 68) u98 98),Z1503⟩,⟨(R (R Z2212 u41 41) u44 44),(R (R Z4199 u84 84) u90 90),(R (R Z7581 u40 40) u104 104),(R (R Z2212 u41 41) u44 44)⟩⟩,⟨⟨Z695,Z2966,(R (R (R (R Z5199 u22 22) u84 84) u86 86) u102 102),Z695⟩,⟨(R u88 Z1217 88),(R u127 Z3298 127),(R (R Z5395 u22 22) u86 86),(R u88 Z1217 88)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z3688,(R (R (R Z6985 u40 40) u70 70) u104 104),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u108 Z2285 108),(R (R Z4793 u22 22) u86 86),(R (R Z7694 u98 98) u116 116),(R u108 Z2285 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R u105 Z2340 105),(R Z4816 u90 90),(R (R (R Z7717 u40 40) u104 104) u122 122)⟩,⟨(R (R (R Z722 u70 70) u74 74) u110 110),(R u63 Z3025 63),(R (R (R Z5205 u22 22) u84 84) u86 86),(R (R (R Z722 u70 70) u74 74) u110 110)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z3319,(R (R Z5413 u22 22) u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z3756,(R (R Z7006 u70 70) u116 116),(R u127 (R u79 Z1598 79) 127)⟩⟩,⟨⟨(R u15 Z320 15),(R u127 (R u79 Z2437 79) 127),(R (R (R Z4943 u22 22) u86 86) u102 102),(R (R Z7794 u116 116) u118 118)⟩,⟨(R u15 Z760 15),(R u127 Z3166 127),(R Z5311 u84 84),(R u15 Z760 15)⟩,⟨Z1370,Z3434,(R (R (R Z6467 u28 28) u40 40) u104 104),Z1370⟩,⟨Z1773,Z3823,(R (R (R Z7134 u74 74) u98 98) u116 116),Z1773⟩⟩,⟨⟨(R (R Z484 u2 2) u42 42),Z2666,(R (R (R Z5074 u22 22) u86 86) u90 90),(R (R Z484 u2 2) u42 42)⟩,⟨(R u49 (R u1 Z827 1) 49),(R u63 Z3241 63),(R (R Z5341 u22 22) u86 86),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1452,Z3536,(R (R (R Z6745 u68 68) u74 74) u116 116),Z1452⟩,⟨Z1930,Z3868,(R (R (R Z7427 u28 28) u40 40) u104 104),Z1930⟩⟩,⟨⟨(R u15 Z634 15),(R u127 Z2840 127),Z5156,(R u15 Z634 15)⟩,⟨(R (R (R (R Z1074 u69 69) u81 81) u86 86) u117 117),(R u63 Z3271 63),(R (R Z5371 u22 22) u86 86),(R (R (R (R Z1074 u69 69) u81 81) u86 86) u117 117)⟩,⟨Z1513,Z3633,(R (R Z6854 u68 68) u118 118),Z1513⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z4751 u84 84),(R (R (R Z7614 u40 40) u104 104) u110 110),(R u108 (R u106 Z2272 106) 108)⟩⟩⟩,⟨⟨⟨Z159,Z2356,(R (R (R Z4921 u22 22) u84 84) u86 86),(R (R Z7739 u98 98) u118 118)⟩,⟨(R u15 Z731 15),(R u127 Z3063 127),(R (R Z5225 u84 84) u90 90),(R u15 Z731 15)⟩,⟨Z1260,Z3352,(R (R Z5417 u22 22) u86 86),Z1260⟩,⟨(R (R Z1631 u24 24) u28 28),Z3761,(R (R (R (R Z7020 u40 40) u70 70) u104 104) u118 118),(R (R Z1631 u24 24) u28 28)⟩⟩,⟨⟨Z353,(R (R Z2476 u40 40) u44 44),(R (R Z4950 u22 22) u86 86),(R (R (R (R Z7831 u40 40) u104 104) u116 116) u122 122)⟩,⟨(R u15 Z765 15),Z3195,(R (R Z5317 u22 22) u86 86),(R u15 Z765 15)⟩,⟨Z1390,Z3458,(R (R (R Z6645 u40 40) u104 104) u118 118),Z1390⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z3831,(R (R (R (R Z7155 u40 40) u74 74) u104 104) u116 116),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩⟩,⟨⟨(R u15 Z531 15),(R u49 Z2707 49),(R (R Z5078 u22 22) u86 86),(R u15 Z531 15)⟩,⟨Z922,(R u127 Z3250 127),(R (R Z5349 u22 22) u86 86),Z922⟩,⟨Z1482,Z3572,(R (R (R Z6786 u40 40) u68 68) u104 104),Z1482⟩,⟨Z1943,Z3878,(R (R Z7450 u98 98) u116 116),Z1943⟩⟩,⟨⟨Z671,(R Z2880 u40 40),Z5190,Z671⟩,⟨(R u88 Z1156 88),(R u127 Z3291 127),(R (R Z5378 u22 22) u86 86),(R u88 Z1156 88)⟩,⟨Z1530,Z3641,(R (R (R (R Z6868 u40 40) u68 68) u104 104) u122 122),Z1530⟩,⟨(R u108 Z2278 108),(R (R Z4770 u84 84) u90 90),(R (R (R Z7636 u28 28) u40 40) u104 104),(R u108 Z2278 108)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z2363,(R Z4931 u84 84),(R (R (R (R Z7751 u40 40) u98 98) u104 104) u116 116)⟩,⟨(R u79 Z743 79),(R (R Z3096 u28 28) u44 44),(R Z5266 u84 84),(R u79 Z743 79)⟩,⟨Z1294,Z3394,Z5714,Z1294⟩,⟨Z1655,Z3765,(R (R (R Z7075 u40 40) u74 74) u104 104),Z1655⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z2504 u104 104) u110 110),(R Z5062 u84 84),(R (R Z378 u24 24) u40 40)⟩,⟨(R u79 Z785 79),(R (R (R Z3224 u110 110) u118 118) u122 122),(R (R (R Z5329 u22 22) u86 86) u90 90),(R u79 Z785 79)⟩,⟨Z1427,Z3498,(R (R (R Z6721 u68 68) u70 70) u98 98),Z1427⟩,⟨Z1821,Z3848,Z7321,Z1821⟩⟩,⟨⟨Z567,(R (R Z2778 u22 22) u50 50),(R (R Z5085 u22 22) u86 86),Z567⟩,⟨(R (R (R (R Z967 u67 67) u81 81) u84 84) u115 115),(R u127 Z3255 127),(R (R Z5360 u22 22) u86 86),(R (R (R (R Z967 u67 67) u81 81) u84 84) u115 115)⟩,⟨Z1499,Z3613,(R Z6830 u68 68),Z1499⟩,⟨(R Z2002 u40 40),Z3885,(R (R (R Z7472 u40 40) u104 104) u118 118),(R Z2002 u40 40)⟩⟩,⟨⟨Z690,(R (R Z2885 u24 24) u40 40),(R (R (R Z5196 u22 22) u84 84) u86 86),Z690⟩,⟨(R u88 Z1162 88),(R u127 Z3295 127),(R (R (R Z5387 u22 22) u86 86) u102 102),(R u88 Z1162 88)⟩,⟨(R (R Z1548 u86 86) u90 90),Z3683,(R (R (R Z6925 u40 40) u70 70) u104 104),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R (R Z4787 u22 22) u86 86),(R (R (R Z7686 u28 28) u116 116) u122 122),(R u108 (R u106 Z2282 106) 108)⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u22 22),(R u63 (R u15 Z2411 15) 63),(R Z4936 u84 84),(R (R (R Z7766 u98 98) u116 116) u118 118)⟩,⟨(R u79 Z750 79),(R u63 Z3128 63),(R Z5300 u84 84),(R u79 Z750 79)⟩,⟨Z1341,Z3412,(R Z5810 u102 102),Z1341⟩,⟨(R (R (R Z1736 u2 2) u42 42) u50 50),Z3799,(R (R (R Z7121 u40 40) u74 74) u104 104),(R (R (R Z1736 u2 2) u42 42) u50 50)⟩⟩,⟨⟨(R u1 Z411 1),(R u49 Z2598 49),(R Z5070 u84 84),(R u1 Z411 1)⟩,⟨(R u79 Z789 79),(R (R (R Z3229 u110 110) u118 118) u122 122),(R (R (R Z5336 u22 22) u86 86) u90 90),(R u79 Z789 79)⟩,⟨(R (R Z1442 u84 84) u90 90),Z3510,(R (R Z6735 u68 68) u74 74),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z1843 u40 40) u44 44),Z3861,(R (R (R Z7355 u40 40) u98 98) u104 104),(R (R Z1843 u40 40) u44 44)⟩⟩,⟨⟨(R u108 Z610 108),(R u63 Z2814 63),(R (R Z5106 u90 90) u102 102),(R u108 Z610 108)⟩,⟨(R Z1046 u22 22),(R u63 Z3266 63),(R (R Z5365 u22 22) u86 86),(R Z1046 u22 22)⟩,⟨Z1506,Z3618,(R (R (R (R Z6841 u40 40) u68 68) u98 98) u104 104),Z1506⟩,⟨(R Z2214 u44 44),(R (R Z4269 u22 22) u86 86),(R Z7585 u116 116),(R Z2214 u44 44)⟩⟩,⟨⟨(R (R Z718 u70 70) u74 74),Z2978,(R (R (R Z5200 u22 22) u84 84) u86 86),(R (R Z718 u70 70) u74 74)⟩,⟨(R u88 Z1218 88),(R u127 Z3299 127),(R (R Z5404 u22 22) u86 86),(R u88 Z1218 88)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z3716,(R (R Z6992 u70 70) u98 98),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u108 Z2286 108),(R (R Z4795 u22 22) u86 86),(R (R Z7695 u98 98) u118 118),(R u108 Z2286 108)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11552 ok11552)
