import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s37452 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 891802890870751240) (lf 57349)) (node (lf 15100813457) (lf 5756068777307456864272) (lf 7453313358275015016484) (lf 15100813457)) (node (lf 118211393151111) (lf 1135024762163740716) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584194605) (lf 1004396185324437524) (lf 7584194605) (lf 7584194605))) (node (node (lf 5033287691) (lf 3416479) (lf 6789068428839538032652) (lf 5033287691)) (node (lf 11068532865973856059428) (lf 8265069165716397735952) (lf 7231952432688632627242) (lf 11068532865973856059428)) (node (lf 999912930287337614) (lf 1135043453861691444) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8121147447) (lf 1004400584578973734) (lf 8121147447) (lf 8121147447))) (node (node (lf 7748434236364146507923) (lf 900827138327379996) (lf 7305793435686459179020) (lf 7748434236364146507923)) (node (lf 93089501971846011145191444) (lf 1080947480969347096) (lf 7453331383668640809016) (lf 93089501971846011145191444)) (node (lf 53332287348809) (lf 9298140907827865796680) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249050861) (lf 101161445818424) (lf 17249050861) (lf 17249050861))) (node (node (lf 33537050976269) (lf 1116992774085738550) (lf 6936804515414115024916) (lf 33537050976269)) (node (lf 33539064504349) (lf 8043681221830785957916) (lf 1062957271447568452) (lf 33539064504349)) (node (lf 1892515) (lf 107758515421192) (lf 1892515) (lf 1892515)) (node (lf 3326217) (lf 122609103339594) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1204363) (lf 3293523) (lf 93465468026888) (lf 1204363)) (node (lf 10773348923200854310916) (lf 7379400270195359711248) (lf 882795693897973796) (lf 10773348923200854310916)) (node (lf 5973286981) (lf 8265042160611307880494) (lf 5973286981) (lf 5973286981)) (node (lf 16175194347) (lf 105013293285396) (lf 16175194347) (lf 16175194347))) (node (node (lf 3020038157) (lf 89619861766160) (lf 7453223273088327909388) (lf 3020038157)) (node (lf 96218744414351) (lf 702645109048705048) (lf 8707746001783609655338) (lf 96218744414351)) (node (lf 598033) (lf 9150593966940080570422) (lf 598033) (lf 598033)) (node (lf 66528306077753) (lf 1062940778773078054) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1237015) (lf 100060054863916) (lf 8707773006888699510796) (lf 1237015)) (node (lf 9076653869361651925158) (lf 8043744270026546003992) (lf 7748542339243313807416) (lf 9076653869361651925158)) (node (lf 12765696389844703002650) (lf 9150593980134220103758) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 909407) (lf 1004418178241675324) (lf 909407) (lf 909407))) (node (node (lf 103914654638221) (lf 123158389325888) (lf 7748515297854340235284) (lf 103914654638221)) (node (lf 12685099164) (lf 9298275991627431346204) (lf 1098989367538286666) (lf 12685099164)) (node (lf 7852564517) (lf 129757338238984) (lf 7852564517) (lf 7852564517)) (node (lf 3359007) (lf 1099000918718709842) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630814725) (lf 3490145) (lf 1062950674377408520) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 819734300642934800) (lf 1062939679261524004) (lf 8486322024707295297670)) (node (lf 1663051) (lf 1008908577555300404) (lf 1663051) (lf 1663051)) (node (lf 7986896979) (lf 860285396368900132) (lf 7986896979) (lf 7986896979))) (node (node (lf 3154239495) (lf 878287699444989976) (lf 7231889365801174908940) (lf 3154239495)) (node (lf 92484965266054652776169490) (lf 1134990677302935576) (lf 7453313365971596410930) (lf 92484965266054652776169490)) (node (lf 16309215443) (lf 1080973869248479296) (lf 16309215443) (lf 16309215443)) (node (lf 8389615707) (lf 1062954526829281322) (lf 8389615707) (lf 8389615707))) (node (node (lf 13745439023113) (lf 95668450885678) (lf 7231862348601457147924) (lf 13745439023113)) (node (lf 11511308765289750364184) (lf 837755296490553372) (lf 7453376421863937851452) (lf 11511308765289750364184)) (node (lf 2072733) (lf 9150666044325327929434) (lf 2072733) (lf 2072733)) (node (lf 9445859000902036996286) (lf 945863686705791044) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 86441664369572614215221262) (lf 1080973874818842696) (lf 1098959680724336660) (lf 86441664369572614215221262)) (node (lf 96718788228421268288241696) (lf 837769590141796396) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911047) (lf 801717705861644300) (lf 16040911047) (lf 16040911047)) (node (lf 3244331) (lf 1099008059235991647) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11208351879) (lf 3539313) (lf 108858631045128) (lf 11208351879)) (node (lf 837765199679471754) (lf 9297996761853464100880) (lf 8707691956389057855526) (lf 837765199679471754)) (node (lf 7315480645) (lf 1135017065582231604) (lf 7315480645) (lf 7315480645)) (node (lf 68727329415221) (lf 1004418176631062564) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 9731956877) (lf 1008913529116033048) (lf 7231952416195958210572) (lf 9731956877)) (node (lf 33538661834789) (lf 6863008534118911098904) (lf 9002893911361545863218) (lf 33538661834789)) (node (lf 1761367) (lf 1117024657037197376) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 105015306682418) (lf 2072701) (lf 2072701))) (node (node (lf 3959660571) (lf 123156241842228) (lf 6789167512429386874900) (lf 3959660571)) (node (lf 138001394393259) (lf 1134992876326256668) (lf 7748524331441874059332) (lf 138001394393259)) (node (lf 876645) (lf 122604941836296) (lf 876645) (lf 876645)) (node (lf 17248952545) (lf 1004413780866187334) (lf 17248952545) (lf 17248952545))) (node (node (lf 1318945) (lf 1135024766928781398) (lf 765702103586127908) (lf 1318945)) (node (lf 15369543813) (lf 131948912050220) (lf 15369543813) (lf 15369543813)) (node (lf 7315742763) (lf 105012756414476) (lf 7315742763) (lf 7315742763)) (node (lf 3424567) (lf 801722100888010760) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 155655) (lf 3342661) (lf 90166933094408) (lf 155655)) (node (lf 319523) (lf 684626312492679184) (lf 9002839860469435924516) (lf 319523)) (node (lf 8486466154191170060422) (lf 1135030259721961516) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104396091627) (lf 1004403881905946644) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10403029131) (lf 3383707) (lf 7748299120674179547148) (lf 10403029131)) (node (lf 25841409253391) (lf 8043744265628499492880) (lf 8707691958588081111082) (lf 25841409253391)) (node (lf 647241) (lf 927841584031465526) (lf 647241) (lf 647241)) (node (lf 16712130775) (lf 1004406082137194534) (lf 16712130775) (lf 16712130775))) (node (node (lf 10182836931263069331474) (lf 1008913529384468508) (lf 882782499758440460) (lf 10182836931263069331474)) (node (lf 31339772796967) (lf 7896107267041817853976) (lf 9002857885863061717048) (lf 31339772796967)) (node (lf 48934106505241) (lf 9150666034429723279432) (lf 48934106505241) (lf 48934106505241)) (node (lf 139104664527037) (lf 1062954527768805432) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10478020867438799962124) (lf 900827140340645946) (lf 828743701202665492) (lf 10478020867438799962124)) (node (lf 68723570860061) (lf 9298059818845317169180) (lf 9002920943954426413126) (lf 68723570860061)) (node (lf 1990851) (lf 111063492804616) (lf 1990851) (lf 1990851)) (node (lf 3440913) (lf 1098989367538212938) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1597587) (lf 3178841) (lf 846774590507466760) (lf 1597587)) (node (lf 125355399856260) (lf 79168327221264) (lf 7748524313849688014884) (lf 125355399856260)) (node (lf 48933166948361) (lf 8265105211006091182126) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911055) (lf 81370840555540) (lf 16040911055) (lf 16040911055))) (node (node (lf 86321394720901) (lf 89619861864464) (lf 8707601870102859120652) (lf 86321394720901)) (node (lf 1974447) (lf 8855139800492854706200) (lf 909820589123387434) (lf 1974447)) (node (lf 7584096329) (lf 1008908577555349562) (lf 7584096329) (lf 7584096329)) (node (lf 113643749955258445950943288) (lf 860285396771553322) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5838921751) (lf 109962102112300) (lf 9002956940865608237068) (lf 5838921751)) (node (lf 1515577) (lf 9298122867041077215256) (lf 101162049798200) (lf 1515577)) (node (lf 16846119115) (lf 8265123247394833252438) (lf 16846119115) (lf 16846119115)) (node (lf 2105583) (lf 105015977771068) (lf 2105583) (lf 2105583))) (node (node (lf 10537312397) (lf 136352529055808) (lf 9002893894868871446548) (lf 10537312397)) (node (lf 138551150198940) (lf 900815587817930796) (lf 1099008059235991640) (lf 138551150198940)) (node (lf 15906676901) (lf 860268902083624972) (lf 15906676901) (lf 15906676901)) (node (lf 3178789) (lf 129755190755416) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074183301) (lf 3260771) (lf 909830483788398600) (lf 11074183301)) (node (lf 1515685) (lf 963849490866274320) (lf 7453250308979743342630) (lf 1515685)) (node (lf 99740291233317385788735498) (lf 109955995140148) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577896691) (lf 860290893927120932) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731956871) (lf 107212584681496) (lf 765688908372852748) (lf 9731956871)) (node (lf 102816619585683) (lf 8264925054926368129048) (lf 8707691962986127622194) (lf 102816619585683)) (node (lf 8929206034056095482002) (lf 1008919572671742016) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255266875) (lf 860288695843356722) (lf 8255266875) (lf 8255266875))) (node (node (lf 48932092846089) (lf 963865988708352046) (lf 738671709728833556) (lf 48932092846089)) (node (lf 16711622809) (lf 963856087935975452) (lf 7748542341442337062972) (lf 16711622809)) (node (lf 778331) (lf 9298276029010826690656) (lf 778331) (lf 778331)) (node (lf 8658067553) (lf 107758515585092) (lf 8658067553) (lf 8658067553))) (node (node (lf 1564833) (lf 1135017070347386952) (lf 6936723459416915230756) (lf 1564833)) (node (lf 565315) (lf 1080963973643681836) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 860290892316508172) (lf 15503777959) (lf 15503777959)) (node (lf 3457325) (lf 765688905285599240) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13356032135) (lf 3342709) (lf 1098989367538040840) (lf 13356032135)) (node (lf 8633913991695749628042) (lf 1080943082922835984) (lf 9002857875967457067046) (lf 8633913991695749628042)) (node (lf 565261) (lf 1135020364117164084) (lf 565261) (lf 565261)) (node (lf 13724918087124272316468) (lf 105014367158308) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 3422724115) (lf 1134996726496591896) (lf 828739303156154380) (lf 3422724115)) (node (lf 64324987412517) (lf 7896026202248525037592) (lf 909824987169898546) (lf 64324987412517)) (node (lf 48934106488855) (lf 8265069196502723313736) (lf 48934106488855) (lf 48934106488855)) (node (lf 114852675792889672658419772) (lf 1062972119552196658) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10537361555) (lf 138546787147828) (lf 765693307493105684) (lf 10537361555)) (node (lf 138001260044443) (lf 7600896313666168111132) (lf 9002902928456405270596) (lf 138001260044443)) (node (lf 843843) (lf 90166329114632) (lf 843843) (lf 843843)) (node (lf 3195139) (lf 122608834773062) (lf 3195139) (lf 3195139))) (node (node (lf 6509830173) (lf 1117012567442522202) (lf 6936777502612443775012) (lf 6509830173)) (node (lf 47834057990151) (lf 963880277192015916) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906726091) (lf 76972794044428) (lf 15906726091) (lf 15906726091)) (node (lf 3391803) (lf 891794094777597960) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138821) (lf 3162443) (lf 91265370996744) (lf 1138821)) (node (lf 1368227) (lf 8264825971336519286800) (lf 846766895805202468) (lf 1368227)) (node (lf 48933166964805) (lf 837765192095268910) (lf 48933166964805) (lf 48933166964805)) (node (lf 131957302051044) (lf 882810540257738772) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 13624270987) (lf 10939293740) (lf 9002677717688710758412) (lf 13624270987)) (node (lf 11142328850567594852366) (lf 8855419019271705673744) (lf 846770195413827626) (lf 11142328850567594852366)) (node (lf 6510207049) (lf 1116992771199598646) (lf 6510207049) (lf 6510207049)) (node (lf 16577781975) (lf 1004411579695415334) (lf 16577781975) (lf 16577781975))) (node (node (lf 86321931657363) (lf 1116999920441557020) (lf 7748524300655548481548) (lf 86321931657363)) (node (lf 93696104730989123407757334) (lf 9150485864056349065240) (lf 882806687940509752) (lf 93696104730989123407757334)) (node (lf 66526963769369) (lf 8265105228598277226574) (lf 66526963769369) (lf 66526963769369)) (node (lf 1056891) (lf 1099000916973879352) (lf 1056891) (lf 1056891))) (node (node (lf 103914386186389) (lf 1080966176089964602) (lf 7231970434992514236436) (lf 103914386186389)) (node (lf 35738221912093) (lf 9150512887853136592924) (lf 1062958370959196230) (lf 35738221912093)) (node (lf 7315726437) (lf 122609640030216) (lf 7315726437) (lf 7315726437)) (node (lf 3277077) (lf 122609640079442) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409359877) (lf 3342681) (lf 1062947375842476040) (lf 1409359877)) (node (lf 10846928735012479320070) (lf 927820693310373904) (lf 9002902910864219226148) (lf 10846928735012479320070)) (node (lf 7047028745) (lf 100059853537332) (lf 7047028745) (lf 7047028745)) (node (lf 7584194665) (lf 1062972117538930708) (lf 7584194665) (lf 7584194665))) (node (node (lf 85771571798154) (lf 927831143100301328) (lf 6789149493632830849036) (lf 85771571798154)) (node (lf 1466419) (lf 819738698689380376) (lf 93465468403754) (lf 1466419)) (node (lf 12396716473472877395984) (lf 8265042167208377647162) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 141303956283577) (lf 882798991828877354) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14429659287) (lf 123156241842220) (lf 1062926485121990668) (lf 14429659287)) (node (lf 35737953558553) (lf 9298140881439586730008) (lf 9003074058645175894072) (lf 35737953558553)) (node (lf 16980386011) (lf 8855446079352376918102) (lf 16980386011) (lf 16980386011)) (node (lf 2056431) (lf 1098983325056270396) (lf 2056431) (lf 2056431))) (node (node (lf 270363) (lf 927851487487967304) (lf 7748542319452104507412) (lf 270363)) (node (lf 516155) (lf 109955995041836) (lf 516155) (lf 516155)) (node (lf 1099008066820014244) (lf 738667311078342668) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3309861) (lf 134148203995224) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1105927) (lf 3211625) (lf 1062952873400696840) (lf 1105927)) (node (lf 25841543503883) (lf 1116971880478572560) (lf 6936777503711955402790) (lf 25841543503883)) (node (lf 1053962173398212802) (lf 136347495432244) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16577880275) (lf 1004410480049553444) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222791) (lf 89620398735384) (lf 6789203536828359393292) (lf 11745222791)) (node (lf 1089973376620322978) (lf 83567179104280) (lf 846774592386596914) (lf 1089973376620322978)) (node (lf 16443400389) (lf 1008923970718318656) (lf 16443400389) (lf 16443400389)) (node (lf 16980599003) (lf 882810542271004722) (lf 16980599003) (lf 16980599003))) (node (node (lf 101715631349909) (lf 1080971124630487086) (lf 6567788569145960087572) (lf 101715631349909)) (node (lf 67624059232299) (lf 1116978477548273692) (lf 945859282820808764) (lf 67624059232299)) (node (lf 1827035) (lf 122606687084582) (lf 1827035) (lf 1827035)) (node (lf 8658034753) (lf 122608700686404) (lf 8658034753) (lf 8658034753))) (node (node (lf 1564827) (lf 1080977171206242382) (lf 9002758795676143108132) (lf 1564827)) (node (lf 1614019) (lf 927843783054671916) (lf 1614019) (lf 1614019)) (node (lf 66528037642313) (lf 882782499154460684) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162419) (lf 882782497342062600) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9740205138888510980100) (lf 3449251) (lf 134148203937800) (lf 9740205138888510980100)) (node (lf 33538124898317) (lf 7896107262643771342864) (lf 909818390100131878) (lf 33538124898317)) (node (lf 1695823) (lf 1135024762163740724) (lf 1695823) (lf 1695823)) (node (lf 16712114419) (lf 1062939679261450276) (lf 16712114419) (lf 16712114419))) (node (node (lf 5570453523) (lf 783715955829489692) (lf 7231970430594467725324) (lf 5570453523)) (node (lf 64325524332597) (lf 9150404799263056248856) (lf 9002956961756329164850) (lf 64325524332597)) (node (lf 103367511432038939215052822) (lf 8043744296414825070664) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 14020102025498824900668) (lf 1004406083345154104) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 12550627475) (lf 100066497396790) (lf 6936777493816350752788) (lf 12550627475)) (node (lf 9224227824150619963546) (lf 9297996768450533867548) (lf 8707773037675025088580) (lf 9224227824150619963546)) (node (lf 1892581) (lf 105014769303560) (lf 1892581) (lf 1892581)) (node (lf 3318163) (lf 1098987173548294214) (lf 3318163) (lf 3318163))) (node (node (lf 4362346513) (lf 1080987068958376032) (lf 7748434241857140441124) (lf 4362346513)) (node (lf 98531217785703672605851654) (lf 1117002666804314156) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846250187) (lf 1062972117002059788) (lf 16846250187) (lf 16846250187)) (node (lf 3350935) (lf 1062930883167813640) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3293521) (lf 891806189405683720) (lf 1138823)) (node (lf 29140078338053) (lf 702640709660016656) (lf 7305793448880598712356) (lf 29140078338053)) (node (lf 4899528713) (lf 6863008546213539004462) (lf 4899528713) (lf 4899528713)) (node (lf 1957999) (lf 909808494965243924) (lf 1957999) (lf 1957999))) (node (node (lf 7453250302387237781643) (lf 734172510832263184) (lf 6789140486433576091660) (lf 7453250302387237781643)) (node (lf 16040452267) (lf 9150666003643397701648) (lf 7453367404769078444074) (lf 16040452267)) (node (lf 6510206993) (lf 9150485880549023481910) (lf 6510206993) (lf 6510206993)) (node (lf 2039929) (lf 122606687289382) (lf 2039929) (lf 2039929))) (node (node (lf 10537345173) (lf 10939170860) (lf 9002902897670079692812) (lf 10537345173)) (node (lf 101717107859607) (lf 8265069170114444247064) (lf 7453376419664914595896) (lf 101717107859607)) (node (lf 12691900403601495359512) (lf 8855419053356566134862) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1007711) (lf 891817742196850748) (lf 1007711) (lf 1007711))) (node (node (lf 12684861595) (lf 113260637044800) (lf 846758100785922068) (lf 12684861595)) (node (lf 68723570810925) (lf 9150548916650155622428) (lf 111057654448202) (lf 68723570810925)) (node (lf 7852630117) (lf 6980100104) (lf 7852630117) (lf 7852630117)) (node (lf 3490073) (lf 1062964968028889170) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483134469) (lf 3490139) (lf 891813885987192840) (lf 2483134469)) (node (lf 12282355879) (lf 1134986279256424464) (lf 9002920925262728740900) (lf 12282355879)) (node (lf 13490503876) (lf 1116992771199516724) (lf 13490503876) (lf 13490503876)) (node (lf 140753663541484) (lf 860278799299035172) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 3154255887) (lf 1080953530431176720) (lf 9002758782482003574796) (lf 3154255887)) (node (lf 32439150206995) (lf 963853888912719896) (lf 9003074050948594499626) (lf 32439150206995)) (node (lf 12470404365078690807826) (lf 927851479636181056) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 136905708437688) (lf 909832139498405930) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14429642887) (lf 136352529055788) (lf 6272631656766815633428) (lf 14429642887)) (node (lf 66524816023605) (lf 9150666008041444212760) (lf 882808886963765308) (lf 66524816023605)) (node (lf 16980336797) (lf 9298276023513268551766) (lf 16980336797) (lf 16980336797)) (node (lf 2023647) (lf 909834889686761540) (lf 2023647) (lf 2023647))) (node (node (lf 221199) (lf 981894683016511560) (lf 81370840498196) (lf 221199)) (node (lf 1564855) (lf 123151745187884) (lf 1564855) (lf 1564855)) (node (lf 7047274567) (lf 860280996711710732) (lf 7047274567) (lf 7047274567)) (node (lf 3260711) (lf 129757338239080) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4764803079) (lf 3244397) (lf 107759119400968) (lf 4764803079)) (node (lf 58827831894059) (lf 8264961079325340647440) (lf 9002812839971183280166) (lf 58827831894059)) (node (lf 8634058124478159274122) (lf 981894675969933364) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16309182643) (lf 909817291058266148) (lf 16309182643) (lf 16309182643))) (node (node (lf 1187857) (lf 927848735823216664) (lf 801717705391882252) (lf 1187857)) (node (lf 33538930286643) (lf 1008889885857579032) (lf 7305793456577180106802) (lf 33538930286643)) (node (lf 1613973) (lf 1117012562409111616) (lf 1613973) (lf 1613973)) (node (lf 16846250203) (lf 1004411580500721714) (lf 16846250203) (lf 16846250203))) (node (node (lf 101165338640532) (lf 109964249595956) (lf 747678907909849108) (lf 101165338640532)) (node (lf 103916399648939) (lf 900805692213329948) (lf 1062952873401057340) (lf 103916399648939)) (node (lf 8657838169) (lf 129755190755423) (lf 8657838169) (lf 8657838169)) (node (lf 17249050865) (lf 1098986074036666436) (lf 17249050865) (lf 17249050865))) (node (node (lf 1826967) (lf 1008923975214694486) (lf 7231889378995314442276) (lf 1826967)) (node (lf 1613893) (lf 109955995140140) (lf 1613893) (lf 1613893)) (node (lf 13282196226605860044872) (lf 909804096918732812) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3326259) (lf 1062926485121237000) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1138699) (lf 3187075) (lf 6051198665889813790732) (lf 1138699)) (node (lf 59927477723173) (lf 9150485859658302554128) (lf 6936777505910978658346) (lf 59927477723173)) (node (lf 43435743043599) (lf 1117015860944044084) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980549861) (lf 1099000915631702052) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161191059) (lf 878301993364799516) (lf 846753701665669132) (lf 14161191059)) (node (lf 33538661720085) (lf 927825091357048856) (lf 1062947375842918450) (lf 33538661720085)) (node (lf 999917328870719638) (lf 9298122893429356281928) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980598973) (lf 1004411580903374904) (lf 16980598973) (lf 16980598973))) (node (node (lf 14698373275) (lf 981884785264377910) (lf 801722103438393364) (lf 14698373275)) (node (lf 35738222026797) (lf 1080949679992602652) (lf 9002956971651933814852) (lf 35738222026797)) (node (lf 1876131) (lf 122607894986760) (lf 1876131) (lf 1876131)) (node (lf 3211529) (lf 111057050468426) (lf 3211529) (lf 3211529))) (node (node (lf 10805813393) (lf 1135039058432458864) (lf 9002812838871671652388) (lf 10805813393)) (node (lf 113812943986823) (lf 1135020364117164076) (lf 113812943986823) (lf 113812943986823)) (node (lf 1941613) (lf 860277698713649172) (lf 1941613) (lf 1941613)) (node (lf 3473729) (lf 801730896981164040) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 90117) (lf 3195205) (lf 909817289648668680) (lf 90117)) (node (lf 1008894837687255184) (lf 684626311150501904) (lf 828752497295687716) (lf 1008894837687255184)) (node (lf 8486466157489772093634) (lf 1080983764853276716) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 68726792429613) (lf 860285395295158292) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 2885902347) (lf 3506557) (lf 6936642381429482881036) (lf 2885902347)) (node (lf 11068532865973856059404) (lf 8855364976076177129488) (lf 7453313361573549899818) (lf 11068532865973856059404)) (node (lf 1071978770998050958) (lf 837769590544482358) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7986667575) (lf 860288695038050342) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 963877533110681628) (lf 7453367388276404027404) (lf 1220629)) (node (lf 93091568025198314593337364) (lf 1116976278525181976) (lf 846777890921480248) (lf 93091568025198314593337364)) (node (lf 66526963769431) (lf 8855446071655795523656) (lf 66526963769431) (lf 66526963769431)) (node (lf 141304224653501) (lf 122607895248952) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 85835946946058649289785356) (lf 1116999922186387510) (lf 7231952420594004721684) (lf 85835946946058649289785356)) (node (lf 68723570860085) (lf 8265042150715703230492) (lf 1098986069003403332) (lf 68723570860085)) (node (lf 1990891) (lf 122608700391432) (lf 1990891) (lf 1990891)) (node (lf 3244301) (lf 1062960575552520266) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335435) (lf 3342675) (lf 1062942977795899400) (lf 1335435)) (node (lf 10773348927598900822020) (lf 8264843985735028801552) (lf 8707745998485074772004) (lf 10773348927598900822020)) (node (lf 7047028805) (lf 9150485876150976970798) (lf 7047028805) (lf 7047028805)) (node (lf 16175194343) (lf 81370236518420) (lf 16175194343) (lf 16175194343))) (node (node (lf 3020136461) (lf 107212047810576) (lf 7748371178268217606156) (lf 3020136461)) (node (lf 131403384971407) (lf 7379400274593406222360) (lf 7453376411968333201450) (lf 131403384971407)) (node (lf 925793) (lf 9150666024534118629430) (lf 925793) (lf 925793)) (node (lf 66528305946681) (lf 1062972118746890278) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3691192343) (lf 102265520603180) (lf 9002920912068589207564) (lf 3691192343)) (node (lf 9076653869361651925142) (lf 8265105198911463276568) (lf 909828285704781880) (lf 9076653869361651925142)) (node (lf 12765696389844702937114) (lf 9298167932724164952142) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 115457138689183988937637950) (lf 105015977639996) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10805813389) (lf 131952334995520) (lf 882786896731209748) (lf 10805813389)) (node (lf 16912982202) (lf 95661001654316) (lf 9003074068540780544074) (lf 16912982202)) (node (lf 6778560549) (lf 134153237331976) (lf 6778560549) (lf 6778560549)) (node (lf 3408159) (lf 12818645080) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10000375941) (lf 3514795) (lf 1098979471933243400) (lf 10000375941)) (node (lf 1368229) (lf 79169132593168) (lf 1098968476817358884) (lf 1368229)) (node (lf 6107553867) (lf 1080966172666970164) (lf 6107553867) (lf 6107553867)) (node (lf 7986896947) (lf 1004400584444756004) (lf 7986896947) (lf 7986896947))) (node (node (lf 5301723143) (lf 89620398571544) (lf 7305676342096147333132) (lf 5301723143)) (node (lf 92487031319406406334308386) (lf 6715398552731947221016) (lf 7748461271151486107698) (lf 92487031319406406334308386)) (node (lf 14430134419) (lf 1117002666804314176) (lf 14430134419) (lf 14430134419)) (node (lf 8389615675) (lf 1062972119015325738) (lf 8389615675) (lf 8389615675))) (node (node (lf 31337759285257) (lf 900815593925050414) (lf 7305649324896429572116) (lf 31337759285257)) (node (lf 12416639129) (lf 85766202294300) (lf 7748524327043827548220) (lf 12416639129)) (node (lf 138553499271324) (lf 9298276025712291807322) (lf 138553499271324) (lf 138553499271324)) (node (lf 2105473) (lf 945863680263340100) (lf 2105473) (lf 2105473))) (node (node (lf 1319067) (lf 1117002666804314147) (lf 9003074038853966594068) (lf 1319067)) (node (lf 11806492703664705601568) (lf 100059853537324) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040911015) (lf 1004400582834143244) (lf 16040911015) (lf 16040911015)) (node (lf 3309867) (lf 1099008066416705644) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13355835527) (lf 3178869) (lf 1062958370958917640) (lf 13355835527)) (node (lf 1053944579064422562) (lf 900799095143661584) (lf 7231970444888118886438) (lf 1053944579064422562)) (node (lf 5033730061) (lf 1008919572671742004) (lf 5033730061) (lf 5033730061)) (node (lf 68727597867061) (lf 105014367027236) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10805715085) (lf 1080971123154092056) (lf 7305739392490930634764) (lf 10805715085)) (node (lf 33538661834773) (lf 819738699360550936) (lf 7453376416366379712562) (lf 33538661834773)) (node (lf 48934106587207) (lf 1135043453861691456) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727732084797) (lf 122607492726834) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 6107144219) (lf 123158389325876) (lf 6936741465019331723284) (lf 6107144219)) (node (lf 102816351084699) (lf 8264961085922410414108) (lf 891820484265033796) (lf 102816351084699)) (node (lf 942181) (lf 105013292728328) (lf 942181) (lf 942181)) (node (lf 1157563659344281824) (lf 945864786217418822) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 2214830105) (lf 1008926174237950042) (lf 8707628904894762926116) (lf 2214830105)) (node (lf 1026930679425286276) (lf 136347495432236) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7181262891) (lf 76972190007308) (lf 7181262891) (lf 7181262891)) (node (lf 3506487) (lf 828743699054886920) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 155659) (lf 3162439) (lf 1062939679260966920) (lf 155659)) (node (lf 352291) (lf 7379382255796850196496) (lf 7231970443788607258660) (lf 352291)) (node (lf 8486466157489704943750) (lf 1117024657037197356) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104396091621) (lf 860290892853379092) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11476770955) (lf 3506559) (lf 666609716570521612) (lf 11476770955)) (node (lf 61026049810471) (lf 8265105194513416765456) (lf 9002839863767970807850) (lf 61026049810471)) (node (lf 794703) (lf 981884780365217846) (lf 794703) (lf 794703)) (node (lf 16712130743) (lf 882810541465698342) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182836929063844724740) (lf 1080953531236483100) (lf 8707745985290935238668) (lf 10182836929063844724740)) (node (lf 30239992635415) (lf 8043681219631762702360) (lf 7305793459875714990136) (lf 30239992635415)) (node (lf 66526426882073) (lf 9298239987019668127816) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980549821) (lf 1062950674377728056) (lf 16980549821) (lf 16980549821))) (node (node (lf 10478020865789331144716) (lf 963877535123947578) (lf 828743702276407316) (lf 10478020865789331144716)) (node (lf 35738221977645) (lf 8043708243428550230044) (lf 9002956972751445442630) (lf 35738221977645)) (node (lf 1990819) (lf 111057050353672) (lf 1990819) (lf 1990819)) (node (lf 3490065) (lf 1099000918181838922) (lf 3490065) (lf 3490065)))) (node (node (node (lf 7158066364012550996100) (lf 3211609) (lf 882803388063301640) (lf 7158066364012550996100)) (node (lf 1368103) (lf 819734300642869264) (lf 891802892078989348) (lf 1368103)) (node (lf 57729259970569) (lf 9150548926545760272430) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040714415) (lf 122605479460884) (lf 16040714415) (lf 16040714415))) (node (node (lf 702640716170477700) (lf 107212047908880) (lf 9002749775282748817420) (lf 702640716170477700)) (node (lf 16174669969) (lf 9150287705672744402968) (lf 909820590197129258) (lf 16174669969)) (node (lf 6510157841) (lf 1080966172667019322) (lf 6510157841) (lf 6510157841)) (node (lf 113643749955258445950812216) (lf 860288695306485802) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10268893331) (lf 109964249595948) (lf 76972793987084) (lf 10268893331)) (node (lf 35737953558581) (lf 8265123213309972791320) (lf 1062950674377670712) (lf 35737953558581)) (node (lf 14698504347) (lf 8855419057754612645974) (lf 14698504347) (lf 14698504347)) (node (lf 2105567) (lf 103361073111100) (lf 2105567) (lf 2105567))) (node (node (lf 12684861589) (lf 138549404860480) (lf 7453376399873705295892) (lf 12684861589)) (node (lf 16912982172) (lf 100059182432300) (lf 1099008059235991656) (lf 16912982172)) (node (lf 16443547845) (lf 666609717040283660) (lf 16443547845) (lf 16443547845)) (node (lf 3195173) (lf 129749620613208) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221666949) (lf 3309923) (lf 945859281344233480) (lf 13221666949)) (node (lf 12349391012) (lf 981863889644191760) (lf 765703202024013862) (lf 12349391012)) (node (lf 129207314800843) (lf 113254932676660) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846332147) (lf 1004406082002976804) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892722831) (lf 819738699561877528) (lf 765688909446594572) (lf 13892722831)) (node (lf 133603213631667) (lf 9150368770466037219352) (lf 9002839868166017318962) (lf 133603213631667)) (node (lf 1728709) (lf 1080977167783411776) (lf 1728709) (lf 1728709)) (node (lf 8255135803) (lf 1004403883919212594) (lf 8255135803) (lf 8255135803))) (node (node (lf 84628054252200188107210772) (lf 1008901984982138926) (lf 8707601874500905631764) (lf 84628054252200188107210772)) (node (lf 136351858475160) (lf 981870486713892892) (lf 909830485801779260) (lf 136351858475160)) (node (lf 778327) (lf 9298276037806919712880) (lf 778327) (lf 778327)) (node (lf 8658067521) (lf 122608700555332) (lf 8658067521) (lf 8658067521))) (node (node (lf 1826977) (lf 963883583041880142) (lf 7453232293481722200100) (lf 1826977)) (node (lf 581699) (lf 1116992771199516716) (lf 581699) (lf 581699)) (node (lf 1108016365720617126) (lf 846753702135431180) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3359023) (lf 801717702841434120) (lf 3359023) (lf 3359023)))) (node (node (node (lf 891803995751956615) (lf 3252619) (lf 115454627168264) (lf 891803995751956615)) (node (lf 33538124898341) (lf 1116971880478670864) (lf 882796792335859750) (lf 33538124898341)) (node (lf 892941) (lf 1008923970718318644) (lf 892941) (lf 892941)) (node (lf 13724936101522781798452) (lf 90166933577764) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5570207763) (lf 1135014318682636312) (lf 828739304229896204) (lf 5570207763)) (node (lf 64324987412501) (lf 8043600154838469885976) (lf 9002920932959310135346) (lf 64324987412501)) (node (lf 65426781003847) (lf 8855365006862502707272) (lf 65426781003847) (lf 65426781003847)) (node (lf 14020102025499227619388) (lf 1098983324385181746) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10537361547) (lf 138551552344116) (lf 8707628896098669903892) (lf 10537361547)) (node (lf 7010609527555859234970) (lf 8264979100320919928860) (lf 7748542345840383574084) (lf 7010609527555859234970)) (node (lf 843811) (lf 122606552645640) (lf 843811) (lf 843811)) (node (lf 3219847) (lf 108864469794886) (lf 3219847) (lf 3219847))) (node (node (lf 2214797329) (lf 1135026963804553306) (lf 7231925407792333471780) (lf 2214797329)) (node (lf 56630687883271) (lf 981894675969933356) (lf 56630687883271) (lf 56630687883271)) (node (lf 15906726059) (lf 122604942589964) (lf 15906726059) (lf 15906726059)) (node (lf 3473723) (lf 909808493555515400) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204357) (lf 3490125) (lf 828755793682972680) (lf 1204357)) (node (lf 1400995) (lf 8855121781696298680336) (lf 846766896878944292) (lf 1400995)) (node (lf 57729259987013) (lf 900815587817979950) (lf 57729259987013) (lf 57729259987013)) (node (lf 138554573168874) (lf 882786897200971796) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 11476885643) (lf 95668450910254) (lf 6125057699778824273932) (lf 11476885643)) (node (lf 11142328850567594819598) (lf 8855446040869469945872) (lf 8707709972986590625834) (lf 11142328850567594819598)) (node (lf 7583948873) (lf 1135007169977516086) (lf 7583948873) (lf 7583948873)) (node (lf 16577781943) (lf 1004413778718703654) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268876947) (lf 1134996726765027356) (lf 891789697939456012) (lf 10268876947)) (node (lf 101717107957927) (lf 9298059816646293913624) (lf 882806689014251576) (lf 101717107957927)) (node (lf 66526426767385) (lf 8855401038958056620110) (lf 66526426767385) (lf 66526426767385)) (node (lf 1056863) (lf 882810542942093372) (lf 1056863) (lf 1056863))) (node (node (lf 10537361557) (lf 1116999922454822970) (lf 7453331363877431509012) (lf 10537361557)) (node (lf 68723839311917) (lf 8043744272225569259548) (lf 945866979402203210) (lf 68723839311917)) (node (lf 7852597349) (lf 6376062984) (lf 7852597349) (lf 7852597349)) (node (lf 3293461) (lf 115461539561554) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483101701) (lf 3359067) (lf 1098976173398310920) (lf 2483101701)) (node (lf 10847144912193109418018) (lf 1008885487811002384) (lf 7748542328248197529636) (lf 10847144912193109418018)) (node (lf 57730333745161) (lf 900819985864507444) (lf 57730333745161) (lf 57730333745161)) (node (lf 13577380161132323242088) (lf 1098983322371915796) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 85771370446980) (lf 963877532305375248) (lf 6936723446222775697420) (lf 85771370446980)) (node (lf 32439284441139) (lf 83567179038744) (lf 1062942977796276266) (lf 32439284441139)) (node (lf 1728595) (lf 8855337977568157040698) (lf 1728595) (lf 1728595)) (node (lf 140754200477940) (lf 1004410480452206634) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 12282159251) (lf 123158389325868) (lf 1098955282677825548) (lf 12282159251)) (node (lf 66524816023607) (lf 8855446045267516456984) (lf 7305793462074738245692) (lf 66524816023607)) (node (lf 15101288605) (lf 9150593984532266614870) (lf 15101288605) (lf 15101288605)) (node (lf 2056415) (lf 1099000917242314812) (lf 2056415) (lf 2056415))) (node (node (lf 270351) (lf 963880277192015907) (lf 909808494495481876) (lf 270351)) (node (lf 516151) (lf 113254932578348) (lf 516151) (lf 516151)) (node (lf 1892455) (lf 1004392886252634124) (lf 1892455) (lf 1892455)) (node (lf 3326245) (lf 134155384815704) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1006706695) (lf 3260777) (lf 1098981670956531720) (lf 1006706695)) (node (lf 58827026571307) (lf 1134986279256490000) (lf 7231925408891845099558) (lf 58827026571307)) (node (lf 981897982089117834) (lf 138546787123252) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577880243) (lf 891817740586237988) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892706439) (lf 107212584779800) (lf 6936777489418304241676) (lf 13892706439)) (node (lf 1089971177395601554) (lf 900803493190074392) (lf 846774593460338738) (lf 1089971177395601554)) (node (lf 14161584277) (lf 1080981565829988416) (lf 14161584277) (lf 14161584277)) (node (lf 16980598971) (lf 882803389875388466) (lf 16980598971) (lf 16980598971))) (node (node (lf 828750302635278484) (lf 102265520603188) (lf 6936723450620822208532) (lf 828750302635278484)) (node (lf 67623924949035) (lf 1134992876326191132) (lf 103361073053756) (lf 67623924949035)) (node (lf 1827031) (lf 107764958093380) (lf 1827031) (lf 1827031)) (node (lf 8657969217) (lf 1062957277017636932) (lf 8657969217) (lf 8657969217))) (node (node (lf 1826971) (lf 1117005970372755534) (lf 6567806592340562624548) (lf 1826971)) (node (lf 1630403) (lf 1008908577555300396) (lf 1630403) (lf 1630403)) (node (lf 108807751488355205487820872) (lf 1004410478438940684) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3195187) (lf 891789696731021320) (lf 3195187) (lf 3195187)))) (node (node (node (lf 9740205143286557491204) (lf 3473785) (lf 129749620686856) (lf 9740205143286557491204)) (node (lf 59927477723179) (lf 8043681215233716191248) (lf 1062940778773020710) (lf 59927477723179)) (node (lf 5302214727) (lf 1008926169741606964) (lf 5302214727) (lf 5302214727)) (node (lf 16980549875) (lf 1062972118612672548) (lf 16980549875) (lf 16980549875))) (node (node (lf 10134659219) (lf 89620667072540) (lf 7305757406889440149516) (lf 10134659219)) (node (lf 31339638464533) (lf 9297978751853001097240) (lf 97863514914866) (lf 31339638464533)) (node (lf 135804116164807) (lf 8265105225299742343240) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067245805) (lf 882810542673657912) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14698111123) (lf 107214598045750) (lf 7231925398996240449556) (lf 14698111123)) (node (lf 9224227823600260169882) (lf 900805692213428252) (lf 9002920942854914785348) (lf 9224227823600260169882)) (node (lf 1925349) (lf 105015306240008) (lf 1925349) (lf 1925349)) (node (lf 3326211) (lf 1099000917913403462) (lf 3326211) (lf 3326211))) (node (node (lf 6509830161) (lf 1117015865977405536) (lf 801730899531415588) (lf 6509830161)) (node (lf 98531217821732469624815622) (lf 1135017065582231596) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16846250155) (lf 1098983321835044876) (lf 16846250155) (lf 16846250155)) (node (lf 3375425) (lf 1098959680723648520) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204359) (lf 3162451) (lf 909820588183601160) (lf 1204359)) (node (lf 55528894341157) (lf 702640710196887568) (lf 7453367401470543560740) (lf 55528894341157)) (node (lf 57730333745223) (lf 819750793988456494) (lf 57730333745223) (lf 57730333745223)) (node (lf 7584211023) (lf 1004413777510744084) (lf 7584211023) (lf 7584211023))) (node (node (lf 1155085) (lf 89619861700624) (lf 6936714439023520940044) (lf 1155085)) (node (lf 11745419407) (lf 9298239956233342550032) (lf 7748515309948968140842) (lf 11745419407)) (node (lf 7583948817) (lf 9150512902146787754038) (lf 7583948817) (lf 7583948817)) (node (lf 66528440393833) (lf 105014501376038) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10268876933) (lf 4496719916) (lf 7748542315054057996300) (lf 10268876933)) (node (lf 100617327796375) (lf 8855364980474223640600) (lf 891813887195267128) (lf 100617327796375)) (node (lf 12691900407449987383320) (lf 9150566958536455831630) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1007679) (lf 1004411581171810364) (lf 1007679) (lf 1007679))) (node (node (lf 88521223348365) (lf 113262784528448) (lf 8707709960891962720276) (lf 88521223348365)) (node (lf 68723570810909) (lf 8855446047466539712540) (lf 1062960569982320714) (lf 68723570810909)) (node (lf 7315693637) (lf 14966128648) (lf 7315693637) (lf 7315693637)) (node (lf 3391773) (lf 1062972121699680338) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630618117) (lf 3539291) (lf 909828284765110280) (lf 4630618117)) (node (lf 11745419399) (lf 7379481334988652527632) (lf 90166933520420) (lf 11745419399)) (node (lf 13490503876) (lf 1135007169977434164) (lf 13490503876) (lf 13490503876)) (node (lf 1990771) (lf 1004393987374891044) (lf 1990771) (lf 1990771))) (node (node (lf 5301739535) (lf 1116999919636250640) (lf 6567806579146423091212) (lf 5301739535)) (node (lf 32439284424723) (lf 1008889885857513496) (lf 6936804531906789441586) (lf 32439284424723)) (node (lf 12470512451469747699730) (lf 963880277192015936) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 140754200477880) (lf 105014769680426) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 14429905047) (lf 138549404860460) (lf 6567779561946705330196) (lf 14429905047)) (node (lf 66524279119897) (lf 9298239960631389061144) (lf 882808888037507132) (lf 66524279119897)) (node (lf 2072801) (lf 8855446081551400173658) (lf 2072801) (lf 2072801)) (node (lf 2023615) (lf 909834883244310596) (lf 2023615) (lf 2023615))) (node (node (lf 778267) (lf 1008916278633300040) (lf 1062930883168370708) (lf 778267)) (node (lf 1564847) (lf 131948911951916) (lf 1564847) (lf 1564847)) (node (lf 7047274535) (lf 765688908842614796) (lf 7047274535) (lf 7047274535)) (node (lf 3309863) (lf 134153237332072) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617368583) (lf 3285391) (lf 1062957271447273480) (lf 2617368583)) (node (lf 90068884478223274941366282) (lf 9150404794865009737744) (lf 6936804525309719674918) (lf 90068884478223274941366282)) (node (lf 614469) (lf 1008916274136809524) (lf 614469) (lf 614469)) (node (lf 9224480056519836713138) (lf 1004413778584485924) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1140973577) (lf 963859940656201752) (lf 801717706465624076) (lf 1140973577)) (node (lf 31339638579237) (lf 1080947480969248792) (lf 7748515314347014651954) (lf 31339638579237)) (node (lf 2007189) (lf 1080987063388209216) (lf 2007189) (lf 2007189)) (node (lf 16846250171) (lf 1004418177570586674) (lf 16846250171) (lf 16846250171))) (node (node (lf 101165808427158) (lf 113262784528436) (lf 747678908983590932) (lf 101165808427158)) (node (lf 103916399648923) (lf 1008892084880834588) (lf 1098981670956892220) (lf 103916399648923)) (node (lf 12987084341976450662432) (lf 134153237332063) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 17249050849) (lf 1098986069003329604) (lf 17249050849) (lf 17249050849))) (node (node (lf 1564815) (lf 1008923977362178134) (lf 7305676355290286866468) (lf 1564815)) (node (lf 11953940559313576148996) (lf 113254932676652) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282196226605860028488) (lf 1004413776973873164) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3391797) (lf 1098955282677071880) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2885787659) (lf 3219847) (lf 6124985642184786214924) (lf 2885787659)) (node (lf 59926403915789) (lf 9298059812248247402512) (lf 7453286339975785627690) (lf 59926403915789)) (node (lf 131405532717255) (lf 1135030259721961524) (lf 131405532717255) (lf 131405532717255)) (node (lf 1135043461982863588) (lf 860280998456541222) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12013723795) (lf 837759151358033948) (lf 846753702739410956) (lf 12013723795)) (node (lf 64325524299813) (lf 963853888912883736) (lf 1098976173398753330) (lf 64325524299813)) (node (lf 1108007568553951382) (lf 8265123239698251857992) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141304224719085) (lf 1004413779926663224) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8043618171440365453450) (lf 981891933365026870) (lf 801722104512135188) (lf 8043618171440365453450)) (node (lf 35738222026781) (lf 1116978477548437532) (lf 107759119564868) (lf 35738222026781)) (node (lf 1925351) (lf 105015977410568) (lf 1925351) (lf 1925351)) (node (lf 3227913) (lf 122609103208522) (lf 3227913) (lf 3227913))) (node (node (lf 15100813469) (lf 1135039060579942512) (lf 6936804524210208047140) (lf 15100813469)) (node (lf 127008023060679) (lf 1008923970718318636) (lf 127008023060679) (lf 127008023060679)) (node (lf 8389501035) (lf 1004392886789505044) (lf 8389501035) (lf 8389501035)) (node (lf 3506497) (lf 828752495148040200) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 155653) (lf 3260741) (lf 945846087204503560) (lf 155653)) (node (lf 1335331) (lf 684626311687372816) (lf 828752498369429540) (lf 1335331)) (node (lf 7896134315035445444742) (lf 1080987063388209196) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8389500973) (lf 1004400583371014164) (lf 8389500973) (lf 8389500973))) (node (node (lf 5033517067) (lf 3539325) (lf 7231790286609372577804) (lf 5033517067)) (node (lf 11068532865973856010252) (lf 9150512881256066826256) (lf 828755795830571050) (lf 11068532865973856010252)) (node (lf 1071978770998018190) (lf 9150422830154240180278) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16712130803) (lf 1004403883113906214) (lf 16712130803) (lf 16712130803))) (node (node (lf 29139004497941) (lf 981891931620196380) (lf 7748515293456293724172) (lf 29139004497941)) (node (lf 93091568025198314593222676) (lf 1134990677303099416) (lf 846777891995222072) (lf 93091568025198314593222676)) (node (lf 53332287348761) (lf 9150593976835685220424) (lf 53332287348761) (lf 53332287348761)) (node (lf 17249050813) (lf 105015709335608) (lf 17249050813) (lf 17249050813))) (node (node (lf 10477894764999764770828) (lf 1135007172595253302) (lf 7305739396888977145876) (lf 10477894764999764770828)) (node (lf 33539064438813) (lf 8855337961075482624028) (lf 9003074065242245660740) (lf 33539064438813)) (node (lf 1925315) (lf 108864469516296) (lf 1925315) (lf 1925315)) (node (lf 3260685) (lf 1062960569982378058) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597579) (lf 3424599) (lf 1098971775351734280) (lf 1597579)) (node (lf 88255274414894044026257412) (lf 9150287701274697891856) (lf 9002893903664964468772) (lf 88255274414894044026257412)) (node (lf 4899512329) (lf 9298059828740921819182) (lf 4899512329) (lf 4899512329)) (node (lf 16175194319) (lf 122605479329812) (lf 16175194319) (lf 16175194319))) (node (node (lf 80999653353768227677749252) (lf 878301992559493136) (lf 738667310608580620) (lf 80999653353768227677749252)) (node (lf 8781505959233624260750) (lf 7895909108658213191704) (lf 8707755008982864412714) (lf 8781505959233624260750)) (node (lf 794641) (lf 900822184887844922) (lf 794641) (lf 794641)) (node (lf 70926621024345) (lf 1098983323579875366) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 5838675991) (lf 102259078152236) (lf 945832894541742092) (lf 5838675991)) (node (lf 9076653869361651826838) (lf 8855401009271242670104) (lf 8707773031077955321912) (lf 9076653869361651826838)) (node (lf 14698569931) (lf 9150666037728258162766) (lf 14698569931) (lf 14698569931)) (node (lf 2105595) (lf 103360469073980) (lf 2105595) (lf 2105595))) (node (node (lf 12684894365) (lf 131954482479168) (lf 882786897804951572) (lf 12684894365)) (node (lf 138551150198940) (lf 819750793317302316) (lf 129749620686936) (lf 138551150198940)) (node (lf 16443613413) (lf 134148203995144) (lf 16443613413) (lf 16443613413)) (node (lf 3490079) (lf 6980100184) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074117765) (lf 3162467) (lf 882808885621522440) (lf 11074117765)) (node (lf 12416508069) (lf 900799095143563280) (lf 9003074047650059616292) (lf 12416508069)) (node (lf 58829979639883) (lf 1116994970222805044) (lf 58829979639883) (lf 58829979639883)) (node (lf 8255332403) (lf 860288694903832612) (lf 8255332403) (lf 8255332403))) (node (node (lf 5301985295) (lf 783715955561054232) (lf 7453250294686092181516) (lf 5301985295)) (node (lf 92487031301390908245950482) (lf 6862972505321892069400) (lf 828760193877082162) (lf 92487031301390908245950482)) (node (lf 14698569875) (lf 1135017065582231616) (lf 14698569875) (lf 14698569875)) (node (lf 8255332443) (lf 1098983323848310826) (lf 8255332443) (lf 8255332443))) (node (node (lf 48929945329673) (lf 900827139535339566) (lf 7748371182666264117268) (lf 48929945329673)) (node (lf 16711622839) (lf 900805692213264412) (lf 891816086218522684) (lf 16711622839)) (node (lf 1826911) (lf 9150666047623862812768) (lf 1826911) (lf 1826911)) (node (lf 8658067577) (lf 1004418178778546244) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319063) (lf 1117002671837872200) (lf 6272640672762163413028) (lf 1319063)) (node (lf 11806492703664705568800) (lf 900819985864507436) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577781959) (lf 860288693293219852) (lf 16577781959) (lf 16577781959)) (node (lf 3375405) (lf 666609712007053320) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11208417415) (lf 3277173) (lf 111056580591624) (lf 11208417415)) (node (lf 1053937981793255562) (lf 927820693310537744) (lf 846767995316830246) (lf 1053937981793255562)) (node (lf 7315480589) (lf 1080977167783411764) (lf 7315480589) (lf 7315480589)) (node (lf 68727329300533) (lf 90166329540644) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 87970662170764) (lf 1116982327987077144) (lf 7453313345080875483148) (lf 87970662170764)) (node (lf 64325524299827) (lf 7379517368183718068248) (lf 891810589734125618) (lf 64325524299827)) (node (lf 48934106587159) (lf 7896134315027861192776) (lf 48934106587159) (lf 48934106587159)) (node (lf 68727329366077) (lf 1062954527366152242) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3959644179) (lf 131952334995508) (lf 7453250299084138692628) (lf 3959644179)) (node (lf 138001260109995) (lf 837755296893321244) (lf 891820485338775620) (lf 138001260109995)) (node (lf 876647) (lf 122605478772744) (lf 876647) (lf 876647)) (node (lf 3162371) (lf 1004418178912763974) (lf 3162371) (lf 3162371))) (node (node (lf 2214830097) (lf 1008926176385433690) (lf 9002776810074652622884) (lf 2214830097)) (node (lf 1630279) (lf 138546787123244) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 122604942458892) (lf 16040960235) (lf 16040960235)) (node (lf 3277113) (lf 846758097832804360) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260743) (lf 1098968476816801800) (lf 77978150488493595035746308)) (node (lf 417827) (lf 7895891089861657165840) (lf 7453331372673524531236) (lf 417827)) (node (lf 1646665) (lf 1135039055815114796) (lf 1646665) (lf 1646665)) (node (lf 1135039063399416036) (lf 846758100181942292) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13624254603) (lf 3539327) (lf 666609717644263436) (lf 13624254603)) (node (lf 11142112669538808283150) (lf 9150548910053085855760) (lf 7231970447087142141994) (lf 11142112669538808283150)) (node (lf 925775) (lf 1008906378532094006) (lf 925775) (lf 925775)) (node (lf 16577880279) (lf 882796792805621798) (lf 16577880279) (lf 16577880279))) (node (node (lf 10182836931262867980292) (lf 1080971123422527516) (lf 9002893890470824935436) (lf 10182836931262867980292)) (node (lf 65424633258023) (lf 8265042148516679974936) (lf 7453367412465659838520) (lf 65424633258023)) (node (lf 66526963769417) (lf 9298276015816687157320) (lf 66526963769417) (lf 66526963769417)) (node (lf 16980484285) (lf 1062972119954849848) (lf 16980484285) (lf 16980484285))) (node (node (lf 10478020867438799912972) (lf 1008908582051905594) (lf 8707691946493453205524) (lf 10478020867438799912972)) (node (lf 35738221977629) (lf 8265069172313467502620) (lf 108858631192646) (lf 35738221977629)) (node (lf 8929278100447367282850) (lf 122609103093768) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178773) (lf 115461539430482) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1089541) (lf 3277145) (lf 909824986230177800) (lf 1089541)) (node (lf 30239724199943) (lf 79169132527632) (lf 891802893152731172) (lf 30239724199943)) (node (lf 7047159881) (lf 9150593962542034059310) (lf 7047159881) (lf 7047159881)) (node (lf 8855513644349823500462) (lf 1062954525352886292) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 702640716170477700) (lf 900799095143686160) (lf 6272640659568023879692) (lf 702640716170477700)) (node (lf 1974417) (lf 9297861658262689251352) (lf 9002920928561263624234) (lf 1974417)) (node (lf 7583899665) (lf 1116994970222854202) (lf 7583899665) (lf 7583899665)) (node (lf 113643749955258445145505848) (lf 860290894329774122) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10268893319) (lf 117658683621420) (lf 1062926485121859596) (lf 10268893319)) (node (lf 31339772813337) (lf 8855419023669752184856) (lf 1098979471933505592) (lf 31339772813337)) (node (lf 9224371956382669815962) (lf 9150566962934502342742) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105535) (lf 122608163815484) (lf 2105535) (lf 2105535))) (node (node (lf 12684861581) (lf 138551552344128) (lf 891794097059708948) (lf 12684861581)) (node (lf 1564735) (lf 102258474123308) (lf 1564735) (lf 1564735)) (node (lf 16443547813) (lf 1004384090159480844) (lf 16443547813) (lf 16443547813)) (node (lf 3227941) (lf 129757338239064) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221798021) (lf 3342691) (lf 103359999082504) (lf 13221798021)) (node (lf 1400875) (lf 1008885487811067920) (lf 8707628905994274553894) (lf 1400875)) (node (lf 120410416439435) (lf 123151745286196) (lf 120410416439435) (lf 120410416439435)) (node (lf 16443662547) (lf 882810541331480612) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745222795) (lf 878301993096364056) (lf 8707628891700623392780) (lf 11745222795)) (node (lf 133603213598867) (lf 819738698689445912) (lf 7231970451485188653106) (lf 133603213598867)) (node (lf 2007251) (lf 1117005965339246656) (lf 2007251) (lf 2007251)) (node (lf 16980599027) (lf 860290894866645042) (lf 16980599027) (lf 16980599027))) (node (node (lf 84628054252200188107210760) (lf 1008913530592428078) (lf 9002749779680795328532) (lf 84628054252200188107210760)) (node (lf 1531963) (lf 1008892084880769052) (lf 8707773033276978577468) (lf 1531963)) (node (lf 778319) (lf 14965792776) (lf 778319) (lf 778319)) (node (lf 8658034801) (lf 107764958167108) (lf 8658034801) (lf 8658034801))) (node (node (lf 1269911) (lf 1008919577168183374) (lf 747687704002871332) (lf 1269911)) (node (lf 614467) (lf 102258876825644) (lf 614467) (lf 614467)) (node (lf 66527500755017) (lf 1004406080392364044) (lf 66527500755017) (lf 66527500755017)) (node (lf 3408175) (lf 828739301008310280) (lf 3408175) (lf 3408175)))) (node (node (node (lf 40133852274697) (lf 3408249) (lf 6980042760) (lf 40133852274697)) (node (lf 24741897609229) (lf 1134986279256588304) (lf 8707745999584586399782) (lf 24741897609229)) (node (lf 7315431437) (lf 1080981565829988404) (lf 7315431437) (lf 7315431437)) (node (lf 13724936103172250566708) (lf 122606553202724) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 5570224147) (lf 89620667007004) (lf 8707691942095406694412) (lf 5570224147)) (node (lf 33538930286629) (lf 8264961083723387158552) (lf 945853784188928050) (lf 33538930286629)) (node (lf 47834326425623) (lf 9150512912042392404040) (lf 47834326425623) (lf 47834326425623)) (node (lf 14020102025499227553852) (lf 1099000916571226162) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 12550643867) (lf 837769590745808950) (lf 9002776801278559600660) (lf 12550643867)) (node (lf 9224227824150620029098) (lf 8855274910680699322396) (lf 909834882774548548) (lf 9224227824150620029098)) (node (lf 942187) (lf 105014500835336) (lf 942187) (lf 942187)) (node (lf 3285391) (lf 1062958376529264710) (lf 3285391) (lf 3285391))) (node (node (lf 4362346521) (lf 1135026965952036954) (lf 7305712384087305895972) (lf 4362346521)) (node (lf 98531217821735768226848834) (lf 1008916274136809516) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040943819) (lf 1062954524816015372) (lf 16040943819) (lf 16040943819)) (node (lf 3506491) (lf 81369766199304) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335429) (lf 3178833) (lf 846770192460890120) (lf 1335429)) (node (lf 1466531) (lf 9150269686876188377104) (lf 8707709969688055742500) (lf 1466531)) (node (lf 40136939708425) (lf 1008901980485484590) (lf 40136939708425) (lf 40136939708425)) (node (lf 138554371817700) (lf 1004410478975811604) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 13624369291) (lf 109964249595939) (lf 6272631652368769122316) (lf 13624369291)) (node (lf 11745452199) (lf 9150593946049359642640) (lf 9002857878166480322602) (lf 11745452199)) (node (lf 5302198289) (lf 8265042165009354391606) (lf 5302198289) (lf 5302198289)) (node (lf 16577650871) (lf 1004418176765280294) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537312403) (lf 1135014318951071772) (lf 891789699013197836) (lf 10537312403)) (node (lf 101717107957911) (lf 7896134288639582126104) (lf 8707746009480191049784) (lf 101717107957911)) (node (lf 12691900407449987498056) (lf 9150548944137946316878) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1007735) (lf 882808887433527356) (lf 1007735) (lf 1007735))) (node (node (lf 103914386186381) (lf 1135009371618508858) (lf 7748479269057321205780) (lf 103914386186381)) (node (lf 68723839311901) (lf 8265105201110486532124) (lf 8707809069770579001418) (lf 68723839311901)) (node (lf 7047258181) (lf 14965997576) (lf 7047258181) (lf 7047258181)) (node (lf 3326229) (lf 115455701016658) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630585349) (lf 3391835) (lf 846777889042399240) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 1080943082922672144) (lf 909817291662245924) (lf 10847144907794593103878)) (node (lf 13490503876) (lf 1008906378532012084) (lf 13490503876) (lf 13490503876)) (node (lf 16175194349) (lf 1098959680724262932) (lf 16175194349) (lf 16175194349))) (node (node (lf 85771571798148) (lf 981874338628845584) (lf 747674509863337996) (lf 85771571798148)) (node (lf 30240126951443) (lf 900803493190008856) (lf 1062942977796407338) (lf 30240126951443)) (node (lf 50033618214931) (lf 9150485882748046737466) (lf 50033618214931) (lf 50033618214931)) (node (lf 1153058410315284664) (lf 891817740988891178) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14429642899) (lf 131952334995500) (lf 9003074034455920082956) (lf 14429642899)) (node (lf 66524279136281) (lf 9150593950447406153752) (lf 7453367414664683094076) (lf 66524279136281)) (node (lf 2072795) (lf 9298167937122211463254) (lf 2072795) (lf 2072795)) (node (lf 2056383) (lf 891820491177246788) (lf 2056383) (lf 2056383))) (node (node (lf 778273) (lf 963880284506996808) (lf 909808495569223700) (lf 778273)) (node (lf 516143) (lf 117653515960364) (lf 516143) (lf 516143)) (node (lf 7449944167) (lf 860278797688422412) (lf 7449944167) (lf 7449944167)) (node (lf 3162407) (lf 129755190755432) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1543577607) (lf 3309929) (lf 891820483057057800) (lf 1543577607)) (node (lf 58827831877675) (lf 819734301314039824) (lf 801731999043043366) (lf 58827831877675)) (node (lf 1053955576127045770) (lf 927851479636181044) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846315731) (lf 1004411579561197604) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892968591) (lf 900803493189935128) (lf 7231925394598193938444) (lf 13892968591)) (node (lf 1089973376418857106) (lf 927825091356950552) (lf 8707709977384637136946) (lf 1089973376418857106)) (node (lf 16443400341) (lf 1117010363385823296) (lf 16443400341) (lf 16443400341)) (node (lf 16846315739) (lf 1004410480989077554) (lf 16846315739) (lf 16846315739))) (node (node (lf 87971199107220) (lf 107214866432052) (lf 7231871355800711905300) (lf 87971199107220)) (node (lf 94905178124558541550665754) (lf 837755296490618908) (lf 1062952873400926268) (lf 94905178124558541550665754)) (node (lf 1827023) (lf 122609640030271) (lf 1827023) (lf 1827023)) (node (lf 8657838145) (lf 1062957271447494724) (lf 8657838145) (lf 8657838145))) (node (node (lf 1237135) (lf 1135020368882270286) (lf 6789167521225479897124) (lf 1237135)) (node (lf 1663171) (lf 1116994970222805036) (lf 1663171) (lf 1663171)) (node (lf 13282160193960349040712) (lf 1004411577950584844) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3227955) (lf 76971719622664) (lf 3227955) (lf 3227955)))) (node (node (node (lf 9740205143287027277830) (lf 3506553) (lf 134148204068872) (lf 9740205143287027277830)) (node (lf 59926403964941) (lf 8265042144118633463824) (lf 1098969576328986662) (lf 59926403964941)) (node (lf 7449731143) (lf 1117012562409111604) (lf 7449731143) (lf 7449731143)) (node (lf 16980582645) (lf 1098983323445657636) (lf 16980582645) (lf 16980582645))) (node (node (lf 10403094675) (lf 107212853116956) (lf 7453331359479384997900) (lf 10403094675)) (node (lf 64325255864357) (lf 8264979098121896673304) (lf 1062947375842787378) (lf 64325255864357)) (node (lf 135804116066455) (lf 8855401035659521736776) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980599021) (lf 882806688410271800) (lf 16980599021) (lf 16980599021))) (node (node (lf 12550627467) (lf 900827140072210486) (lf 7305712375291212873748) (lf 12550627467)) (node (lf 1548349) (lf 927827290380304412) (lf 945863679793578052) (lf 1548349)) (node (lf 1990885) (lf 122607492284424) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 1004418179181199434) (lf 3350935) (lf 3350935))) (node (node (lf 6510092321) (lf 1135030264486920288) (lf 801730900605157412) (lf 6510092321)) (node (lf 118211393167559) (lf 1008919572671741996) (lf 118211393167559) (lf 118211393167559)) (node (lf 15772246187) (lf 1098955282677751820) (lf 15772246187) (lf 15772246187)) (node (lf 3408193) (lf 747687700647411720) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335431) (lf 3195219) (lf 945849385739436040) (lf 1335431)) (node (lf 10773132750418740527108) (lf 6715317483540607893520) (lf 7748515306650433257508) (lf 10773132750418740527108)) (node (lf 48933166964745) (lf 837765192497971246) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584210991) (lf 945837291984273428) (lf 7584210991) (lf 7584210991))) (node (node (lf 24740957921293) (lf 783715955024183312) (lf 7231862344203410636812) (lf 24740957921293)) (node (lf 16040452263) (lf 9298275985030361579536) (lf 882798991359115306) (lf 16040452263)) (node (lf 794697) (lf 8265105215404137693238) (lf 794697) (lf 794697)) (node (lf 70926621122665) (lf 122606687420454) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10537312389) (lf 13086654508) (lf 909804096448970764) (lf 10537312389)) (node (lf 135801968418983) (lf 9150512885654113337368) (lf 891813888269008952) (lf 135801968418983)) (node (lf 1794139) (lf 9298140911126400680014) (lf 1794139) (lf 1794139)) (node (lf 974959) (lf 909830485197799484) (lf 974959) (lf 974959))) (node (node (lf 103914654638229) (lf 119857706909760) (lf 9002857866071852417044) (lf 103914654638229)) (node (lf 68723570745373) (lf 9150593952646429409308) (lf 1098989367538155594) (lf 68723570745373)) (node (lf 7315693605) (lf 129755190755336) (lf 7315693605) (lf 7315693605)) (node (lf 3490077) (lf 1098993770618060882) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 101160975794184) (lf 2483200005)) (node (lf 12282290311) (lf 7600842263873569800208) (lf 1062939679261392932) (lf 12282290311)) (node (lf 1646790) (lf 102258876825652) (lf 1646790) (lf 1646790)) (node (lf 7852679251) (lf 860280998322323492) (lf 7852679251) (lf 7852679251))) (node (node (lf 3154239499) (lf 1134996725959720976) (lf 6789167508031340363788) (lf 3154239499)) (node (lf 63225878470707) (lf 1080947480969183256) (lf 7231952437086679138354) (lf 63225878470707)) (node (lf 12470512453668770955282) (lf 981894675969933376) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 140754200461496) (lf 122606955724842) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 7896026202252887867526) (lf 95668450787374) (lf 6789140490831622602772) (lf 7896026202252887867526)) (node (lf 66524816023577) (lf 9298275989428408090648) (lf 8707746011679214305340) (lf 66524816023577)) (node (lf 1843357) (lf 9150593986731289870426) (lf 1843357) (lf 1843357)) (node (lf 1958111) (lf 1004413780731969604) (lf 1958111) (lf 1958111))) (node (node (lf 778263) (lf 1008916280780783688) (lf 1098959680724205588) (lf 778263)) (node (lf 11806208975238779568160) (lf 136347495333932) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7986798663) (lf 1004396184787566604) (lf 7986798663) (lf 7986798663)) (node (lf 3326247) (lf 134155384815720) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764917767) (lf 3457393) (lf 1098986069003108360) (lf 4764917767)) (node (lf 90068884532266470469812234) (lf 837748699823554576) (lf 7231952430489609371686) (lf 90068884532266470469812234)) (node (lf 893003) (lf 1080973869248479284) (lf 893003) (lf 893003)) (node (lf 2007157) (lf 945860936114782244) (lf 2007157) (lf 2007157))) (node (node (lf 1140957193) (lf 963877532842246168) (lf 9002812825677532119052) (lf 1140957193)) (node (lf 31339638579221) (lf 1116976278525083672) (lf 882803389405626418) (lf 31339638579221)) (node (lf 16443285653) (lf 1117015860944044096) (lf 16443285653) (lf 16443285653)) (node (lf 16846119099) (lf 105015306551346) (lf 16846119099) (lf 16846119099))) (node (node (lf 101165808427156) (lf 117660831105076) (lf 8707610881700160389140) (lf 101165808427156)) (node (lf 138001394393267) (lf 1080949679992504348) (lf 9003074060844199149628) (lf 138001394393267)) (node (lf 140752589668512) (lf 105012755791880) (lf 140752589668512) (lf 140752589668512)) (node (lf 17249018097) (lf 1099000917779185732) (lf 17249018097) (lf 17249018097))) (node (node (lf 1826959) (lf 1080981571400237142) (lf 7453250307880231714852) (lf 1826959)) (node (lf 15369576645) (lf 117653516058668) (lf 15369576645) (lf 15369576645)) (node (lf 1925227) (lf 945832893937762316) (lf 1925227) (lf 1925227)) (node (lf 3424565) (lf 738671705165299720) (lf 3424565) (lf 3424565)))) (node (node (node (lf 5033271307) (lf 3375485) (lf 6272559594774731063308) (lf 5033271307)) (node (lf 59927477723149) (lf 7896134284241535614992) (lf 9002812842170206535722) (lf 59927477723149)) (node (lf 113813078204559) (lf 1117024657037197364) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023543) (lf 1004396186532397094) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 89620667170844) (lf 8707709956493916209164) (lf 12013756563)) (node (lf 64325524299797) (lf 981868287690801176) (lf 9003074055346641010738) (lf 64325524299797)) (node (lf 1108007568553853078) (lf 8855419050058031251528) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17249050869) (lf 1004418177973239864) (lf 17249050869) (lf 17249050869))) (node (node (lf 1286173) (lf 1008913531129298998) (lf 8707664924895688933396) (lf 1286173)) (node (lf 68723839311931) (lf 1134992876326354972) (lf 1062957271447437380) (lf 68723839311931)) (node (lf 1990887) (lf 122608163454984) (lf 1990887) (lf 1990887)) (node (lf 3260681) (lf 111063493050442) (lf 3260681) (lf 3260681))) (node (node (lf 10805780625) (lf 1135043456478969976) (lf 7231952429390097743908) (lf 10805780625)) (node (lf 118210990497927) (lf 1080981565829988396) (lf 118210990497927) (lf 118210990497927)) (node (lf 8389533805) (lf 860278798225293332) (lf 8389533805) (lf 8389533805)) (node (lf 3522881) (lf 846766893925957640) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 90119) (lf 3293509) (lf 90165859352584) (lf 90119)) (node (lf 303139) (lf 6715299469142098378768) (lf 8707691955289546227748) (lf 303139)) (node (lf 8486430125394151096454) (lf 1117015860944044076) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 110016824881924623630630956) (lf 860288693830090772) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 9597722763) (lf 3359103) (lf 7305577262904345001996) (lf 9597722763)) (node (lf 1433647) (lf 9298086833846011674640) (lf 828755796904312874) (lf 1433647)) (node (lf 8781650092016033906830) (lf 900819985864589366) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130791) (lf 860290894061338662) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182728842672787832836) (lf 1008895937198424092) (lf 882782498684698636) (lf 10182728842672787832836)) (node (lf 1499191) (lf 7600959361861928157208) (lf 8707709980683172020280) (lf 1499191)) (node (lf 66526426882121) (lf 9298167929425630068808) (lf 66526426882121) (lf 66526426882121)) (node (lf 16980549869) (lf 101162049855544) (lf 16980549869) (lf 16980549869))) (node (node (lf 10478020867438799962132) (lf 102265520652346) (lf 7453313349478921994260) (lf 10478020867438799962132)) (node (lf 68723570860077) (lf 9150485866255372320796) (lf 8707773038774536716358) (lf 68723570860077)) (node (lf 1925283) (lf 122608834625544) (lf 1925283) (lf 1925283)) (node (lf 3293453) (lf 1098989372571549770) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335443) (lf 3490135) (lf 828760191729549320) (lf 1335443)) (node (lf 15369281669) (lf 9297861653864642740240) (lf 7453376408669798318116) (lf 15369281669)) (node (lf 57730333745221) (lf 8265069182209072152622) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040943823) (lf 105013293416468) (lf 16040943823) (lf 16040943823))) (node (node (lf 86321394720907) (lf 837759150552727568) (lf 738667311682322444) (lf 86321394720907)) (node (lf 1433745) (lf 8264843990133075312664) (lf 7748542331546732412970) (lf 1433745)) (node (lf 925713) (lf 927843783054721082) (lf 925713) (lf 925713)) (node (lf 66527500640313) (lf 1099000915765919782) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3691175955) (lf 10939269164) (lf 8707809035685718540300) (lf 3691175955)) (node (lf 9076653868811560468630) (lf 9150548914451132366872) (lf 945857082723811384) (lf 9076653868811560468630)) (node (lf 14698569883) (lf 9298276019115222040654) (lf 14698569883) (lf 14698569883)) (node (lf 2105591) (lf 122608163684412) (lf 2105591) (lf 2105591))) (node (node (lf 103914386137229) (lf 136350381572160) (lf 8707745989688981749780) (lf 103914386137229)) (node (lf 138551150198940) (lf 837765192095219756) (lf 134148204068952) (lf 138551150198940)) (node (lf 15906676933) (lf 134155384815624) (lf 15906676933) (lf 15906676933)) (node (lf 3522847) (lf 14966128728) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221601413) (lf 3195235) (lf 891816085010481160) (lf 13221601413)) (node (lf 1515687) (lf 927820693310439440) (lf 6936741474914936373286) (lf 1515687)) (node (lf 50033081278475) (lf 1135009369000722484) (lf 50033081278475) (lf 50033081278475)) (node (lf 7718199347) (lf 1004403882979688484) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731956875) (lf 878297595049787416) (lf 7748398199865981878284) (lf 9731956875)) (node (lf 92487031319405306755432466) (lf 7895990173451506008088) (lf 828760194950823986) (lf 92487031319405306755432466)) (node (lf 16309182611) (lf 981897974504865856) (lf 16309182611) (lf 16309182611)) (node (lf 8255332411) (lf 1099000916034355242) (lf 8255332411) (lf 8255332411))) (node (node (lf 48932092846101) (lf 927837191689322542) (lf 738671708655091732) (lf 48932092846101)) (node (lf 136901614297241) (lf 927827290380140572) (lf 891816087292264508) (lf 136901614297241)) (node (lf 794719) (lf 9298240000213807661152) (lf 794719) (lf 794719)) (node (lf 8658067569) (lf 107764958036036) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319055) (lf 1135017068199903304) (lf 6567788577942053109796) (lf 1319055)) (node (lf 1597507) (lf 1008906378532012076) (lf 1597507) (lf 1597507)) (node (lf 16577781927) (lf 1004403881369075724) (lf 16577781927) (lf 16577781927)) (node (lf 3391789) (lf 738667307118723080) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355901063) (lf 3309941) (lf 111057654333448) (lf 13355901063)) (node (lf 1053944578863022218) (lf 1008885487811166224) (lf 8707709970787567370278) (lf 1053944578863022218)) (node (lf 892997) (lf 1117005965339246644) (lf 892997) (lf 892997)) (node (lf 13724936103172250681444) (lf 122606553071652) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1204243) (lf 1116999920173121560) (lf 7748461250260765179916) (lf 1204243)) (node (lf 29140480991253) (lf 7600878297068635340824) (lf 9002902918560800620594) (lf 29140480991253)) (node (lf 65426915254343) (lf 8043708267617806041160) (lf 65426915254343) (lf 65426915254343)) (node (lf 14020102025499227619436) (lf 1062947375842844722) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 6107389979) (lf 138549404860468) (lf 765693306419363860) (lf 6107389979)) (node (lf 138001260109979) (lf 7379535384781250838556) (lf 8707755023276515573828) (lf 138001260109979)) (node (lf 942183) (lf 105014366601224) (lf 942183) (lf 942183)) (node (lf 3187075) (lf 108864469663814) (lf 3187075) (lf 3187075))) (node (node (lf 4362346525) (lf 1080983768276009050) (lf 6789203550022498926628) (lf 4362346525)) (node (lf 47834058006599) (lf 927851479636181036) (lf 47834058006599) (lf 47834058006599)) (node (lf 16846266603) (lf 105012756545548) (lf 16846266603) (lf 16846266603)) (node (lf 3359035) (lf 882786895388639240) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 846767993437601800) (lf 1106053)) (node (lf 1351843) (lf 8043465042451602014224) (lf 7748479277853414228004) (lf 1351843)) (node (lf 4899528773) (lf 1135043453861691436) (lf 4899528773) (lf 4899528773)) (node (lf 1135039063399416036) (lf 1004406080929234964) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 11476787339) (lf 89620667195420) (lf 8707529812508821061644) (lf 11476787339)) (node (lf 11142328850567594852390) (lf 8265123208911926280208) (lf 846770194340085802) (lf 11142328850567594852390)) (node (lf 647185) (lf 1080963973643763766) (lf 647185) (lf 647185)) (node (lf 16577880247) (lf 1004410480183771174) (lf 16577880247) (lf 16577880247))) (node (node (lf 10182836931263069331460) (lf 1116982328255512604) (lf 7453376395475658784780) (lf 10182836931263069331460)) (node (lf 93696104730989123407855638) (lf 8855337958876459368472) (lf 7748515317645549535288) (lf 93696104730989123407855638)) (node (lf 53332287234073) (lf 8043744299713359953998) (lf 53332287234073) (lf 53332287234073)) (node (lf 9445872513900345131196) (lf 1098983324787834936) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 86322065875085) (lf 1008913531397734458) (lf 9002839851673342902292) (lf 86322065875085)) (node (lf 68723839311925) (lf 8855364982673246896156) (lf 1062958370959065158) (lf 68723839311925)) (node (lf 1876069) (lf 115455096930312) (lf 1876069) (lf 1876069)) (node (lf 3195157) (lf 115455096979538) (lf 3195157) (lf 3195157)))) (node (node (node (lf 872488965) (lf 3293529) (lf 97862440861704) (lf 872488965)) (node (lf 56628540203047) (lf 900799095143497744) (lf 8707755005684329529380) (lf 56628540203047)) (node (lf 5973286921) (lf 837769590141796404) (lf 5973286921) (lf 5973286921)) (node (lf 1974385) (lf 1062930883168428052) (lf 1974385) (lf 1974385))) (node (node (lf 79174300680324) (lf 900827137522073616) (lf 6567788564747913576460) (lf 79174300680324)) (node (lf 16107552912) (lf 83566373732376) (lf 8707809052178392956970) (lf 16107552912)) (node (lf 7584096273) (lf 1135009369000771642) (lf 7584096273) (lf 7584096273)) (node (lf 136905775554745) (lf 882810541734133802) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12282175639) (lf 119857706909740) (lf 1098955282677694476) (lf 12282175639)) (node (lf 66524279136309) (lf 9150566928849641881624) (lf 1062950674377801784) (lf 66524279136309)) (node (lf 1843419) (lf 9298140915524447191126) (lf 1843419) (lf 1843419)) (node (lf 2056439) (lf 1062954528037240892) (lf 2056439) (lf 2056439))) (node (node (lf 6936696433977169445004) (lf 927851485340483656) (lf 9002902902068126203924) (lf 6936696433977169445004)) (node (lf 532543) (lf 4295393324) (lf 532543) (lf 532543)) (node (lf 15369543845) (lf 860277698176778252) (lf 15369543845) (lf 15369543845)) (node (lf 3260709) (lf 134153237332056) (lf 3260709) (lf 3260709)))) (node (node (node (lf 882795696851353733) (lf 3178857) (lf 103361072824328) (lf 882795696851353733)) (node (lf 32438747504683) (lf 1080943082922737680) (lf 9002776811174164250662) (lf 32438747504683)) (node (lf 129206509461643) (lf 131948912050228) (lf 129206509461643) (lf 129206509461643)) (node (lf 16443662515) (lf 882795693293994020) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892706443) (lf 837753098071392280) (lf 9002776796880513089548) (lf 13892706443)) (node (lf 837769598262853778) (lf 837753097467363352) (lf 7453331380370105925682) (lf 837769598262853778)) (node (lf 1728661) (lf 981902372551442496) (lf 1728661) (lf 1728661)) (node (lf 16980599019) (lf 1004406082942500914) (lf 16980599019) (lf 16980599019))) (node (node (lf 101715094462613) (lf 1080959579020197934) (lf 6272640663966070390804) (lf 101715094462613)) (node (lf 33539064487979) (lf 1080949679992438812) (lf 9002920938456868274236) (lf 33539064487979)) (node (lf 1843423) (lf 105012756471820) (lf 1843423) (lf 1843423)) (node (lf 8658034785) (lf 107759119622212) (lf 8658034785) (lf 8658034785))) (node (node (lf 1269903) (lf 1008919579315667022) (lf 8707610890496253411364) (lf 1269903)) (node (lf 680003) (lf 900822184887795756) (lf 680003) (lf 680003)) (node (lf 66528037642341) (lf 882810539720867852) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457327) (lf 846753699786227720) (lf 3457327) (lf 3457327)))) (node (node (node (lf 79791760533807327459983364) (lf 3424633) (lf 129749620555784) (lf 79791760533807327459983364)) (node (lf 59926403964965) (lf 7600959357463881646096) (lf 9002893904764476096550) (lf 59926403964965)) (node (lf 1495254454881517580) (lf 1117010363385823284) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 139104933028083) (lf 1062954526426628132) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5570256915) (lf 107212853051420) (lf 9002839847275296391180) (lf 5570256915)) (node (lf 33538930286613) (lf 8855256894083166552088) (lf 945853785262669874) (lf 33538930286613)) (node (lf 103367511432038939215151126) (lf 9298086864632337252424) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14020088513050675347516) (lf 860290895269298232) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14698127515) (lf 878304194132918326) (lf 6789203541226405904404) (lf 14698127515)) (node (lf 9224227824150620029082) (lf 9150422815860589019164) (lf 909834883848290372) (lf 9224227824150620029082)) (node (lf 106994141370981130044981282) (lf 122606686879752) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293443) (lf 1062972120894373958) (lf 3293443) (lf 3293443))) (node (node (lf 6509830169) (lf 1080987066810892384) (lf 7453286336677250744356) (lf 6509830169)) (node (lf 98530627489893313900199942) (lf 1080973869248479276) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040943787) (lf 1062926485121916940) (lf 16040943787) (lf 16040943787)) (node (lf 3522875) (lf 81370839941128) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597573) (lf 3211601) (lf 882798990016725000) (lf 1597573)) (node (lf 1351717) (lf 9297843639466133225488) (lf 9002857874867945439268) (lf 1351717)) (node (lf 7047028807) (lf 1135002771930906670) (lf 7047028807) (lf 7047028807)) (node (lf 138554573168868) (lf 1004411578487455764) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 13624500363) (lf 878285499884830736) (lf 6567779557548658819084) (lf 13624500363)) (node (lf 11745452175) (lf 9298167898639304491024) (lf 7305793452179133595690) (lf 11745452175)) (node (lf 7584096335) (lf 8855337975369133785142) (lf 7584096335) (lf 7584096335)) (node (lf 9150697582724241866934) (lf 105014501244966) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 86321931657349) (lf 95668450738220) (lf 8707754992490189996044) (lf 86321931657349)) (node (lf 135802102669491) (lf 8043708241229526974488) (lf 9002893914660080746552) (lf 135802102669491)) (node (lf 12691792317210438467608) (lf 8265123242996786741326) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1007727) (lf 1004410481660166204) (lf 1007727) (lf 1007727))) (node (node (lf 10537361549) (lf 109964249595968) (lf 846758099712180244) (lf 10537361549)) (node (lf 33538661785629) (lf 8855401011470265925660) (lf 9002956974950468698186) (lf 33538661785629)) (node (lf 7047258149) (lf 12818645000) (lf 7047258149) (lf 7047258149)) (node (lf 3424537) (lf 122609640210514) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409392645) (lf 3440987) (lf 882806686598234120) (lf 1409392645)) (node (lf 10847144912192639614982) (lf 1116971880478507024) (lf 8707773020082839044132) (lf 10847144912192639614982)) (node (lf 13490503876) (lf 1080963973643681844) (lf 13490503876) (lf 13490503876)) (node (lf 17248952557) (lf 1099000914557960212) (lf 17248952557) (lf 17248952557))) (node (node (lf 1171471) (lf 1008895936393117712) (lf 8707610877302113878028) (lf 1171471)) (node (lf 63225610018867) (lf 927825091356885016) (lf 1098971775352242218) (lf 63225610018867)) (node (lf 12470512453668972421186) (lf 9298167921729048674362) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 1153058410315284664) (lf 1004411579963850794) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12282159239) (lf 136350381572140) (lf 6125057704176870785044) (lf 12282159239)) (node (lf 35737953542169) (lf 9298167903037351002136) (lf 7748515319844572790844) (lf 35737953542169)) (node (lf 1794205) (lf 9150666042126304673878) (lf 1794205) (lf 1794205)) (node (lf 2023663) (lf 1004411581708681284) (lf 2023663) (lf 2023663))) (node (node (lf 221207) (lf 981894680869027912) (lf 9002920916466635718676) (lf 221207)) (node (lf 1564859) (lf 119852807651372) (lf 1564859) (lf 1564859)) (node (lf 7986815079) (lf 1004393985764278284) (lf 7986815079) (lf 7986815079)) (node (lf 3211559) (lf 129749620686943) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617319431) (lf 3342697) (lf 107758045659144) (lf 2617319431)) (node (lf 32438747488267) (lf 7379517363785671557136) (lf 8707664934791293583398) (lf 32438747488267)) (node (lf 1053962173196812426) (lf 963880277192015924) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846315699) (lf 909832139095752740) (lf 16846315699) (lf 16846315699))) (node (node (lf 7600842263877932630150) (lf 900827138058944536) (lf 7305712370893166362636) (lf 7600842263877932630150)) (node (lf 8929061901273685835922) (lf 963853888912785432) (lf 9002857882564526833714) (lf 8929061901273685835922)) (node (lf 2007237) (lf 1008926169741606976) (lf 2007237) (lf 2007237)) (node (lf 16846315707) (lf 891817741525762098) (lf 16846315707) (lf 16846315707))) (node (node (lf 828750302635278484) (lf 10939269172) (lf 7453232284685629177876) (lf 828750302635278484)) (node (lf 94905178124558541550600218) (lf 85766202359836) (lf 1098981670956761148) (lf 94905178124558541550600218)) (node (lf 1843297) (lf 12818645087) (lf 1843297) (lf 1843297)) (node (lf 17249050873) (lf 1062972120760156228) (lf 17249050873) (lf 17249050873))) (node (node (lf 1564823) (lf 981902379597906006) (lf 6936741473815424745508) (lf 1564823)) (node (lf 1728707) (lf 1135009369000722476) (lf 1728707) (lf 1728707)) (node (lf 13282196222757368004680) (lf 909832137485139980) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3277107) (lf 76972793364488) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9740205143287027277828) (lf 3539321) (lf 1099008059235991560) (lf 9740205143287027277828)) (node (lf 33538124849165) (lf 8855337954478412857360) (lf 9003074048749571244070) (lf 33538124849165)) (node (lf 61028197556295) (lf 1080987063388209204) (lf 61028197556295) (lf 61028197556295)) (node (lf 16712114405) (lf 1098968476817285156) (lf 16712114405) (lf 16712114405))) (node (node (lf 12013707411) (lf 819744752848519196) (lf 7748479264659274694668) (lf 12013707411)) (node (lf 64325255864341) (lf 900803493190172696) (lf 1098976173398622258) (lf 64325255864341)) (node (lf 1108007568553951430) (lf 9150548940839411433544) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139105067180221) (lf 1004410481391730744) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14698111115) (lf 963877534855512118) (lf 7748434233061047418900) (lf 14698111115)) (node (lf 35738222026805) (lf 1008892084880932892) (lf 8707809066472044118084) (lf 35738222026805)) (node (lf 1876163) (lf 105015708942344) (lf 1876163) (lf 1876163)) (node (lf 3178761) (lf 111063492919370) (lf 3178761) (lf 3178761))) (node (node (lf 10805813401) (lf 1117024662070427760) (lf 8707664933691781955620) (lf 10805813401)) (node (lf 127007486189767) (lf 1080977167783411756) (lf 127007486189767) (lf 127007486189767)) (node (lf 9224444023324234301610) (lf 1099000914021089292) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440961) (lf 765702099425329160) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597575) (lf 3277139) (lf 93464394285064) (lf 1597575)) (node (lf 10773348927599370608674) (lf 702640711002193936) (lf 882795692824231972) (lf 10773348927599370608674)) (node (lf 57729259986953) (lf 7600959373956556062766) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449731119) (lf 1004418175557320724) (lf 7449731119) (lf 7449731119))) (node (node (lf 1946296333) (lf 878297594512916496) (lf 7305649320498383061004) (lf 1946296333)) (node (lf 16040452239) (lf 702645107706527768) (lf 882798992432857130) (lf 16040452239)) (node (lf 925769) (lf 8855446061760190873654) (lf 925769) (lf 925769)) (node (lf 66528306077785) (lf 1062954526560845862) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 702645114753925252) (lf 100066497314860) (lf 909804097522712588) (lf 702645114753925252)) (node (lf 7010591510958326464662) (lf 9298086838244058185752) (lf 8707755016679445807160) (lf 7010591510958326464662)) (node (lf 12765570287405265141786) (lf 8855446074954330406990) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 974943) (lf 945859282216828988) (lf 974943) (lf 974943))) (node (node (lf 10805813397) (lf 123156241842240) (lf 7305793440084505690132) (lf 10805813397)) (node (lf 139100906021021) (lf 9298167905236374257692) (lf 1062960569982451786) (lf 139100906021021)) (node (lf 7852564549) (lf 129749620613128) (lf 7852564549) (lf 7852564549)) (node (lf 3522845) (lf 1098993765584724050) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630683653) (lf 3408225) (lf 101162049536008) (lf 4630683653)) (node (lf 15503646887) (lf 8264925050528321617936) (lf 1098968476817227812) (lf 15503646887)) (node (lf 1646788) (lf 900822184887795764) (lf 1646788) (lf 1646788)) (node (lf 7852679219) (lf 1004396186398179364) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301723147) (lf 734172511369134104) (lf 6936741460621285212172) (lf 5301723147)) (node (lf 63225878437907) (lf 1116976278525018136) (lf 7305739413381651562546) (lf 63225878437907)) (node (lf 14698602707) (lf 1008916274136809536) (lf 14698602707) (lf 14698602707)) (node (lf 2056315) (lf 105014769811498) (lf 2056315) (lf 2056315))) (node (node (lf 1253401) (lf 837765199141748782) (lf 6936714443421567451156) (lf 1253401)) (node (lf 11511056563710617616408) (lf 85765396987932) (lf 9002893916859104002108) (lf 11511056563710617616408)) (node (lf 16980385949) (lf 9298167939321234718810) (lf 16980385949) (lf 16980385949)) (node (lf 1958079) (lf 945863679390810175) (lf 1958079) (lf 1958079))) (node (node (lf 778255) (lf 1080973872671359048) (lf 1062930883168501780) (lf 778255)) (node (lf 11806492703664705601592) (lf 138546787024940) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6912794663) (lf 860285394758287372) (lf 6912794663) (lf 6912794663)) (node (lf 3162411) (lf 1099008064269221996) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4765048839) (lf 3482023) (lf 108857557303304) (lf 4765048839)) (node (lf 102816082649227) (lf 8264979093723850162192) (lf 828753596807315494) (lf 102816082649227)) (node (lf 614413) (lf 1117002666804314164) (lf 614413) (lf 614413)) (node (lf 66528306159669) (lf 945846088077295652) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10035172900632860393480) (lf 981891931351760920) (lf 6936804511016068513804) (lf 10035172900632860393480)) (node (lf 64325255864371) (lf 1134990677303001112) (lf 882803390479368242) (lf 64325255864371)) (node (lf 134154513055892) (lf 1135030259721961536) (lf 134154513055892) (lf 134154513055892)) (node (lf 9298289549712696230074) (lf 122607492595762) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1269787) (lf 119859854393396) (lf 9002758786880050085908) (lf 1269787)) (node (lf 103916399583387) (lf 1116978477548339228) (lf 7453376426261984362564) (lf 103916399583387)) (node (lf 843877) (lf 76972189384712) (lf 843877) (lf 843877)) (node (lf 17249018081) (lf 909835989198389318) (lf 17249018081) (lf 17249018081))) (node (node (lf 8191210140627507527822) (lf 1117010368419266646) (lf 765702102512386084) (lf 8191210140627507527822)) (node (lf 13490495621) (lf 123151745286188) (lf 13490495621) (lf 13490495621)) (node (lf 7315742795) (lf 1004418175020449804) (lf 7315742795) (lf 7315742795)) (node (lf 3359031) (lf 765693303332175880) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2885804043) (lf 3391869) (lf 6567707499954620760076) (lf 2885804043)) (node (lf 11068316684945203691532) (lf 8043708236831480463376) (lf 6936804527508742930474) (lf 11068316684945203691532)) (node (lf 1071978770998051014) (lf 1135039055815114804) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8121147479) (lf 860285396503117862) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161436819) (lf 107212853215260) (lf 9002857861673805905932) (lf 14161436819)) (node (lf 64324987297813) (lf 1008889885857677336) (lf 7231970454783723536440) (lf 64324987297813)) (node (lf 9076798001593970114710) (lf 9150566955237920948296) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224719037) (lf 105015709204536) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 33537051025421) (lf 1080971125167358006) (lf 9002812830075578630164) (lf 33537051025421)) (node (lf 33539064504365) (lf 7600959364060951412764) (lf 1098986069003272260) (lf 33539064504365)) (node (lf 1892547) (lf 107764957872136) (lf 1892547) (lf 1892547)) (node (lf 3293449) (lf 111057654505546) (lf 3293449) (lf 3293449))) (node (node (lf 15100813465) (lf 1135043458626453624) (lf 7305739405685070168100) (lf 15100813465)) (node (lf 127008023109831) (lf 1117010363385823276) (lf 127008023109831) (lf 127008023109831)) (node (lf 68727060930605) (lf 1004393986301149204) (lf 68727060930605) (lf 68727060930605)) (node (lf 3547567) (lf 882795691481792520) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p37452 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x170c3a042c5841a0b12656c385072232b2a41c6d306dd50a63ac9428a90316e402c947f8bae51f6039947b90aa1dfe41e877ea8f302e41494371876e0dc2a3bc3b70da60dc2a3ac5f5012e099aa39c7450cc61baa5ccc5950bad146627185189557082c03d825c8abb1d842ae4aa5a8e64dec20f936294e32a945558b990a2629c40508be89557142c2848b8701462fc2552caab154a141c50580a1156951ce2158415271951c62898cf297332e645ff809d1519404e28585050a123412552caa5141a027455c4aab9556285404e8abe987310ac2ca83da9863404c8b0814525092b365718acd28e230c419e8c38a8e30cc419a8c50959b2b8c56e8acd06662b42a37c049023d51b639787250d7551ae09884faa8d3070c0e68154a8cf082c042825c8453083c1144807907a201aa32c1c3039a056aa31c5ad0cf55186075803d05fe503ca2fd40502151e4e41e879284530114114545d8b4a1c2433d545b90121e563f88794a8b315cc2ba86de8907153c0658482a8af1d2c1e047718b3200cc3b85455816a1d5c3a0545387a615542a9840aa8a305240a29182a89f051408553f18c7e03a433593f1058d1f4643c87d0a89b18042fe8c08a89707f4a24c0cb01c905760ae85a10b3a4e120aed2230b3248920acc159038a0572a23c0ff09910c3e1d9830ea88b1dd4401544387a6018c06a840aa8830234229543f8aa604e4015816903bd50f63f987cb91121f2aa1dc1c903b6039241fc83f0f3722043cd54398262056a05ac6cf0d9a1632058c0b1002202d2a1bc08d08a94fbe2aa80d527dd50d60468456a86717c42c654318ff621064218840a85f07f40728155011a50b602180f3005550ae1db86db285318843a0542580960f8aa0fc65901fe0b4aa0bc2eb01d20432a09c59704454cb62df805f07e54c9e9e2880b80e21de63d5877590f61de23b8c20705f609e4112422184424ca235ec4672655088635e822104951dae09f8072844340f43ba82210b4e4cac3b5876788ba4c8a110d03d0d7a480c1038775282e4cb42c785790aea4c443b3877104460bfc17d82e923124c0c96280f705aa0b4c1ac813b250a08848748043034e047c0ad81fd01691dc681e931108561dd43b59323079a163c3b847678aee15c499387668ee31ec43b8880707b51d9e81e931108561dd43b59323079a163ca0587671015502e40083da901740f498d8059262210ac3ba876b26460f34405847327c14c9e034843f08111af681e85af26221dd43b593230b52118499546b98d7a1c9c35c4851835a02ca3bac0350066507c988476ba82615dc2b9876b079e4c9c29284568ed7504ca0b932d0b1e502c98885af0b4e480c995846b21d2011c42887b30eea208c3b54851840e4f14111827905fe02cc98181a723111dae318903d086215dc2b9941308ae14742c785790f561dac42885d50ace16e42dd931b24be01a401580e70a4a5092a13c0d9015d509625e9326a817505c9969413207a10aca1288030ed61de440087671036509c28e852528164c9c8c4863d097a002423490e9008606a405680d900e1509ea0985770ae6115aa12c58f07b5504e81e858f011a43a4017942526220f2421583db207a0234874802f012e4a14a09858f100e1dc43d89427265616a49e29202a84f023423590e8a84b023487485a708d64caaa11c70d0c25508610382fb04d6089242cc86b10b1507e2d79202a83b1b9433554178b4a505c995541b83ee0e82a0cc1fd02b5505e2d5846726211db63b688650cd5505634a813b0645504e13a826d265616a490142218076082c13685a304415046075810ca81f168417f8224a81b1a5409d84faa8171474292932728130f3c31e80eb0979501e08694058f5e1e4642d8790a807070441a88810f45500602383e2a7ff049433f814d0d5a4ff63cc884310e94fee04580aaa7f3153c2ae53f587aa4fd29fbd3f702a2047a9fbc0f303be053c08f53f58bea025c22a53f381160a5413240f5823e008407980e3015503ce07a80f303bd4fc63e8887910c54f9e2eb87b5a7ce1ed29f7c62b09054f4e10a93d2a7db155424147bd8eea1ef2408c87910214fae2d693daa7d31d9c40553e790f2213a9f2c5e10bbe47723dfc8790f7d4f8e42788630fad207e3b6881ea7c316e41f853df8ed621423ebc5d70ace199a3e9c76d0fad1ede3db887b0fa54f7643d87b68fab21e43da47c18faa21ac3e053db841e08a230bc5bb0bad04e609a81390055184e30b85730c254f6609b813300554f5e096812b005532463f3888910f90f0e1d783c295e303dc1694ae395e2324419d832f15c532465788c91065a2c0a578c33906560cdc57853d584220a8413053d381ee193c16953d1a7a24c94236930ca7a311942319314a79f11b499a53cd8422007c2bf8240a7970c4c1a553c9a78e4ce4216933aa78f1094211904ea78b081c11053c1842215f41658240a77b4efc9e093bca787434c84d82e921fd4f069e0921705b64b5a9dfd3bf05e20b6417691f8a7830b7c17a91e8a77b4ef49dfd3bf05ca0bec8f353bfa4120b8496553bda3f64aec1749308a7774c143189306a773340c2528a76a76f1274250848915014ed624f84a3091a33a29d9c06100ca077a9d8c343025e05629d7d3af276200bc0199078a7634ebc7ee80391f894ebe0188037007a3f1a9d6c1f50781) (ReplayFast.packedGroup 6 0x54560c495138f3a1feaa72d4e507b554463298696a87f02a4a1f550f82d205ac015550d82da51daa85c68d0e8154263298740aa0f187c148550580924f6aa81c5d72a034f7c3d554ff87621ea411254fd82c20dec0c454cb872a532aa7dc391177953b60b086c306ad539e2f582628f1353b415694e70f1214f463c54f98e9653de1e194f58dda53ce42687f4a9e3045c088802aa9db539c63e94ed03f6129c2468a5118ce06b4a2454ef904a13c2a76cc7d094631e2a75c11902b1539e1d594e729d314ec63c54e7894631f41568789894a29420a6c14d0f2e1e22a72c7b31011538e0ea8152a9c34f6419254df8dba14b2a6ec4bf0a59536e341812909e153660978322a9af15d416954d5808602b2a61c5fd0e8e058c36084430dda530c291479f8f361e8a365c79f1109059e0b386cb06ad534e864827b256552ce3e587e729660a42a68c1c703aa0552a67c12f06495336a5883c2a9971d2c1e154c98b921022a63c1cf01c953160b186c10a45530e3f88882a983512c56e54bf87ca10daa5ec3f5090152ee1fa84850e6e13f2a5cc1e7296f1d4c1e154b584024fe2a59c71706ad52c63c587faa95f07d43aa83c30fea1f1c140c27f08d60a02142c3c3050a1f243fc54a38eaa0f0a41fc83f031152361d8878d021552060b18188a8f302340594c6f8916128c6338c7d019618942428c5107ea31bca4348618ffa21823ccc7990ff5518630f8292a8af207c402544f8d821482a17c1d502b550a60ff93f8a843201c3d05417811e025c9f6541383822122a07c6250909502e2cf94a2a7ff07dca5753f38c4a18e29f8c3f509f94f8e07f865905a94f8642686f0a75b0f54a1753278b3e502a07ac04301e91f5e2c987d69873107ca40488d841a4fc2445c033264d222628593fe910f164c9f148818062513a43fc03518711b3e367942890f70844a464879876a51e2438c3af28ad21ae103946090cb0f2c9f0485f807a503a42ec5a12841210e1039412907b00fca0b48398d0e1aca224c21327e50b0610682c0843b081c10e43c5875e0f12148c3b505210976105825c84b7082c12d43f3879a11221f6c3cb07d90ece1e583f286230ecc1884237841208da119c209046508d61048234846308241184293876a0a4a146c3b505190a3e1da828e8447081c111421f840e087a112c20704490b1e10682c68587083416147ff875e4eb21e0c3af07810efe1d783be877b0ebc1de44bb879e12ea1f7c3cb07dd0fc61e583f0896f0f3c25b44b9879e12e228fc5490a3d148e2a485228ee71ffc3b947fd8ffe1ff23f7c7ff0fdd070642181c08f3b210c3ce48139086204a3f8c84310711e2e421878a8f33210c3cc400d8fe200323d9c7f10f651e063f887808fb31fc43ec4769907a1da2417c83d105d206641e88188f0f20f43c34821907a208242dc85f10b91f3e42f87ce8f93217c3e447dd90e21f72412c87110492136440887e906b220441a47e991021fa23edc8810fb51f1e44087c6908f2224423476f91121dba419c88910651f9e44487e68fbf22243ef484b90b62192416c85b10591f9642d87e48f0721ac3c1482b90f620aa40bc87b102d1e9e43c87a6876321e41d8481b90f2206a391c88d0e4521264458722908f221c391456f909215ba422c8470add1e9e422856e8f4b21342b747a1909615ba0e0c7a503811dce3d381c08edf1e840e0400d8ee600323b4c76f00191d963b4800c87631d94006435587620d521abc3b106ad14862a4852089df152c27744f18a9613c225ec3cf0979156e2a3855aa93f084ca4f549783ea525aa49c3b7292515762a7855ca8d7154ca354cad842632b2a41c3b72905519e2f19466a8830f54a2054478cb2511aa1ac3d5286950de1ea9436a65b0f2c996542587a25092a00c3d128010a961dd82a4890f1554243426184260982132c21304c9098e109826287c70f441f1445987aa1162229c3d508a511461ea845095e3085457844818aaa120223fc55508fd12162aa848486430ee4190432587720c92193c3b9064d0dce1db837286db0edc1b6436b876e0daa120c2110481099e1098266a7ab023c9ea42cf842a0b3a169c21505a513261eb84c888130f4c20444ff8aa613fa27ec55309f913ee2a984fa863f0ee418f432387720c8a16bc21505ad0b4610a82d085ab085416a4269842609a2205c3d30815101e1e9840688070f4c201440587a6101222ac3d508a9115e1ea845689ef154c27b44f98aa613e2296c5510a5903461e980d0a9330d1ca4c5475842651d2a06c5532819507e10a941ea82b0ee4a0a479790e21e5aa57c11902a91e8e3d181c098df141463754ad807e0f6aa55c0eb291152a62be867aa94f1f8c413c843104d1f8643887e0a94b05b40d754a38cd20f6c4038866a94303a4a44549f852e023c132549d8f26219aa4dc6090c161632068c0690b92102a066c0d1019a00aa1edc3c907b552661dc868b025e0c8aa4bc5470eaa156aa4ac1e706f605840c3479f8ffe1e7aa43c1f5290d524e369836ca923188c310858ca91f0ee4097831e90df21c4437548d852a098aa45c46108da448aa44c3c9007e042ca2d83da97ab0f5c1e884de96df2f545bd8b6f06f22d42a43c5470eaa156ca1883c2995b0f542fa858c97ab32b45f1837b17a9521602193fa86df0edc1b745c7838607340a945c38b8e)) (q (ReplayFast.packedGroup 6 0x6412055e18bd250d2aefc0190159577602181a928f1576ea898186abb310441ed55d7829201caaeac5252869574e38695d1835a0e9aae7c1ad076e573638583a6ab97108c1ed55c98d3e19a2ac8c17d2b21571e1db83b92b8b03fc32c82d6ab5717a430655918dc20e9a743c2230eda1eba3e0c8590c0d000e001800504ba1f041634e8399c20cd46474e7f876e0eecadc4e7b97c60cc45e54e39876e0eeca734dfda93a042a6dac10b293a19a26b6c1a707412b462d78228959f39ec6fe95911d0e39fc6da8e3903ae0edc0e482491ada054c741814315a22b3c1bc8aaeab2339ec6da8e3903ae1cb40e483b90e7656fc12481531d062b3438586b49d4b0edc0d683a09cff0edc1dc82fd05c63a9473f8e9f8c9e0b4274dc5a9045139ee6da8e39009239eca8e8e9e9cf739ec74d8ea507720edc6408e7f0e6a1cb42fc95911d0e1c3c17286e518a62d841bd8c46ab2339ec1db83a09cf73a6c1dc83b7190239fc6da8e3900920eec9ed85730b52098c74f8e7b035617e47528735076e1cb4743870f05ca1b941a78c469d3736d471c8e9780924faa745c5f504d136d66da95911cfe3a6c1748ea505ce37f46b680331d2e1ec49e285a309ba3a2a6dad5911cfe3a6c1748ea505c23a1c1738dfd076e0e841d181a70e1236d274bcd6d00663a5c40395ab1d16168cac755abab2239fc74d82e71bfa0ba4ad555bda7da102aac7c42907b53a6e74d85972b1e3a2c02088430f62201c1ed84271d2d563e74d95bd1bfa563c01e88430f621e4c0858e97028a35b2ae1c1af030257065ab8b5506fa2d82adfc3b7074556f674d872d0e7613747528e970d6656ee34f8788ab73022c13055b78216501442155b58d320d2aad9c41f0b7201641d955b1807a56be08595ada80a088aad5c4dd1d4956a620985b91731569e0209564ab4b191c07884baab47075c0e4815aab43051c085559f8e5a1cec35d559d98662b4c1988c48ab371cb439d86b6ab2f565c1115591876e0ee416882cf1902193c0738dfd1d4a0bfc01e85a104461ec43d787931096042cac8813f0d320d2c5668e82ab330894acbc6692b2b212c3d74db59d3e09ec6da55938e120e8aac8c3b707720b4431d864f0cd23a92ac7c3b70772039c07482cf1cfd529ea5384f089df142c277558d871e21c2094c37d02521a0c159832b061e21c4ac5c7df0fe55626ac4958b19d2126c53a558b895e125c537558994ee33ac24c8d02aa13195ca8455879486129462655858d861bb2ac1c03d0439560604f81e5031155fe2d59400aafb0734296557b903e15baabcc13102a955de01985a105ea55d60398779044555ce3ab86750d6d55c63af86b6aadf031c064802aa96352c41e2556d82c21b0c1aa556b8d260c9aab4c75f27f10c4634181290621559e1ce824f29d913be092867f09dd55962d183daaac700cc421877900ed557628885051a7150b6045821328595136aae944d1809558628685110a0613dc584483f907e156aaafc33502461a04188555da89a18146a3555baab64cbc35193aaaab71a7c3539330aab351c459a8b0d0a0e2c8aa38d01328e234caaaacc0717da144c55d5551aaaa143caa85557827613faaaad55319ee144458455538a06141458855518a1a1404593554f8cfe1aaaaa6c6010bfa303aaa5cac10bfa2af2aa4c601167554d60f6838f0e960cdc1e04a85aa6a2a1454a5535894a54d2a7bc74b0d8253daaa3c3b702da077aa8dc0d30c4a546aaa2c16d06e153bea7787f6aa53099431395289a43123469055439a8a122c69255418c5603542424c79825231e20b3c379049e059aa9fcc81277954ee1ab953b078554f61ab953b8fd21fd2a9cc08b0f9317ac13247c58c3a0de412782830f8a1f243e587f9052206cca5b5537a87a0a42a86c39f2a19528e0fa94a2950b122c5425535891e3482a99d533150a124453c55338956126467655318916129424e8a6eaa5f0cac52d552d839e527c1b841138226046c015552b897e13eaa93c5a50cf5549602b8236a9f71b043764c5198a2061aa74c133063d320607b82ce98fb04ec27e4c798d060c3a63ac15b02b2046c9eb4c678036047a62fc6cb031131463ce87ec988b4f7c42247c38f261f0a5dec4bf28192d7e9ef880294a307e4a2447898f122d7c5288bbc96bf1e245af8bbd8a8232025afcbbd18a21e243a5860516be31e40fa94f70d8214dc63a4b5f8a7a1e22528cc5107262ef23c4cc6729d231445af94fb18be026c62887552a4a31f46338b5f03ce1e24a8b8a5102be0584a3b8c4498df0e44a8b4c5f98a22d7c24e8c5f29f631baa92cc67094653a2a7ec7970fee0f12633cb5f18a2079c3c48c81072a1d2ca6587fb0f3a549463e95270136545ca7e815f02c6311463a86dd06e229442978c7894a3022c528848b18ce0aac070862504ca54a62fa93ecaa4f2d7c62881e729961fec409839514a2549c62f8c6f18f25306100855c98df29442458c6718de5302a93c789093a122463c8c670c4a120c2208bbd0c0a028c237842321f554965af8c5103ce32043a58395094617f463c94f70d825492528d52714a21294a74552794a232042528c7916be31440f394cb0ff61e741ca809f0312058ca92c52f18e9548e3f881630d8207042728520aa4304bc0ab551f855a184aa8ec5a927b5546e1fc8484aa331fc429155178786) (q (ReplayFast.packedGroup 6 0x3d9e35087889ec7088c3d8880710fd3d7e20a8d969daf00f40a19574988b3d346bf85b9077200cc20f805904461ec43d5877f27be01cc2eb813f0d322b341a58ef28e6b160c33d45fb876e58742fd8e4d1da21cd41708f592b263c4a2fdd61d2bd60ee42fd8e691ca639042098c451c8a359c01a80591dae39d431f82e51c9256fc37083db101220143c0884b00e6199c78cc13f2b693b5e2fd961d1c823aa46fc82e31c923ad638495be9d53398caf58e531ace016401a8e69082616e476b880109aa4fa472e84e3076531161db82df05b239d4321d5931c9117ee75a85fb05c2190c75495bf18893b5eaf583db08522a92622c0412bd63112754c0412bd61c24622cf291e32104c1ed95311af5190e02095eb1ee23eec2dc84131b46016432183da8bf75874af58eeb2c323b8462280410bf64f12622c3b71c723aa413595931d9917ee20994e489df13bc2fd961d0e6a311473482e91dc13116b0e95eb1d6a394c7378e410c7e311275ad61d05d20bd41238ec88e6b39341748ed08bf713bcaf585fb1e6a3d3472685b91afe107c01982230f564f7c2eb86a1048e3bca2fdc4ef2bd617ec31f95ff1dae394c7b68f5f2bd63db423087351b1217847458eb49daf57fc76b8e6f1ece367276bd5ff0c7e58a4622cd670b7208341e484611cae3a2c71e85e12c0e1e822fdc4ef2bd617ec7b58e690082585c11145fb879257ac6228e531dae3db410380412b8e3d8c31e82230f521ec43d78807109621fc33596150bf61e9a622c4132c463114737942180825882622d5c7082616e41e483b707720eecb148e5d0c7a3114120857b0afa0b5c01080f704d237e471e803f04161784a1083da988b104c1e483b707720eec028801900360b5c6b3858310fe09a44008e3d04163112b14c04108265886a72822289df13bcb10562780b2050c03956258286359ab11d61f1da15886b0d961d2c3f119c772561d876e0ee41dd82d1059e15f400d8240ac370edc1dc8f591d3e3b42b0cc3b707723b5c74f8f70ac2f1ec4403840f07b513be2778f4d2bff39a47da8d972bfe11b46f355ffabfe11847be5613811609a2affd5eb1ed6105402c804107720eec7458ebf04de584c9e2800f0f5209049f495feac273a2c75f826f011a57ac7b5841500b2010412393c51e0a1ec43bf807100e603640a180ad0352389aaffc57b0b6650dc23883f089df13bcaff8d7f1b3a11846c48e8b008257ac6c28d710826584a39ac0410792585410683b70f4a1ecc9e2826f0e6a51d46b85615abd616e46c247358e6a0edc39f83b9077658542bd85f7048200641305615876e0eec13782631ae157fe6b384efabd613bcaff8f351ca63db47afd61508c23d7ab0ac42b008257ac7458eb52c2709bcb07d4e5278957feaff8e4d1cde118472b85b9079608347458e3d0bc2581c3d08647099a3972b03c035083e201c1ed55ff8b72107c02c80331ece3d4caff87a90f621eac9f4877f27be2196432807109361752affc3b710864f1417382e11c223c4c1d0827b034e373aa98c0330b72107c02c83bb1012200c3c093df00e2175406c862f055d3d9e019841f00b20f2c43f880110124fa43c08865091e01c2745c3b70776356e2fa809704d113be1db83ad07763d647b88d5b1cea3efc1e48041085613bc762846d08c237cc7c3808d1d15190e1dc880910061e043d993df00e6210c2eb813f06761a641a58f0e89df16e402c820d0bc209bc9e287a90f621eac9f487a70efe4f7c43283b30c8e191432180730baa175c30d84ef0e9a209c4244257aa620f7412b4cb580660ba44214c458b720f2caff4257959e57aca98858f0b5e16ac2d383bb077215c412083b70ae60064134857500360b5c622805104ae3e8c7b383b7077609a475d8e63083e00cc7d7820b0b720f2c65a8edd05d2210c3d495ffa7d21e9c43285e30bc211c422a8f82996b18fc76e4c459b4636746c28d971ace35c46b985e1079616e4103826f0c7e0ba43d387a9043d095e1db83bb04d257ac12b8da31b3a36146cb8d671ae235cc2f083cb0b72106c34f82070c7e270e62285d684af57ac39d81d709fa583caff8256919754042ea4257883a1cb439d86b3076e0eec13481d703920ee467b89c3184632d464c84e32c0e39a47c98ebf1dc200cc269825702aa389c0a288caac0f10741e583b7077609a42dc85d7109e581c7758fbf1d8a0af4b08c5e10f4d581eb0384cb1cb9581e20e85b90bae215c3d983b9006630e4421813f02920ba4b03560f9ed6394c76b8f71006618fc174869f0cd25654421560d801e0f8ab05c7930219582601980311bf1581e1a58ec8ac0b10f4a125531aa622b3ab01c0e905d657cca4e8880ac03144469455f38b260bacaf955ff848e579aafec81f1019540e2cb9503108557ee2d082e9044557e6285851115152a365468a150a0a2a52afbc779278957d62c9869f1871233e2a680c50381232e074820d076e0ee403987770efa0ec43c888cb119e0acc0854a07940e0ccc50455b781d20b9cadb55f38c7e5722af8c145162157be2d08fbaabdb1da43d8553183b61cfcaf584850e5a0724af6804707be50ec9fc93b7aa624edc674848f14e957b61f1843d2bd70ee41dd95e98b9201a412055e7abce57a47d786a11f4557a635386a31f75579e77f8f050d3e3c3aaf2c03d05e6050cadb55e38af6) (ReplayFast.packedGroup 6 0x1ec43c985a300820edc1dc8f9d07420e8c0be86e1021a043c074813f1dd63b2456686990cd90eb62d180412b9e0eb27a3c5a30082088a1d6cdbf1b52371407482e7075938b602d82330b4601040408e2d1b7e36a407482e72c3e37ccad68f46ac3f18fc17380e92c9938b602d82330102564c71655d38c861aaaac9c3b72ba53e76ac88f9d1c4d38b671695cf2b22587cac984671f7d564e074964eab23592470182ff1dd53d1e1db83b9021a042c0be813f2ca508ce02d808104ae0edc1dc8ed11b9e384401e82e701d208cc1848ef31e8e39fc75795932ca23d4c13782250f621e4c086810b02fa04fcac88f592ca70e9433a834aab2300f40408ed101d20b9c6e78e7f1d5e09bc112863f2b21594607482e71d6a3d64b27c63f2c99564e1db85a10b3a3d64ac98f529e8f3b4470882e7007a3c4c7a382230b3a3d4cb098eaf04d6560a7a3ced11c2203a4173803d0f621e4c0858f47028a35fa119c03d05ce03a412b8233077239fc7578f3504461ea43e882c1049e2eaa703c5a10c7e088c16287b78fa21ea2119ce070f52088c2b1855f058a1edc1194e078faa1f44703564d807a1684ac88222ac971dbc3f9551783ce545a15ec2bd046556461db87b10f5e1e4c425810d2b2219aa7cec5a31f39592617482e71c6558961848f08ac17168c02093c4845f095c10483b7077608bc11687a50762177403c82689c8b05140394e419dba109c7704e3d8bd21852608c37d175d190e3fe887680b702047208e4d1b5e190c722805b2c1637e472482e301d239341e48257076e0ee41dd8e7f1c7a0d3c6088c2f045e3cd47348d67085621fca448803027e4f7c1a586990bad582e040805b1c82582c72482e509b639d2b05c3b700b639240408e411c9a36bc73f8e3d069e39a46b3842b087e30faae8c7511d4b1aac43b87fd078939763a883c480b702047208e4d1b5e0edc02d8d6d1bf1016e6d78e5d10ce3a9473a863f05d6016a752c3b71d4939761db87931cba39d4752c70b074539761db883d00ff05f41d0405b8b3e0edc33586e12ba10036104807f00b60032321ce4104ae0c246d78e5d0b36167c7378e750c860b74b128df88c87584c71e83b71d4a0d3c3214ea5876e0ee46174e5d9c823a946d78df92c4a136c73a960b099e3972b05c63f04ae0c24078960aac4b0edc16c8d6d1c91582e16287d110c619a43518e629d4b390407482dd2c4a52242108e628f7b1ef44044e078466159c16240818102381cb248daf2b8e0edc1dc82cf19020b4400980e70042193c7528e751cba39346fc803f0c76392417e964b2c1658d4737564b8dc219ac43380b30f2605f4a085649876e0ee416782d1002615d49ed560b807e0edc17e86e5283a311c629886706f6582ab23c42302865222b22c7d5046958ee3508b6e9c0f381c2c9859f1e99381e1db83b92c76165474f8fba81030ac404085a30b42586a1d6c2230f621e4c08581431ab902061d696371c0e571c7138f932c8e0bfc0758d570082088cb228080ac8f12f47dd56458f621e4c08581431b2d590e0098021015d590600c80aeac7f004cb1ec021015938b62338e2c9113004c01080b290eb1c3430a408185fe0202291c057084a2b3a25ec3b707723a7a1d6ce071e990206111863d01d60f3c12b8209075a1ea43d887af10361e4c42584bb097a504408586690cd6142c33f81250d82058c0f187450d5a222443a80570fe207041d880810a4558ee158961aac730bfcb0d541d8c7a5072b1bc3b707723202b1ac5750b061852b19c4251b45572e02b80729c0f0edc1dc8c811c0d3e1e35086689c0f58cc7c380410792095c2dd83b91ac6015c215887f1002202440187d50f021ecc9ef823700e6210c5cc832f027e1a641a58e069f0f58cc7c38f9d8082210c3d888072b953e1eb19804104ae16ecae383b707720eec17f82f9059e0b4407380210c76160c32782691be63b147ce8f311f0e4f1413783a30e1a3efa7c3c3c904ae08243d4881b0f4e12f42f085e30a3a3efcaf08f86ac670ac41db83b92c663204b0d82ff1c2158ceae38f41079e373c12b85bb04120edc1dc83bb059e320416880e70042384431d8583007a09a44218eaf0f52206c3d384bd0bc2178c28e8f532bc23ce2b09c3b7077617acb09563184f64f12432c4310b720164432562f8f66087ab16c3bb055d58ae0389629a8f61752b11cdcf04da3abab0ec6a70bad5866b0c8035005e373ab0ccd7f007635726ebcdb91d16375ab0bc5b90ba9582601e96091ac55856075810aac0f069c05955ff990e0cd466155eb81b202b2af1c07b00fa3abc7458f38aa9f0bd41114acf806a0f6ca22807084af2b3c1218256aa6303a470353fd806a2024401878127be01cc19a8b989ee31e040394f6b8d322b327b1c335067a2f0a7afc57b0c2913be1db83b90776098caf1826084af095c2778f359e6a165c2ca8e4c9e6b3d342d18e689d5315ec3064e538ae215ec30844ef959e095c2774d85824a553c9fe814a988b18bc2ea45fb8bd250da277c4ef0bf631146c28e531c9a075c0e48ea902a9394e2778c450bf639346c295eb1ca639a42098ea91ace37e4731843b028a2b4a6c2ce691cea3dc43c4869f1cc5311627785fb2bd631147b58f35079201047b18d84988b3114b14804104461ec44038f5f07b53dc6396873b048e1ad27b6c05900e5)))) (q (q (ReplayFast.packedGroup 6 0x3c432382e91b361ea43e883b10f4e0b1c2ee85e3069a3acc43d8e8f00ae360a7bac5e30f4d36362dd85b9176f38ec0688e54888b111426c968b1ca2118c72d444589b6136423c859700724f143d7884b2d5e11146c684631eea3bec5db8f8a9b1b165c7ae8f451dee2ede31e82f51f0d11162cb8039278a1ec440396af048e11147ba8f3d1b1a0f3c43f44458b2e00e49e287a90faa081cb5785510aaa0f342318f5d1e8a3cdc6c18e8f0c7a1e9cb2485e3060e3acc64083591e2e0bec5db8445176552760fa8755078a50c4a4b4fbd88be386a7dcc5530aaa58342024fa79bfe135c71b8e250c7a3e7634f89c29f2f1a7c7124ee380ae3b8a70bc42b1ac937fe2a985550b7616e46ff80d11c2d3e062198d649ee73dcc350869f1e053dce7d986a71e213da62a985550b7616e474980d11ec13d462ca842b0bad3cde2a985550b7616e4796ce8f01a23cda771c0dd159d39b62a985551d3203447b44e2b8aa6155475380d11ee534562a985510aaa34b42218d149bd717ac3074d9b8b2e00e41124d138072210a58fd3df0ba520f607b82d490771a645cc48378b463e722dfc05f0b7e0fc23f7c63d293a504223cc4791ea25a8c22d8f8088f311e46cd46458a22345223cc47909b23e9c0a28e2a801b18fc3ca859f07920bac41e80e90cd619a40f181630c8a0b1c16285210712048c41b883b0fc21fbc3b9955f001a53b23b6c54f0aa61544285960088f3344c7c0876d08f211847a84b1b9ee21e923b6cb1b03b2072c0aa84db2d7a37ac7dc854f0aa23ef423c8f510b3e3b8c0d484cf0a863a6c7cb8fa70dc21c34736863d163e3cb4020969f05f61db44024ee39f7a11e47a8859f2d7a37ac7dc85530aa238acb5396bf07ae511c7718fa701d22c7ca4456bf88f2137a7afc5711ebd5a9e17f96a688f3136423c56bd88f2344c7c084d908c63d42b5dc04d27b55ae62a985510aaa114c22880210b0613223c2c7850f22041a689c5510aaa344ca208deaad6f136c3874d139a2638acb448fb908da13647a856b58aa2155404b85f508b15aa607b864f05a9344e0818479963607640e5815488ef11e423b9412963f10a46cd4b1b9f4e15442a78b1f0dc2150c0be8d1316365a247c096a909ae136c2668f511c563e5c231803f01d637ac08381ad0f223cb44028e9b1cda168c17c83db0a022b62b55c54f0aa25ad422196aaad6b153c2aa96b4ad53344c395854f0e721554b544b1f963e2c6e39e872b0a9e18e458d848b091a2cca58dc54f0aaa2c64061c4a3163502fe05f80c307612cc64258666963f15442aa96891f025adc5988443163d5adeb448f810e0e344c395854f0e7215547d396a98d665aa422196b59632140c58e56a98a9e15445958d130e561ce47d386b32d515ace2d68228ad630d641d156af8aa61544b4856ad86b20e82b55cb2b2d53140c597549da93a19aab53ce9b1cd9541e0629506a8b7516c08355379056200a689cd13055a29f230fc0c50c3e54dab52c1a901615a8e2a8855528825a246f5846d1f7129f62a785530aaa5a8c545848b14f95a8e252854f0aa615542478d10ad3f136c1ed859f1f79344e689854f0aa61554b4f96a1891a3442b4fc4a31a27153c2a985551a62122c689569d8ea60efab4dc1f50eaa1b041c7958d2d2f53cc3755695abee01dab49cfa708623652a38c6990a9e154c28894709b9b373426d8de51bd637dc34f969281f3154c2a8863b0c7a377c07c84c8ad270f24ad48855100e21fc6b04dcd9bca37acb4285951b5a00fc1ed880327be37346fb869f2b5137366d68deb1b9a1a6401f96850b2a0f6c40193df2b5137366d6803f2d0a16541ed880327be56a46d6803f2d0a16541ed88090f2a37943538dc71b5a5a4cb4d96971b9a51743278dc305ce5a52b4dc54f0aa6042c28896998a1631aab4bcdad05f20b8c6d98dc30c9e1c1ca315695849236cab49c5530aa2039c07580e91bbe370c32c84c8a8df03dca37569187ae511ab47c2ff04455a366ea80d11b6d5a2e2d49504ad1315442aa96878bd21142ad4c5950aa61554ad48dd501a236dc2dd85d72d0b10ac6b056838dba05e41b846458c8a1b0c16354c980d25322b40c75d0d7559fe1a18324acfb109c2ca961ca98f070ca6355f988d6402a546d5f9151959ee2c995c8acf30804ab456778f262084085850b097559d61548264ace709b48114ff99ff20ba41758fdc9ff33f8417f8ff8ace31ea49e2566f8a0a316ab2dc2772cb559b62c18266acd71d7435996698e6e18e2b33c2fb04ee0892b32c69f0a29598e2f58614acc317ac308565f852a1f22b2ec5972789596e17c8181280e0892b2cc5e908a9595e33385fd0ba559562fa8456aca754049e256518b76015c11a564f8b72107c02c83f0ac9b178413a8aaaac9316eca92561f8b72107c2eb55cf886218c42ea55cda7ba1d92ad6c31305a556460a29066aaaf025404b83709f471a54aab4f9d808208927a3c03900663f423dbc0f105c20b1c3db8224846736fc7a382e1046637227a3cde10b46010411187b1100e0f6c2148d5c875b4f743d54233876e06acae6410d80b60204119810d075a3d1c17082e71c153d1e2d1804104461ec440383db1c5b10842118fa29c0738842138e26875b168c0208e031d9a0be411187b1100e39041ed410d8466016c0408e2d075a56447a387af1096) (q (ReplayFast.packedGroup 6 0x32d2001c0ed1c0215bc07c82c708f215442d9856b0ad2157c2dd85b91b1a38ac10f95e11ed2000c7488e8128a6014400c8d6f006632d43d487b10efe201c03880d906a239f404283b101e23a5426983db1e6d0d46021873303a617ac13393fb034e0dba001c4790aa6155406895750b723b6417485512bc23da42b385650e66074c1b98eb7010a35b478d834f04d6097400187bf0f52217210fc5530aaa5a32076c2c708f2154c2aa8b1b0b7616e4b468479163616ec70085b91c5616dc2da85670ad216cc2b296990ade1cac39c8551008657847b48ec701da069c3598dd51d22514c077c019016503b62cb82072d5e1ccc0e9854506e232041898d511d2a3a4473e8e8928a6021413582fb00a235bc10f80330f521ec43d787690f7e1dfc42580ed01de519c12d807300e20d4405c81eb0ee61c8c34e86689d8f010c23c85bb0b7238ac2d985970bd63e5c0458e9104ce514c1ac80511d1235bc17d803304461ec43bf942700e12c6e23c96990ade03dc70082c7163637dc0218fa71d4e5b0c2a895e11f165abc7d083cf0b2e081c09f8da70066015c03987770faa08d4b248287060e2bc4a9c863b1eea3b1a7d3c5512bc23e2cb578fa1079e010c23c8597040e03dc39981d304560c4c7cb8e2b15e2320476383710c76178c0d387a7023e369c3bb813f00663db258dc247163537562b78313190215542a980d10e66153c0e985511f4e0dc46ea81a71f3b1c342a14dd5858e11e46b08dd500660d2c09f8f9c9f4f15bc1638f972d713e76afa8de49f2f0c4c578858308912c6eb4c856f1c020b1c23c872b0e723e9c09f86b31f2e2c6c2f5953901160a1c13383592d923e74019805700e608d4b62c7d50eed3e766ca96c51af92c6e2a895e108f2165c10396af16363a547498e7d1d320f3c31e85e31f392c6e2a895e1027e11e42cb82072d5e5b2c34f8ebd1ef63e446ca83cd0bc618f4019805716355b2e23c85d710a6212c1a1873303a62bc4640863b06e2069c33386e107553e5e2cb8db71bca358434f8f96ad933a2474c96c585f656ea7d3c56f2d8a3e9ab63c30706955b1607b80432d8706a408f56999c0203e416384791b6639e46c696990bd654e414384491c7636342c98e671ad61a7cb60c0570bae1ed411a4d8d8aa615546c656998aa2578472d8e3f0bc6082c2c996af1cc218f41e787a7109e218cb608e66acaf022c13255758bd611227d3c56f058e5ae27cbc03300ae51fa70bc781101d380626d856e9be300cc02b95749b9b3734b4c8ad89b9b140c2888ad69b5b37346e94d4389ba15be07c82c708f236b46fd8d431c62385c2b785971c2e135c70a804107b6200c9ef88090f6616946ff8df10c76595c7008b99278a1a64135945d1c1d385e2068e171c2a386e2d394009be31544af08e1b079a165c1038dff1002200c3d393df0bc6595c700456f9c6e37c42a882c71b5a350c71895e11c360f3423c80f91bf6165c1038dff1f2e38542d380471f4e21142b793df10963894b60c69f0ba6199c31786e10c25595e2cb8dff0bd631143084fa78aa20b1c6d68d431c62578470d85dd0bc6380404582650c220aac0574f978aa257847c0c45b1c35350e1638dad0aa215546a184791f0203e46fd82071f4e11e42cb96571bfe38dc6f883cd108a4f7c3188f970ba55a162a88555011a1162b2bc5df0bc2386cb5a8e009f033e047124fa7858e36b47d384d71c2956a62a8855528813e9e2a8855508c2350ea208e1a81f303e4b5982491a8537c62a985510c7a18fc70f96911c09350e23c8ddb01f21cac39c86b51c6e38243508593008a15442aa94411c360f3474d8e310bbe350c0d680b3011638041058df108c238526f8c5af09960f8c70f840d1f4d350e7188e370e661cac2a885551c1e1c3c3728d270886350a6edc0f9035201140ec81cb049202cc010815b023d36f620d84131e9503e616384791b5a5ae46f88ddb01f209146db40f98b7616442678ddf079e136426d8dd31bca37dcb42869f01f236f442788632cad36f62dd82090b2236f26edc4792d7237c42c884cf1bbe0f3c6e382431b6e08242dd84db1bee1a8407c84d91ba656a44278dbd8f4e58442ef8dbd2d6a376ab5fc5df0f4d5ae66e684d91ba5584610585912c21535e07b94d72a095aa60d383aaad47022c0594799866e052c3cc83c095570ab430742c7858e5a245554bf989322fe2555c46b15555a7e2dd85b91cd92aae1638e31155639cc2a8855508a215cca824eb38c7a19a2555c2c708f25a7c759846b1c6259c455596b91f3559c62a985550b7616e47b74aab8aa2155410385972d6a5a8cb388aab0bba1142b38d6b52d4600e42cb96709d87008408f4aab879e1efc3d38aab0c8e18f41a68ee92d523f0a445c05711153ace16396b52d3e3804b5a8ec308da136475956bd8e7a0774b53c2af048e0a92b51c27b04da3b0ab4fd689058d366e13b82fb1b35583607b811ea7fb2d7c1ed4fbd963e200a163cfbd058e13649fe960d1f7a0b1c23293fcac1b11b479e56018aa6155402c80571edf3dbc0688ea2a7fb13642348f56888b10ac9fe42c79f7a0b1c23484d9088a394413b8f1729db06ac43dc70d0755111610b8444858f3ef416384d908d21116b458e50858f133c26d84d9058e11a47ae42c788d200e423c8597040e111426c8f3d1e8a3cdc76a83cd00fa) (ReplayFast.packedGroup 6 0x165475b858f01e25aec334414181e219a40a0856b809a087e2d793da828305046ea84cd0282375475b83c90ee621fc402884b15ba38aa0a0ceb707921dcc43f8805109603c433480f91b0e15ac6fe821f1c5657cc0a0421f8d3a3adc1e4877310fe20243c0879501e219a407c8d87006239b40a28107043e15f458d456b9d6e0f243b9887f10121e54078866901f2361c018856b0c9e087c3918106843f1dcc078866901f23adc1e4887f10064f7c41d8e8503025acc10f483b81e219a43b9842b00061c2c41d94628e470514736456b9c5603c4334877301f215ac0a1824906a115ae34e83d30e463adc1e4877310fe20243ca842b01e219a407c8d870062522408382fd02fa3a145db887b0ad52ede2aa85530d3a034475b83c90ee621fc40080032c225ab473e4141879221fc400881b0fa210ac1759647291205047444add81e219a407c85530aa20f5ca238dfd2be639b234eceb707921dcc43f880327be10ac078866901f2040c00181d90a9e154c0e585551cda055421d814516122c1c5868503092e174a334c5530aaa2eda2b5c5530aaa3dba078c5970aa6154456e856f01e237541eb944709aa134c6fe8e2b1cda3adc1748ec681e32b74163821f0ade1dcc0198597040e000c1e78f1b1c5618f40788e910cd21e9c3d4822305f615ac2be869c8cd31774b4286691ec103c678d8e2b0c7a0f3c56e856f058e087c2cb82070ee6000c2a985510aaa034476c95e11d2603c43d385dd0bc639f404582671e5a1ec4403887f09b23ada796c7730066165c1118cb505f637f41ac8e8481e30b1c10f87730066165c3d48801044621fc17a8eb706a2169c078840d1f713b6678d8e2b0c7a0f3c56e82c7043e165c10380031d463cb43d3884f1db13cb62ee85df2d0a3a4a78dcadd1c013b663b985970006573c7514eb78aa615547964add95ba39b2744c647058a12ec1888683294d361e07580e91b0e375432c8dfc9d0b154c2aa8f1a95bb1dcc01985970aa6155421981452b6e37f4b578dd51bfe03ac1a88add2b5e0be478d4dff8b2e0bccaf280091dad2b7608181cb03b205543b981450e561ce46ff8e2b0d660bfc34f8adc9bff1dcc0a280332b6e37f412384330b2e000c3278dff0baa175c34c945d0c623a8a6ffc773028a00ccadb8dfd2d5e3754075843310aa1e4c3bf810700ee05f406c83a107560d643848ed92d79232e46582229b1b00f4b2d4d878aa6154407380eb099237526a1c7090c1d1c8e2a985510c7a18fc6ea94471bf919a62f184491d6d16de01e968e8ad70ba417a8dfd06a20c4c578456981d65682001c5bb0b72000c3b942458992137a001c7230b7216ec2d980031bfa09147489453001e15a417582e71c564fac6c645698b6616ec2dc82451d22000c6fe8723058e03e42b7821f1b1a0b842db42458b7616e40018dfd0ad20d4439182451b1a0b9c174856f09b638aa2b4c72305b60b746a14003ad3e10cc2dc85bb0b660764395855303961ce42aa800306a2056c35d81491b0e1a9c5888e2b0c9e15a406884d7087515a60ec87391d220c94a29801b05a5000e39185b90b76000c2b48e2b05fe09246c64569ad3e000c2dd85b92d5e375407581450e4616cc327856905f23634b598031043e060408382450f1e3a443ba8b1a8ad316ec2dc96af1baa000c075969f028a00c42b4856b0b66154c2aa866901a2514c58d8dff1d12014400d8777043e0ec416a807b06b239f26ffc5bb0b725abc6ea80eb2d3e051401885690ad616cc2a9855501a2514c58d8e8900a2006c3bb83b105aa0d6473e80852b523da2001d69f086616e42dd855f0b660b1c07c856f0006087c6c69671006637fc71593d306263a4474287b1278a09e42db4e858ad2201c43f84dd1e6d37fe07c8d8d0b7616e439185b305f61a726fec5530aaa3a126c3c72305ea0bdc6a147238b7216ec3918e6c8b9b157cb10855f0ace1734acb4d4381f23632391c5bb0b72350c3918e2a9a8716e42dd855f0b66154c2a88d431baa1354268864d1bfe3cdc264842701ce006ca449453028a361a6a1c5b90b763e2c6fe8f651a853e5e33a83aa9bfb3e2c6fe85b90b7616cc3b98f971b1a03e412280eb00623a440858b1b1f4f1dd43c74f978b7616e43b984330abe00cc11187b10f261dfc03980091a8600f40854f8b8b7216ec2af8f37084e136c6ff80eb29123d960a287729e373c6c0688e889db31cf439586389bfb16ec2dc8dfd01f236342b78e6d0abe3b1c26c8f369d8f010421396209bfb16ec2dc83511cda1a9c39c872b0d7607642a981cb0aa21554081814702ae239c6fe80eb01d23754a238e859db203447404dfd83b2072c08181570b7216ec7368351028e1ce439586bb0d4e153c59a8553164e14042a8855f0ace1554a448f372d563da4a2084d7043e38ac01b8dfd2b9137562a985551d2a03447b24b1b8aa615542019453081a014403947738aa615546c380d11add1c8e32e85b90b761cac39c86b32b7639b234ec56f058e087c17a83510b6e19a61238e908b6f010c2a9855501a2514c74480192c0d0d462a985551df2034474240f18aa257842b7800301da380407885eb01160994153835081e311e407c8e2b0b26154c2aa85b701a239547b08ed91d6e361c10383cd0c7e178c07845b78b2638ec7498e811cfa081c1e6863f0bc635bc078c7a50f66))) (q (ReplayFast.packedGroup 6 0x5b5617582ff23e9577eaef8d030a263512b69c33d0662328ab68c1f91aa95b3e0e683268ecb1dd43b256cd8cfe13c2918cdbd229137566ea9230a9f721c4a7994faad9710ac20f9218ad9304140c556c380b2532cb0b4c59a986316239ec73f0e7a1cdc193836303bd5af6287851119855a560199694ad7303f40ef56ab88364d9a9f0d3e10fe92ffe2848bfead3f0cdc1988baaa7a34f4487690e108c24392b4cc0331f16107c02c880aad1f04ec192568d895228cab22d6450f511f063e087acab9307149fc52f3ab9256da92ad15905ce49528dcd1b905ce4bcab44c1e7072a21c2b42d3a5225611b49bd4835906a1fd2b3fcff105ce40c2b3ec16318be53ea7fcc2171ff23fcc17390328317062c0d8818cace300f49e241b7836e061ab2dcd451672141469b564794aa0cbc521563d835a0eaab18cb0106763382918d23122860bac8f65237a44642a423192369997336c2458ccaac4f141467a562182f20dcab04cb0f1a12144468155f58b765944af9c7b50ba957967fc900cab2f1d440f6959695272a0c2458a92abbf143c2888d08aadb003caef4bcbaada2f2c1958be2ab9f2aec2818ab8ab9314442858bfaab6f2afc603850517fd52b602194acab5f02240ca80b2ab5b016456755a197e20cf45ec5597aabe562c1e0558986662ac2abdc0311ffd55b61978339178555862868ab4aaa717f45df5519835a02c2a4bc541016150c6a4b94310ffd532ea3d8070a7531a849d454ad834e58f408f54a784723dbaa38c66306724c225ebd471071e0ddc5eb5471979a0e0c5f2521ba1ea118487850a1a142486c232909ca14311b423090a0a8c7118c87e5447811602ba9c2d3852746118c89a543d81f60b4aa13c3712a8a05d4059541d806a10ac02b9651280f5b14038540383f206ba9fdc09304c94c9e1e4932691ab1d2c46a47b78c8e1eda6c2c50b1b093e1e2c98f869cfb07c473e4233810208ca2e6c0410b993b1e2ca8ec6a6cb1644ae7506185fa5072703c2e91c0d415601e95b69daf0bcc76b488d85d62232809c0392c61082e01e820a9a8716946a146c58b2a1b127dcc5bb2cf9233e1da88ce9d2b09d474a4e85826e3a127c5c0332cb93dbe097967e9e8f01047a34f69871255b27b2c2172c113d860f394ca9e6f07fca1c487f879221fa42fc20710bd1ffe3aa87fe9bb7040c6ed4e9d8196503a02ec05d1d393cb610a82131e370e8c76cc3ab1d4f05b41b94ea3808e51e274ac07b0bc2096a749c59f2b1d3a46292845698fb1a5463e4aa58d020c3a248c4912b1112560338404881f2a9482f840f20ad12462488e91092a12b468f4e9189222a042498a92892312ac254849115053a3e03181de9d131274250849f15253a1611e83249d033a048bc82e1228d3a0617c82e323e539f61de943d10f136de0fc80c903bd361e6db8e7d1b0e105c82c4e7d9cfa36de2128db69cfb361c82a4e3b883248b26fec0e90c8137566ea82e905ce46ba6ead17505fe4b9a6decdbd25f60bfc8bd4dbd85d20b9c8e04db7886210649b24d878846103c83042338466373a6b7d50905a935562aa80cb03bd35460f6814a91bb08441e985c90169236e46d88dd0b1934560f381f103da280267bc5470a9634ca672c5f5012e14e422b4c6f8c4e16325dbc73127d92c6e0f4875518dd2c2604a852b08ad26ce3ab86b291ab1b04a7d94f7110606c4a8c484982c607a40c4483b86660cc459a47ef807a0bfc3f7476f8c7e0b1238dc2ff05d6390a362c413295902fe26b80be8a3f51047bd443b903612ea1f6cf0d07d3118477d40bf817e38021e5c5210e361dba05fc4cd017e040c0e581d902aa03c41f2843b0d8a36f42ca803f07b6200c9ef88090f0220049f4854f0aa60fa40a28d9109c60f2c67943e9a7d200fc2ca80f110ca36521e5c3e500061ce4ab085050ba6125c1f640bf8206072c0ec815501e20f9421d86c51b7a165401f83db10121e043ca880100ba1cac2a785530e7215442aa8b0916162c1c58688d5099a02fc07380eb01d23e4476d95530c9e56b435d40bf87d20f2c08380bf076207a40b184470a3e1c8c6ca451f8a8a13a42718d552806147a391c49900dd1b160788dbd07ca07642a981cb1e9638040818d83087605540a28b0909c613347a246a581d656c234ec64f0cf5190601e9407044511d61ac832284170bcc111405d9d32082c02e883b1d1d0176078841b00061654391805d0ade11d42678e9488eb138c1ed880127d22c6a02ec7230b2a082c078841b1aa20f2c001854f0aa615142aa83db10022024402880327d2206c3ca884b105a4f7c67b869d1d2a138c25d84b91366339467983b30c821b1405f805d176e106c08385190d4a058c0f481c108ea212234ec5530aa20f5ca2384cd0d3933de2a9855101d603a474a96911d012ede10580f10836000c2a785530aaa51c42e98bb719ca125c6794bb78e56153c39c84e320263a5426686b296370ecc02c8d6e95bb041462d420b81e20f9410584348e4700fc02080f91c751a7674095f31d4d082e1058e9301e21cac39c84d70d661a7426587231a29082e07883cb07ca000cb5a8e7d041656a46db82c72d123a8c2c885e1086a135c2658ea71d2a03ac271863d2af612ea41dc0f108361cac2a9873909ae1acc34e8cf709961c8e2718e948d3b3a9c34f8e98828300c4b1340f18282) (q (ReplayFast.packedGroup 6 0x117488e5779a07a10c49944bcfaef22f3abeac1fd01c95f4e2d097aeafa309dc13590acaf9f43e4908826d251d5f361a787b69f9309ac7e4520da416118c90657cb80ae501abe4c2711fed5f1e2d396fe906f20dc2d1804129c95f162cf9242af87165c9d557c18b36165492057bf8b2e16742d19380af7b00d4a0557bb8c7e19aa122c53504895ee6425863d0cd55e7e1bd979eaf6f5edc4dd84a3137d5ede24e849f13dd5ed6313943516f15e3e2458ceaa0435e3c80b842320415e3e218978eaf673f241378fc695cf0ccc57357b184da4ad2b39cfd92ce6402abd7c0571015534e13794d2af5b451c0a19202901700cc4058222af57468c0a19310af53488c950826b26795e9e9eb815aaf4b09ac9aa576f807a3f9a940c59b02b92f3e5e78b76994b4a0413791fc96cf2d9c5b98bd9070a3292b9dd76f2e7539ee73d8ab2af17128cbc553b5a76a340cbd1c4891a3d5e862468be6979f32a41c28bde96cf2d9c1c8837b179d2d9e5a2837916cd5e7e0b0951699130cd464455899cf6562455f579da1da117c992574788ba43d2b9dd7472e755e6e87d827b24255e6687e929304da4852bcbc72929695e5630087c4aedb005401180b2ab4307d40f68b0c907720ecbb6833d15d926a6ad08ab491a7234c4d457938ea60f12bacccd10a162bfa469d759067a234a64fcc9f06622ccabc8c211041e092abc7c425253d5e362d3843eaf0f5e342519786af1b336cbc5c49f197d5e262888513197d5e1e660849d19b55e163ce8182aef35de45b5837916995e0e3a98632af0305148c0577f8b76540abbecabf0a1e2fc2bbdc7530c662184a5b577987220dec5e95705a9265c14a415777838a0754072577581462feabb9ccb119f6059c6105561aaaa1444ab045d18ba218cabb8c3d307a210dabb7d74703da079c55340ff81fe137a290c6c102c61482bb6c83b19414f862519542935326a44734797871e4f843cb576b85a616249eb5769893232e2bb3ca6d0736290a534c38f14d15d961c0838316f95d7e3ca8856984f02ec05c8c26831b04140c6564782c6310aa97c48f1a3d32ae8c092bb05ce47ea534c3831955296e2518a6894ab5d7c57b4a05940a2954535833b1411295619b8339142928163c48a43067a2812520ca412c8e29aa520ca5506720ccc5204a55aa5e1e22503ca5b140e0cf419a8a5494b729ac50a833114b55d8ebb1838f072a286abb1ca27071a294aafbd5f700e55ba639b96e918dd30ae2828c2a985314442858c28951b04fc546576187f201aabafc33b1891444e889841f22555d76269865aaa2b5454245849d13615b8639887372dc15d6e1ca967caeb3234c19988cc935326a41988982acb71d441e04b25acb65d5c5928b32aeaf14442858d30964b140c59257558b82102aba9d14b05d647daba8c64f05a52de6065848096bb2d746278cab07022de2ba7c74f0ea2336aba6c2e922f92e362468b8cae97032403557498cfe574ab69caef06662c02741d6d31d054e369c68431082e417a9c6d06d08324e32ba3c1f503d207bc55051b9a37248eaba2d37f05d24b72ba1d743084e10cc8225743a67610a4827574198fa5542b18d631189d5cfe2e084029b0b1d440f68d84ae7b1f6c3fa5559961a0cf46825551aaa25562b76cf632dd92dc61bb838d071e2dc2b9dcaff03c62ddab9cc33d06722b4a32cc64f0cb15cde2ce9694ae635cc4b97d72f2e6e140c4da5731ae6227cab9bc50d2e5d5cd619c8c98ae671d4c684418d871a1e5ca89818cae63277c28089c4ae5f276c28389bc96db03dc5b64ccb9996128c2468cc896db2db4ab75515939e12244de5471871e51c2621c1e7071a54543cb4b6d8b120b4a5aecb6d16ba0dec6214b6d871a0ddc5b6572d8bfa4e124cbc99712020e344ac572b8112021c0ef5729808e02aab93c0fd06b60b3ab92c063080d5c8e2f78264ae43024c0ef571f831e02ca077c00f01dd196632c84deae3b2684245899aae3710ac7ea57198e8a14442ad548181465202b8bc5ef04c55c5641387faae27141c56b49738a0e2ca2469c8d3066a25cab88c32d17855c3e097834328311e5e0f3838d078118b62be85830c59052e082838d03c60f043fb87fb0f2e1e740a5570d866e1e22b85c1c509f55c262458bb296832d0459f837b17592d061c6837716815c1e33d93bca7f70db49fd836eae0b05d413255d3867a54d433195d2ae07010c08f57018422085419041b78bde595a0a5c1b7029531467b4838902c23142b7fc5e50c215bf6019880b1f155ba61fa96e898df18a463756fb969e0e546065463a69a518c99e56f9802e009405956f787362d0ab7ac50317b92f165ec833117893d8e1eb83d309ed39ee7b18e7a8cb308541eb86590b1924e649b89390b1924ce49889330b195bce0cb80b2ade30bf491f56ef85d647ca916d22d082a4882188c22b06215bb609c84fcadd71304a3556e9898213dab73c1ff0ab95b960f48a1eadc7023c13256e18a5a073427f46cb8d82058c37586cb030d21c63a2839303da4f841c9833d10e15b2605196c8adaf198cb6b56dfadbe0cf419c8aaeadbf2acc19d8bae947b28f42458a3eadbb0d6413156db894a123c61356d9813e2d12b6ac13b064d57966de8dd5083e3fe2918c7290e6e1aca6decdbd24625b549214e179c2e01c27fccff92bc95b5e37487150d55) (ReplayFast.packedGroup 6 0x367c0198cb52a9e175c7738f0b0b762bc41898ea09a27169c2d78d131ce211ac6d84d139a2635a440d84b7099637726b4c54b0a8e20a4b328de29a27169c2358d691a260bfc26c8e2e9ad311ac2d387a91036132c25b8f988fdf05342d38fb70fde11ac6f4481589b238a23f7c14d0b5e39ac2d38fb70ae6059440a817d08ba3dfcaea81a9035a3e547148f2b0dca1fba40ac14d008e169c7db80b3011a11747bf414d829a3d3c0b2814d102a3d542358dd10ae6117479d95d51e86023425b881b10c639dc40e88171b4a15342a386310b6212c402295ea902b36942d48f4f1c9e35a46e888151b363c5278ece350f5120566d28f4f0b52393c6b48dd108be3cec2b9854d0a8e1c34309862f1e3a3e24050826d09623ac440a80971d2238d47a14d699ad23c54746c70d2c7935a62d48e4f05f636042d48e4f1e9e36942b9858f0a9a152442187a90f56204440d93df1ad23cec7ad84a70baa15942dd83f31d1a02142248eb09eb73d3c2d48e4f10861ea440885730b1e15342a497af10163a3400384491eb60fca6cdcd9b1e3b1ec44178f1c9f131c3442f8f889ad315cc6b44f899c263c7e0d583aa9ad357546b44f1d963e3d226b4c4b71e852c7e2a585472cc9174e04680ae837f152c2a3869f037e0f6a0dec2ff10850536234814d02ca36942c781bd1f3e00d42338d690b52367a0dec14d037a15cc2e985a91cbe575422d8e588ba715cc233845b1f1106fea9b8514837b36c42d484671bdd05367e081651b4a085c2d8846908b6163c0208f9f0ae63c74309862f1e3e2c7c058817d0352577417f80410a9a06d40de81bf0a8e0f6c2e6880910061e543d993df102e515c10588430ba612c406f869f02992c7e2c780411f3e37742678dab05fe0f6c2e68de310061a7c58f4f1f8c5e163c020854d0a8e0364258881710060f6a78ec45b0e1a163c0208f9f1e3a3c7c6ee8dcb0a4a0becb2a8dbb04d620da78fc58f00823e7c2b995d51e3e0beca728d8e9e3b010478e82fb1b165396a7288429f833f040b255dd9c32575470e545785fe00127e0cd990b1e369401a8f9f1f2a152c2a384cf1c520f6c402882d306a3e927cfc3db28ae12da7c4cdef1f0a57547cc4f5b8bc63ac273bc1a9035a384c8308f14896f18f42a4854b096d38d631e85490a96206c25b4da59b4a37d67a4842f1b01369621284211b2512e62338faa82cb0594aee8e350a92152c6d28f5b007e11a4233845b1bea3f047c485e92baa3e7c07584b9103e20141ed85a31d3639da7d8c2ad015d36966d295dd1c6a132c7cf8fb13067152c2a381450a2e60ccc1cc81b105160de043808d27d960d60a28516b06715242a580eb097105960b28da4b0631d849f955ddabba13647ad55dd88b63e2423495dd1be905962178fb081071efc041825d02ca0ec2c17c02f00e111162dd8057100211143ea9524a82f1894a0b87c8b05b0ee43458740acab025cb2a582b80d260aac14c6890d69608e00a8023015d4ece9d98240adb3608c17f82e922e55b2e05096d8a45b60a4b65922cb05717242035829a0123ffc2099000b04f198c5f858258d2213f2b89c5132e25608e8a082eb23d56086a8482d0ab331684acc46558caa19443a0581f85fe1902648c5a707c50d5e6488356b03b192c3248740b03707941ce809d031160663698372a8c30e4c1e14f03822a047406640c5818a518277fcf031dfe077ac0bc33d293960563cd87f50779604e34386850b1960461a394ceb01f1a24359580d8d12602e1fa93f103aa1212c04c2b5061d5b36092850b2d99601e1fa843cb00b579c3c458038e1a500ac00c02308ad01de33789b280eb01dc0008074afff100cb9f94f18b8a1d0208bc11702220eec06681df02d653c2bfec21105495fee0318404aff307c41e154cd83e2533406f492b92562ec45ec838f17e524ae4958c4907263182495c38b07323312494c929125600aa754c5711d515f061399212aed70854095812f2ed530465d68c11177d5d3e1c7874b2d2e54d2a9dc7310e4a18e23f4c247064d1f3633a89b283670de412787530c3a1f3414881b3037254ea3e6c7cd0f961fa43f98357036252da352c0bf08f1043e0ff95688213168c3524005821e001408455ed840e015c10ed5ed0439563e018958e8fdf16843f750618b324182b75c5a32f814a062fc9280ad1f1d34ba74e93806a3a4a421c0331085404e2ce9012acef1a34b7555cf8d2a5a3aa91c5492a4556de0759676a5e711ac22e90e4a24356dc97995cea20744842339102afeb5fd4bfbc46708d64382bfad31508d243b2bf9c27b23a95fc622e930caf335fb4bcc57ef89462af2881c45d08d6440a860d0c104f609d48ec50c1a18209bc84e57edafde5fb2bd8c5ed08a14dc692097b122614486890845f08d24dc2890d10b08b64482bf7c27d04e609e484a57edafb6426c13790beafb709ecbed57eb8c625e6abf4c497137d31f61fa8c7cafcf484c87d826d252119b6aca866caf47127c24e97a2afcb424c13891c4a41b483484d57e3aef25f66210842f206d534ea6997d8afc30804a24558bab160ef2669c50519a53276091812519395d66bac8cdca50f48141379286afbf165c20f805910155f7690390ed04da4a22bedc27504fa475abd9d7db2f65534ea6991df04ea4292bedc27504f63fdabecd2b3225a09b491e57d788d6))))) (q (q (q (ReplayFast.packedGroup 6 0x27be29d84c10e3215342a481b50e2627bc27d946b038a55a49fc87610a7a2a446638b8b162e346c68e8d19067a0e542fe94f507812a464f784c109f607149fc87610e52075427b853b037a05342a483f527da2a44ad58fb7163e5004bf04b1f837a119c7a749ef8a761c9c39b8689296a14f49fc81c703fe27bc9f68b1e93df130439393f9038a13e41e981ff0a7a52d434886890d1a1cdc29d814d0a9227bc2f48b1f07ea18e45484b1f8a9a15240dd81b50e26331c5c58a7f162e346c68e833d072a5604a8983c093df60042c644c18a92152c4f784c1163e14ec6974b1f8a9613042a489ef15132a24667854b0a9214f45c983950ec234ac38c81b50bfa53e2544c54b0a92333ca5a853d15122e4c1ca8b1f0f361fd47b04b1f83765602260c4c113de2c7c1fa854d0a922e4429d8d1c9723153426089ef163e0fd42a4853d1716331c1ca8b91040229fc0dd87131a9d2e462a683f50a9214f45c58cc70e3206d42ae853b1a3234742fe8d1e963f132c21b49b787ee18a424244c193de2c7c1eb81bd029a15342a4854b17221ca43b0875b1522132c6938cf119ce26dc67e8d010982120c24285fd07fe16342f48fb69a4f06f46934b9193de2c7c0a68549296a14f49fc853b152207245c08b910c4a4fb424284a10a8a19541eb85490a9622d454484f307fe50cc3a04b818a9206ec3898cbd1a022e0453983951a9f027ca8b4b918a9a15242508a7e95232a445c88cfc9523128424f8a909a4f3e942108f4e963f071c9fc87610a9a152458f849f19ce032c5c8c4a714e52c7e2a685491a3233f406584a1152127be2a4854713de06fe67d849f094206fc69d44b9884212e24f7c5470a92278c2a68d170a9634a41eb814d19ee5ba423f848503aa032c04893f1151e115c39384a70bd218e469d482988fe120439b84ff83aa13fa40ec9ef094e22da40bc17929bd1dc62a585470a9a3444312849f1a611b66b70847e8dab1b5436c858c8da318949f644b18eba163425886390da21852328c0cb090914562a6854b0a8e3444679849f094234c474e8a8a896315142e28d570e8106fe1568a8e837b05940de8467037e12c42a585471e923d0c216869f1b1e1452258c1bf0ee206f431881650a9a151c22e86511f1e3de426c8e23096e207440d881710c612c4830846b01b23c946f181ad008e0234056465182ca1a7c32881bc837f06f40b281bf0d3e10b4328c6310b262c7c41688530bb506fe0de846709963d220dec771037e19445c8816509b2132c0de8b1f1052206c25b8ddd1a4e3a6c6a741bd9bc6388c7c784b71046349c3d981bd1d3639925c8c771037e36040b284d90996349c06e8b91163e20a4418881b0f0212dc70e814500e92e467118f8f0c7a12dc40d8863172209247804d81837e13646c04d8fb07212da6c0c771037e05946938d4f163e399471184cb037a3c747c74d4f905220c440d87b3096e132c70e81bd1cbd349e6c98b1f099620a471a8d8e9a3f0e54a7c482f8bd21632328cfab1b3e05943b8854b0a8e1a7c28a81bf1052206c25b8f9910621ecc2698e2f0f0200c40a281bd1ce201cc02b82431d4106fe3b8882f0ca205942c981bf1f3e00d46cf41bf9f32164c2678e2f007e06fc7d5465182ca164c0a6846908b6194468f85931a4e06fc7bc4d27808200fc72c95051c31347e2f495e10a6a1852328c5451bb2353c2f486110c2a1d64370870d0dea372c6938d1f0ca2208631a87408ca318ec32886531bba370417284b70cd620844334d278eb2353c2a286230e8217143488d27090a02446b4c53508ad349e2a6854b0a8e11442988d109a3f0f54656858d1b76008c10782151d2236c46e08ddd008209acbe64d13811a3ec2417c43f105d33de2a685490a96151c69483f51a2d32d629d8612905f3d543b8882f196a3a6c6e84cf5855a02c265ac14d0a92151c65a8cf519f6117c0518f3b170617a429c861499eb33d42f4845f1e7533d665a86150a7e15240518531170132d62a4854717d62fb422f8f3b0bd214c430a482f9aa63d543b881650b2605342a28e4f1b0200cc4178f8b108632d4aa782fb05fe3b4c77a8f151c26085407b8cf51ba209b4758966106b218d431b8d6e99eb010c0d395af2df24fdcab780b0905f3d243d8882f163e0592005c00b01492e4617b8f86829b053440cc7710fdf3e942178d988ee310b42188d92829b05342d7857302ca1fbc6898d69172211743b88e59286a14dc22e8ea31cb11dc66898d6908ba2064421877105fe33d475181a9035a383267ac4d91c3120666b4863108ba344c023858f0a9a151c3d887ab10324f7c25885db01b21a7c2e98f78972305342d381650fde364c67a869f1a2635a404d854d03761c4c67b8761298218e429e87370e621894a8c86b30e1e349c5c88ccd0dca545a67bc165029a1fbc6c98cf50d3e169c2a38cf71a4a347c6824cf78a9a152c2a38d1119ee362e3128d378eba18e268fc165029a1fbc6b48d130ae6347a692c75d301d347e21e83f5286e11746c54cf58fde059434f814d1ad218c468985710a9a152c2a38cf51a0634c4c038d1e99eb011c2a58cf5087a349491896792ad21d7c0e381fb0d6602b4ab68689011a56f2692c54d0a963494c038d3699eb33d46848d9b8ebe603a6b4c5af0b4e39c42ba858f1f561a7c58f8831105a1ecc42985b71c5e) (ReplayFast.packedGroup 6 0x7ec5c5820114fe0e5404f8164896f14bc25843ff87fe27bc7aa44b1896204d40bbc4d7087d05ce0bb81728963151c2a6814d103233a21ffc46b08ce37420c4cb930dd1059662f86ea829b053409a85ab02ca1c9c2a281bd0a2a12c40c48525281a51ac33b853709b612da0c4c3ff029b059439385451ec612c40a681bd0a2a06243948725026a151c25f847d0896163426b8cf68a8b15142a585150a8e27644ed84b1031205943948725026a135c266847d089616342e88da519e517461fb84348a8b145409a854b0a8e16ac3f7843f19e5145629784b089730e5429544b182ca04d42a484b90a2a15143ad8a8909620ca43938649037a2c2c19e8cbc8a8b151c2a48165097214542a58d2906521c9c09a8545165651ac26a81588a8b151c2a4833b18e514560b285490a96151c28a8d290a8a06f467d45458a2a12e40b285490a8e17442a28d3f0eb2335c3218d3a8a8b12e436c88770ffa14542a481b50a8e151466b45d189721b64439885b0a2a05943908549036a1c4c2a3864d0ba234ea326c7591a7e193466b46d9826a197438f87130d5610b4354464d90ee1ff42a2d58d18e5145628a81650eb62a2228ac1650ec2152428a8819037a33f228ac1650eb612e409a865d0e3215240da8713037a127c65e8d010a8a16ac2d685a50a2a190c7aa8e711f6e3b1c1c7852a8c8704d432e871f036a1c4c31886428a8b04d40c481650eb612e434c867a897305942a2864d097115160b285450e5215242a38d3d0eba603469d849f19f5193619485450e4e15243af8cd90c925c345974649826207fc0ab84cf28d512e60b284b90a8b15242a585471a521d7c69644b98972059439481350a92151c69e980d0d6233ec783842d1e0112e60b285490ebe1d846a081bd093e33fa23dc47b067a0ccc575447b95fa0cd4645418982ca11ec3ad818909722a22295c6eb29e6596a28ac1350cba1c7c0da87131d4912e60b2847b0eb61d843af8189026a1934394872709f65034a3581d527da160c09a84d706962b3466794352fee3c2a23dc547031215240b287270e5204d4326854b1a5211ec1fa8cfb0aea160c2508a8f01964fb422b80110ee106260b281350dfa14bc26d84d70a6e19c40c48bbd2cee06f425bc1350dfa151c25c84b71b4a341a25cc547193e12e427fcb8315ba2c3225bc1350cba1c4c2a385f91b4a2b3465f8b830f2e316a0c4c719037606d42a585471a6a2e546358d33073651cc441879d2eea062223ec47f08fa4fb223dc4ff0909059609a8b810dce0594326864908f620a41fa8515096e13ea28ac1350a92151c67d84b189ae369223dc13502ca19343738545098211ec58b416589620ffc09a84b10b4a4fcc3f785790ae615c468b86e7170215142a385250a5614a458b816508fa0fd428a8d030e7613d426d8537094e077c64f8b8318b629d40fe8105161912c63738d170db22e0409a85450a8e12c425f84d7162e0fd467b46d987ae0f541e986d8896331bc0a684b10daa163422593ed03b620bc3a04d178dce2e0409a85490a8e133426b8b1707ea369467d47ef826a16ac6d2451587aa04d42c685150b561fba67bcda51375333e2d2860c963f560c01e80e928bd1b9e5c085470a96152469485350a6e34d45ca86e7073a2fea373c1351702151c2a585491a5214d429b86e7172a34d432e871903761c4c37588830f3a560454580cb163d1b9e5c0854b0a8e15246948537172a14d469a81350cba1c643898d310bfa1b9c44287fd0a96151c7b08cd097032e04297853b15112e0666780d927f214f40e281c719ee52ec297853b170133de2508ccf826a152426684d70a5e2c5ca5a83f51b4a29ca64fc1351c5e119c26b8e12976f05e436e836e972722143fe83c297235a5c1e0418d866e063258fc6250c724fb42d287071c7927be2348dee8c870f1432186a8905f1cbc279847c902b327c66d47ef8a8a1fbc29487408fdf354c2338d588a2b0f542d2882e89836074326864903ae13ea1ffc1350b4a16ac0dfc1bf1f0a116c7aa41658e6e059458b41bf88ba119c79d41bd8e521c9cc05414d8afa16041ff84b0826b04d429781be826b05342658135037a10347d28d991f2a60cc40a417382e600aa0a6c43f026b151c2a6813519d206f43f74135837e04d425f814c896331bc23f848508960754c12858c829b152c2a38cf313b204d41eb81bf037a053428a89ef093e12842bd857d0c5234c42588a8a826b06fc0de814d0a96151c09a89db13b233cc260844b0a2a11ec24f84a11a622a2c4f7857d096312c47d28d272aa25004a2549ef829a1024007877187c63692260c54b0a8e04d467981bf098214b40e7877127d913062a58547026a33cc39893ed0196128454544b7839a07545db852c826b06fc58b81350e6e0596398847b2afa13ea09ac1bf098207549f6844d026a2c5c20083d3037a05340b28f951f4a12dc40f8805163e366421789ee963f06f40b285471a4e3d3c4dd859f07b600b401549ef8a8e04c45869425280214dcbbb8b8314ea027c6f18dab028a357a25cc4b91be9130658b83ff07a606fc0a6854709f61cbc346847d27da112c2c6801507c6349c4dd447d839e11f429641bf8a8e27bc2a484c10a9634a42a68d17162e33dc0df4b1789f213dc0ea8737090927be29d89ef1513152c2a48a891a5d2a46ab486892e15)) (q (ReplayFast.packedGroup 6 0x14a422b45f5812e17d413249698c7a566242cc09f00091eb617482fb05fe45c23c3c78705ce0be496b4787a33a0b848bf46778d166042303c37b297108beba1840e80ff01fc6f0822f1e4606b433b407f87762e2c75d807b1726398c01c8b711f5209ec03f8ba30f621e1c05280d9076e08bc79189690b3a1eb442c82af0c5e2bac3034ba39726398c5b890131f512e2e5b88fa9076e0eec6ad84651eed2dc61178b811e452bf62f48d130c2101fe1178f23076e01fa4b4c3b7077617842ef8ebb1ab63dda33bc3b7045e0e84791422f8cee087426b822e8f6f57045b8976516c908be57e8e21076e0ee41dd8faf05fa2e4c731803d0b421edc11187a90f5e1ecc4258b8b1f521b948308c4712d230ec60b8f8d2b8e3b74074863f069e08ba5c5cafd1c423ebc17e8b931cc600f42d087b71716088c3d887930cee08741db96131d7609ac5df84cb1f1a50441ca838918791ede5c98e6315fa38847d782fd0cee087437087b709963e325c9c6770ad608725c5cafd1c420dd41db81c903a2570c6f04afd8cee136410e422f845e3aea3dbc63d0b4200f474346778f6e0f6433b8edd097a571c26f467788ce3ea45c08f231c723aec1a7867695bb1c341d146778f6e388456e809b076e07240e88f23035e19da3dbc4671f525a2c3db4add88ce3ea43db8e9b1bc11ede2338fa90f6e3ad45c547b79716398c57e8edd0082168c2338fa91e462b745c98277069e1edc2668f8c95bb398c57e8edd1e46119c7d48b8b0082168c1ec83bb1bc20434a9c8ebb069e09ac56e4b8b9f5e11a45c54b939c723aea5c5ce6308ce3ea46f08b8b2b263c8a5c5c4671f520eeca9c8ebb15fa3b7402085a304d621741a787a90f6e1efc7c694671eee17a4aea4b818e1a56fa57ed5c7097a0f641db83b91902137a575c6e107452b7626a87b71f192b1615992ba9587154ca854a89aa120b5a53fc0a32a2d27be74884de93b318f40758db489eb13d4205496d8b42599a241c08d2f2e120a492ce831671030e0618b33091a2c62061c48b018524860e481d702a9246e3a5888382c6545a43bc37b29720584a9e48738e2a0d5241fc057105f1654414c42b159d2066130808f2e411fbe0f694fc8fb3183488147d38fb2215a3dcc46908d64e023b8c5e908ad08ce1198dae8edf161c2bc86148eb71d6c870845b21c91d6e234845f26191c86854826b21991c7e13e90988e33562473d4713842e5b6497082e723511bf62ca97c48dd311ac23391068dcf5f5c896845f273519c6aa68c0b0c0a352a306c5850aee1832326c57108110b0e10997fc857f0ce41c7866306050ae63ae83450d7504ce1dc81332d721a2c19142b5a1824a84911826d2215013602685af07c5087615f8e4d056a0b0c33895e300720ae4708821d1da2586c17f864c843b095c1dc82e70dce08745d542b9857e393433880392bc60b0c15a825704120edc1dc8c811da21b9c10e892117560ae47a68d7f00ae5734b24421d84120aec159822d12360872373c3b907762e8c1598ba48ce30ad415f83b71b9e02040868e7f1da23abc1a78d6d1e250b0e15f867105860432326c3b9076e57147a083cf057e393412b80810072578c07595ed1afd0ad615f82b5021a19c47088e4d076e2eb41739638856b193415f8e4d04ae08241db83b907760b0c5d38925045a1b9caf1803919022eb476882b507621ea479a93c48dcf0edc16182bf1c9a373c0408ed10db23c4c1708bac8db30edc6b642c3876e0b0c3388f131ada373a326c2bf076e0ee45e08671010204343268ed08ce30afc726809b04f6588c71c8f528c9b0ee41db8bc105863c4c15f8e4d185e0e8417481a71eb2373c75a827b1ea50b0e15f8e4d04f209ac7a98e391d5d0afe12b86711da209247a68d7f1de616ec02b8309046e1ee43e982bf0c9a0b0416180e90c7e384474b8f588c9b19341248ef30ce23b4416f96b31eb10afe32682571e9a16ec3388ed104923bcc1848d7f00ae08dc3dc87d3057e5acc7ac82df0edd193612b8f4d0b7619c476882491de60c246bf8057046e1eec32682090772373cb0c95e30db20afc3b483cd12423ce41278e8b1d5d0afe12b8f4d0ce23b441248ef31afe0ae415f80e91c223a5c7ac86a10b2610c416246d99b9e578cb0c82571e9a16ec3388ed104923bcc1848d7f00ae08dc3dd8209076e1cb41dc873b12da1da40748e111d2e3d6435a86a1190919de171818116a919c633882491de519361248257076e0ee41dd8ef30c9a19c4768830918362e941bc8f130cee06ac1d046779afe3bcc0eb81c907720eec708815302862b0a338c257076e0ee4ae28081097a58dc7a095e31eb238441e780eb006e0bdc6bf820900ae050ca46464d9de6095c0eb83b703920ee41dd8c19183a0c241988ed1158a58dc0a9464986622af2321c5bb0ba917461db83b9059d15360f681f114210b162dd83090bae213c3ea87d1046e002416245459f4e01ca28ac4a317e9124631784908973138cad944b7800611e2258c08b08f7010cb0343ff8b4e56aa0dfc5971f165404b0f41bbac8a4f120dac5f90c71059633b86710b1905360f4883e826b04d426b84b1029a04d432e87190a9a15240dd81b50e26152c25b8d0f198e06fc68e816527f255a43938d1b198e197429e84cd281a2e2ca35847b097106fe0a681350e0e06fca2083fe82cb) (q (ReplayFast.packedGroup 6 0x1f0c8f592bd25c20bcc5d147c382121f0c48181ab08d2434483f82f3212d1f0e09f8029002e05f4082811f22de0cdc3d6410982121f0c0d5895f13692b3e8688463258126d60148017023e36944ae495f8b1200a400b895f2c1a0b4c56785070a021e244b183470d1655c2419d36107a60f5c88889b524510f2e419854b09c613a41e5495f92be2b3ebb88958936b027441b495f923a0f4c1ea8411136a4b8a48ec3d107a60f5c96d84e325b11f0e0848bd4896b0274a8b410986ea1624014857707aa0f5c32e870b09b619ec4b58acf05a60b5440b835912be1b040848329068e23243d6874b03da2e42084c3d707aa205c4af834d1b6225741e9891d09c612d43e1810923fe450c0a38159119104266d8895d09c60f4c61c90e3210e051c0844c398d1636c44ae83d31872232428488372d0209b413d8613254930e66c981fd03ee228c04f88f48f870f441e983d52616440490c929726be467c0a3803904da042c3e19466923b0f5c1e88c392536441490e826d123930e634583d507ae108461c8dc1a146118c9194c39ad0215dc2c283d7106e30e4863860f04de449a61cc5770b0a0f5c41b968104da09ec30792ae959f16242bb83d107ae19ec6d8895d159e138c96d91f11d8e4bba567c3d107a64b648f68ec725c926d623190d6935b074c3a0494584f64842494c1ab023d0c8634583208f3305b41b546bd840e00e403e94fe8b7f58bc43444ed98be4db422f910689d70bec17c91bc881f1af498843a98e0e185202fc3d507ae150c40b83a880a70aac132401f87a20f4c20797710052007c01283d1002e0f4c4ac8d8500a64d8c82b921f0066017c494821b09d64c443d68337067230e49bd44eb87a20f4c9b183d726ea3e8c4da84ed09d60d141a189c50f5a235c3a8838b03da574c99c87991392040c1e3c70b09bd017e1e889590b1200a416992dd05d20b9c9bf84db2345014ebb88d8512b21624014805300be25d416991f3078e16fc90887ad293a26f4455c53b112b14f41d545bfa3e60b9474084db247d0f1e195830905564f348e6405faee236141e980532456017c6e08959078e1eb419b8339115648ea1e3c3d71b0a0f441e3865d09be1eb42df949d242226f40d587978a760eaa1e3c3c70f5a16fe4ac838f293a265c4e4853f13790f1e6c2923f240625642c4857724221eb44d6870b286219ec4de853d068e240408288d685731a2c15c4053aee2014c15688af1b56123c4d84053aee227040298d9f054e26c424d88ae80a75dc44e08d8500be0f1c4ac8d1f0b46251430e8447115e5c3c3d688d7071607b419b83bd0fe61f2c567805700a60a4a223c0d9055d0f1e2c4802905a60f1c1ea845b25d10f1e2c4802905a625641ea82db05d20b8417383c71a7e46cc8cb87ad28621c2c4de89c90a7a1d2c48084610f2d0f1e4ba89590566262417382e105d20b6c26d93570f5a50c40d589bd120214ec0f389c90e961b2a189c13f1ed9017ebb889590b1200a4803805f05a640bc17482e71b95017e8038dcf207a168c6e0977112b2017c81782e905ce26b202fd77107a60f5c7d189b507aa4194835905f112a162401483c706260b54808834d00be262425a83db10024fa41d884470b7d373ebb8895905e60bd46e5cfed09b641c26e0c0350082401a6c2c577002e4f6a4d6c32907a60f5c7d18345068626d44e287ad1b0a235a4d2c72f0e4a1ada4d0c6b513371cbc38748ab8b2a30e23d6c8ab0f5a23fe1e983d516f11eb6b8e87ad0a7626b2455c2ab055e22ac6d5848f13351eb63d689a511fe373a3d6c8ff134237041e983d5092e1eb26e0c4af115523fe6e0853d11fd37066e886e11b8218346d58dcb133537463708dc10c1a373e1e983d51b325c726e5c48f091a22aca6089a49b8305f41e883d52df2440a6d5c3d307aa36623d6cb7913350aae6d58d9f13360aac24689a48f0f1eb43c3498987aa0f5c4c48817137136ee2ff95849b6b3f3c7e48fc69b631a247b14dab855222ac6cf899b093626926d2c3d307ae04c427c4d9f8c560f4c1ea80d5090d3666312847e9b270d1ca904d8f83ee551a6c0d0a1246d35fe2d286109adb466c90a82ff26b9357e6af82fb0f0d357e6af914d05ca44ea6afc2e305fa47e26acc7010dea1d026abcd570a26143456c4d5798b614445694d5386fa56126a7c46d08c63e0a389d6d90e2535062f285e70e81347e2d18d1e9a7f46f48a382e922f1289e1c88a269a671c9432d4d198d1655ca39ac5730e69334e5808cd319b52bbe5778d1906620cb46274d2f85e630ea695c7370e521aea227c0cf089d349ebdf96eb244616449104d1f8082583a527cc77094a293a68ed23b0d4248fa68dd3a92749346656d832b1601345e288943095df30dc5778337191d344e2f9836e9a1f4f7c3214cf78b8a1a242054ce9834e5c0a66cce970d711ee63dc8cd92261333e2338cce99b31ee4233910899af493c34f924a999f11749b74cc98e4e0c9a663d14905c647d264fc48f1991322e06580c708a928f6b6d8a3c990b481434f920898bf116c234911c889f113c9f64c3b8b465082617c6252ea9307606586d098371a2427d42c58c7e0b7c1624c198d2a5b52389c71324491b6e36d8372982f16ecb0e4ba782923db25d2c0572bad2e8e26d917297271724123941504812e2eb658a2e96e351ec2eb4aeb8be2) (ReplayFast.packedGroup 6 0x23343d6426580be06163ff83cb0f3505fe1d283d507ae06140bf89db13ae07a440b8535131627843618f690e920e2462887e7020621f45ea865d0dd505fe0c2805f07a60f5c3d1850102fe1e6c029826509c6427c17d82f92232136c8434265a1460bec17c912909b64222029c0250b0a0f441eb805309c6428c8828837072209ac1558265218d014e012858507a20f4c880909f106e09ac1c88053218505fe28083d107a60f541eb8833030205fc23b84e707e613a69b584e326bd139e1e983d507ae489c271923288ef0f541eb847709c648cc8d882fb09b64e5a23bc3d307aa489c8d582fb09b64e220bfc1810a020f441e9817f09c611dc26d9143113e467a23bc4e307a20f4c231921926d20bec13b803912d105fe28083d107a60f5c45184db02fe4e2c914936105f60fce13b883682ff05fc0f4854b09ce13a4336874907360e74231807d07a20f5c90e8f3f26f200e4371896d2b321ea42b6881108ee0fca336c3d107ae118c90e937905f600e42d0866d12d9228e0c083d107ae46848a2889f84ee20dc1c687ac90671ffc1e5c46307a20f4c1eb83ca8f470f441e983d507ae279440b8535131e27d41c487ff0f36118c1e5d33709c64cca0c2c3a500be0f4c1ea8163114a06144ed89cf1b3e25341da87ad03ce0afc6d589f10ea60f0c1e580b70901061645283a5030a272c272c3d307aa13945bc88b289cb12bc6d589dc830b017c45287ad0a0222ec0c284e52ee226c2272cd9f11fe227c2578dab12a106160c284e5071a256c3d180cb11451e8e1e983d50901139628083d107a60f5427280b7090210dc4d8479b87a60f5c87984e321ed13963aa83af03d2058c1e183cb8a920f4c1eb87fb0fe607041e584e5268506160f480b9118e06144ea84af1b5627ea0c2c5010eaa0ebc0f481630a920f441eb867509be040c469838d10661e8c3cd809f030920ce1e883d307ae1394274883291a7576cbfc48bb93a623fc25288ba918f0ebca9188c6919f5dc446b48cd872a0e344b548c78ff63d82452c3a500be122c4ed87ad08861ffc15fc5890aee16142bf82be8fff0f4c1ea83d72682138c9a443a5874a36c41e983d709f207541ea8f630e6e121c4e981c50e4e122c9fc89f2874b017c1e983d71f4636c46d28f6309f2071446981d507aa1cdc24381cd0e5e14b42c48029114a144446f88d9074a23040d784db05a6233446443a59b4a14441e983d709f207541ea8f630e6e121c46c81cd0e5e14b446f867d02420e9418787df0fe61f8c0f48163119e1ffc46348a580be22947b1867d07a60f5c7d18db11b4a13e40e288d302420e9418787df0fe61f8c0ea83d50e6e121c0e6872f0a5a23844f289cf11f224240f181630ffe233c4a648f98b1200a41ea81af09b60b4c4b188cd88864bac96782fb23dd22967b1872707a60f5cae484f88fff397415543a587a60f5c27c81c51ec61c9c6d28db11f4623344c1851112fa1574a5a897f094e229215fc3911265017e1e883d700be36c46d28929078e16242bb810987a20f5c33d84de80bf16242bb805f0d3204245ea870b0cf5042602f810900520f4400b83d509b606ac08f82bf1206140c484853b03fe157448a860d121a198cb9642bf8212017c0d5810306ea1eb419c875103ce0f043fb87fb0fba1e7415f8187120a140c6e583a513d9017e1ba8029002e0f541eb805f06522e8c08181ab023e1eb447c834712221ffc3fd879d292a061c4c9881713d11ffe3ff968913e614ec4ff48f983561eb4081832906ea23e448181e7302a24161ea83d7292a061c4c5881713ad23e63d6837507aa0f5c4828c7911f2079c1de87fb0f3a52540c3896f102e25ea482c7ad06ea1f8c3ef879d0fe61ffc6e58905030e24543a583be9b970dd429d8535121227940c3c1e702c6061a6e0d58b18f124161ba87ad074a275c4f6897b18f21f7c3f987ff2d12279429e89049a3314f44814c398d821d2c37543a587aa0f5c40b853707492e8e5ea870b159d24762c485770b0a15fc46d89d713c21b04ba7405f821216240148ba300be0b4c48e89df1a320eaa48ec91d12bf1c2c1d5491d87a20f541eb891d12be138c9cb912908c64de24afc3d107a60f549c4911908c64da248ec3d107a60f5448e895f05ea4c6487184632615257e1e883d307aa48649138463213d24761e883d507ae138c48e82f51b82487248ec3d107aa0f5c99090e708c64c3a02fc10907a60f5c02f895f0f86136c36582f512391b2e1e983d725e2138c973405f9746277c2c2857f0d9615dc2c488db00be136c35c405f80be043c4ed405f97aa155c385805e97471504567c5770b0a0f441ea86152205257e1e983d717221f0c179891da57e138c96147c387a60f5c8f884e323d91b2e08485890aee04fc4948bd50cba1c2c33d87c30a0a1b2c29e853713ca257c4fa46cb8a0a04fc49486cb123a2b3c5c8c3d307ae45dc2719174959f0f540a38ace8d9704fc4948bd50b121c2c32e802907aa0f5c16a88170d960414482895f12291b2e1eb83d50b1200a416a8817027e24a45ea85770e1619ec169868b0cba0dd45c8890913ca27d40f186cb2d021d1c4f84b91827e24a45ea85890aee1c2c33d802905a626d6345875f0d7524a6014801712511f0e084858900520f541eb87c305a60b5468c881713c2275c4afc6c12e9e1eb23e1c10907a2)))) (q (q (ReplayFast.packedGroup 6 0x1aae355890b13f2246c4f346ab8ea61aac489888313d51aae2ff88ed123624ba336c66d11da0dec491466d86f20e4447d42bd924e26ac1c3898684ab095415482bc8587075415242bd854e0af4161460d916a0f9c45342c38586162624684a711610b0e45c848f13a10af606a862b0585095612a976d057a1aaa12ac255055e0af44a5894f091a5f844a342bd84aa128c4a742558cda0af412a870d0edd0af615e894b0ec2530444e848f27e6251a15ec917041e084c252849d091622744a189471d3a512c1fa88c512921414a6942558dde5db448b86ef11e218343a38589113a027436082af21f6165c10890b30b7608548698213217e18bc4498587040a1dbc25097050baa24fc42782550faa0af43d34749855a1842377c6ef0e8f0ab436086f18af2161c30846ef913a1bbc29f84a512951bbe3b786c08dd709b480a46e3aeda5e62365c2ad01551b06360860d0426245c10798232f311b0636082ad129d1b0630689170426083cbcc976d09461aae29e894a8cdb0ab4c11460d922e25041c5893c8b1305f41078023002a2274055809d21351616439830e8aff1d1c6dd43e782f20f9a2bbc6f10e221bba2b6c2c906e5152e2d184252f5d14ae33a872f136513a61b7836b09cf17ccb2b44e5802e032ca25843f275a023402393d689c306a404694d4892f16ec2cb85d688ef00fc23b4487807e03ac23bd45b07b510d63a59697077d0fce0f481e703ca299a1f3c21504261b741b943d783ce079445443d5837a4fca1e9cd1507790f463ae86b487975eccb3943a58d160c921c4c0b90f3e606a1abc68106661aaa15fc163072229fa155d38529164dcc232910c830f06c41ab417f83da5e4a084d7d12fc9017e1cb96c880534cf422d934c804b07bcb8c401f8482092a00bc01f004a005cbb88dab2a2900960bf977100be009428089c1095e22bc1e983d5092e2de44d84025802e27c400b9771093e26f200bc029021253040128017071104260bf805f07a6061c29d860d0212141c4fb89ff0bfa0f9c1e5841127210426bb8853b00520afc04d89c1139204242fe82ab0f590afe0c39771057d0e2629e80ac857f05fc02f852f13d2141c4dc42ab83ce1d4cbad41878a7a00a401280172cf202b20c2c395123505fe1e983d709f207147b1872707a24fe421b81871b4a36c415588d680bf1eb4014805f02fe06a40c2853717aa257432e891c830b15040bfd6f90051017e02f895d021e00a404d89df0ea20ce40bf853f0a62240cb2389d682ff277c014809b13c234641c7866306721d441ea83d703ce310c295815f02c61afc29689d680533614014405386920562014c05302fe15dc2c2861500520e24029817f0e1a15040c28909057e1eb2014c05302fe0e2427080290a0a1404bb8973111ae0e941f9870d132e06121f9c2b1293225d42a1851d13120acc4ac43a58aee16142a0861482ff0f441e983d702fe0fcc21a846508ee44120bfc3d307ae0f9c0bf8463224e138c88b438980a60e941c4447789c6440221ac3d107a60f541eb84e887e711b423083f287cf0f441e983d726ee138c9b343cb87a20f4c21396aa874b5b9c1d243898a760e221d2c3d307aa0e946d594c10a7a14bc1e585091182237c46c889707ce110c04f910e87970e94bb8852f298236ac4dc8109136222bc221809f07e50e961e583a50ebe5dc421a8509138252d425388ae886b238ca5a84a7112d0fce1e983d507ae443c271911a8797142c28388ce874b0f441e988e70a1210d44e2438987a20f543ec42ab937a14444e2405387a6014c7b183d709f2071439393f900a60f4c7b1873707aa0f5c27c81d5090e36946d8818705560e244f9848b13a50e261e883d30a2210d44de42ab91c2122c46c41879b62061c287851313e5061e6d28db111c2143447341098a7a2402029c053159e0f441ea870d2205014e029818713c1014e0298109120600a415886e113be16242bb83d107aa257433d839b0cc64f0c99f826588c64d3a0c3c0530a765dc4b9840538212240c01487ad00a6278429d805e80a70ac42c485770b0a15fc1ca895d00a625dca4c88db020a54d4a89890480a71d2c1ca83d507ae0acc195898b2d12205c3fd87f513ae1e7442686c1030e0bac3754029874a014c0148903021314f402fc9db09ca122c4e5402980be014c132818505560f2c1f984770a0a16242bb80290212239a014c3cb00be014c0c282ab005223244b5811903ee06bc3d6816d06fa2552014c58900520e2416987ad071e23ac08c81f71b250e263e1838905f6136c36544778b1215dc2c2857f13ea258c1cc893287e716242bb86990a16140c4708109823204221e5c05f00a606142a082ab8f5a23d41c588ee82ff0f4c1ea83d702fd099629e853b079623042849771120105fe9ca84e3270d014e02982650555014e029817f0556142c29d83cb11d60e543d643cb87a20f54b7387d880a705fc15585070a06017c2c485770b0a15fc0c283cb00a60e5c49943cb8b1215dc2c2857f014624ca155c17f074a0aacbb8972e85570aac29d89e085570f441ea86e1055622cca6087d885570fcc6d5848f139505fe1d2805f07aa05fc15589df0ebe14ec29789e113ae0f2c23b89cb0886530c87a89dd013e53044594477a96a36ac45983f3894e27721e5c39b12b90e265c882f90f850aae132817f0a76) (q (ReplayFast.packedGroup 6 0x5c62102c0d32ec107a61989596830f14e445a4027894a263200ac0270a82005208fc0cb27d9005600a853b004d02f64d3888312e1027617091508107523c4684015802a0854109802729261f0a00ac09d1262005415684a31269005604e893111da07a410a8213004e524c49181610106008c00a889b015602f408f809f21a5047e12a828b113602e42a383b506a6047c48f830d0eaa249a08fc54704aa0ed410a8211183224b449387552946220c3f98873126d02f600a80230156226c4768211013e42ca04ec083042a084c013949304aa093c4c6809d017a129445340bd855a084c10785790b0e5db40c3409d842a084c013949304aa093c47d8391130d020e0418931023e020c10a8213004e524c12a8205055a249c44888ed126a19b443b861d0c0e1b2436387f30f960a4406080bd0139081610a8213004e524c12a892711da226c33681610172528ca5987f283670954091c287055d047e04182150426009ca4989228107085410980272926020c4c68987023e0ab425189908107048c041976d04260e14156820f0af2161c0c3c6112f31048e04182150426009ca4989070f86084c12a82ad12160844923861d111e23f480a94a30366015c3f986c90d8e02743e580bd05210276109820f23ae085493c8211248e081494890150b76165c01987a1108a1da49ee82bb2a49020e01180150156047c0418213070a42fc04e88a8823f005401180ab042a084c01394930cda42fc0518083920e129444c4027804e020c3028083024609640c3811f042a083c109876f2f32485496a81a923360b9c4a94259830e047c04182550426093c12c8213041e047c12a8083049e475c10a927902fa009cbf686030352458c0e0c0e905ce19020c3c123023e009c0418255041e008c1098015038223f447d824f0d8606cc48581870d965fb20c3c6c30e96354c0c394f88383048c08f80270106095415e8987049e0584ab387ed0fd61f9c3ce87cf10fa606c2bf88a913460a240e042bd8106083c10982bd2eda5fb215ec08304aa009c7b087f30fea1f9cab3884d0246047c10a820f004600542bb865d057a02ac3ff93c312a50af608f8083041e15e42c38213055a183c3714289823e020c1078213002a3074a3c87d884b31dbc94941c1aa0e2662091c11f004e020c10a820f04260f9c1b5886102da0704091897911ee079c48d97db29ed048e10a821306d605b4091809b04b20704013874b02be0db435f83e7023e545c14482ad0d550a263a594f90dda07d40f68885120e22fc3fe810f077e0ccc48741238246096604181c1004e1d2c10a821306d60db435f816d023e083c0118015015608b4bf694f483830854109836b02be05b443083e7023e009c0418255076a008c1088015133a25c447e8549038222a405583d7013a0e24859830b21a50706091821504260dac0b6976c8247047c041820f0af2161c1098aab2f31047e0138083042a084c1c9839d057a1e6447e40278106085410989ab004e0de41c889950f32244a013c08304aa162c10a820f0af2084c4b38027132a093c93c91d705660ba44c29295110619ea013c96704b20ca41aa88bd010626ac10a820f0af2161c109836b02da057c48981e7077a1fec3ce802724f2475c15682e70c1e060c04d9798804f096419489ab04aa0854109836b02da244c0f383bd0fe61fec1f389eb0a9221844c2815f06da1afc1aa88bd076a009c1a489fd0ea21a04423861d055a27e2013c9ab1226079c4b38255076a009c108801511d2047c091810503820a248a94259810609544d5821504261b04127899507ce0dac430816d13d6057c4c289130a92079c4b3832b04b21fec1de46c1935608541088213248e49e493f8309130a220ca4789fd067a23a21aac2550106084c4d58355132a0de412786c1130a220c10791d7042a49e42c585790cf6259c17492948d830954041821313560d544ca8379049e0854408927886ab26ac0f882550172036404183b5042a008c1088213002a0f9c1b5886102da27ac0af89850156244c2a48391013a42cc86983090616592c1de425984aa0ed410a821104260cac95d925b24fe0c2c14481c0845b1d2cbfc8f611131020e48c892712761b0411688ed01063d843fa884d042a083c10893bd112619741908c39123e24bc44e83e71245020e7b087f5109a1fcc3f3858b042a15e42c3858104262464041892307ce0db4497872f0d7e1c9461c94730cba1acc49c422d92761b04493874b112e248c4518329077e1fcc3f3891901071b0c3a58891042a0844041891f1832220c1a1892d126e230c28597488107095410a820f040a084410982b324f247a492892d306aa40a412c822d1f1600cc04187a89147225c491893b0d82249c10a82111232224c44e8321123d227e01995ec913b0cac5624897842a084c3cc46c1924e085410986c1072a0dac0b688ec9127162c10a820f0af25c1a441c21504220d1419046c18d82249a439c67f108d218610a821104260db41b5872f2d9d20ce92391c904de499a408c2b312cd1ffe47d809d114d1f663b797988f871f0c3ec8923072e23ea3ecc37f070223b23e1c91912a60e1447947ad8cea1ae23d1d14b05ba47da186c35306160c34a09460d9aa653dc306479fb0320e823cdc98d07ce278a3a3d78310c25a72377c21504263a9a360c37d1245) (ReplayFast.packedGroup 6 0x3984271866891c323ec47b88fd1cf2238433484cf1cc20ca40ec872b0aa6072c39c88f50d6e138c351815b1ad6052459348fd91f623dc47082f51c5623d426c8f5d0b46010420883db10121e045d38da691f71a94470c8e106521ce40ec822b064a23e60e581570e561aec57148f791ee39e417b8dfa91ef0bcc17a8e3691c30ca40ec84db11c2040c0e582c711ee0bd41768df71dda3ccc0ad818691ef040c163832903b2072c6d98e43008606a40ad960c91eb3ecc17a8e6691e7554477f48f185a6004c9f548ef85d6528244dc7811ed9050601880730282226a475cf1111d638da476c0190f9123ae0a18da691d323a401f80351ac923a670a80311b05239e47388e91c120bb470748e985e60be477848e79c8e37ec1778e4a91cb3984b0a8dfa91c7051ca4448e185be0b6c73c48df89c6235cafe95a491b70cb464648b583ba07640e581d31169236646c8d95082a3d2a469c8d31e660b8477648d9883a10446c148cd8ade0b1c46648998b2e015c44c48d789c64cb2469c2e905f63b3a468c5510aa61c6cb48876f1c3d233e2d082e92f752336b548db2917b18f431f88bd1cc1177e2ef85e11cb65ad471f48c98aa6154477496911f35231e21188c58862360a461c2a72a7122f6b578e42916f35f40a28f26916b3bfc6ca81431c4922a60a281471af1229e02b85c0914337dc1748dc29137015c0784821855a4eda3cdcedf05ce399a3b7cfa105fe398238dc71b1c6e37ec1748e048e371c6c77682e71cf11afe2c185750c2119160ec854f03961554081814502aa030a30fc5a70c21183602b805901e1162e00796408b03164c2cb8e788213042492390b304da472225ac63710410f9eba982ff2e990f5e84782ff21510e7e89a826d257108b62ab93e0836b06d458e8503162906d628286448367033c0698112830f03dc674417985ee050c4ec416782f21b74b41836f0bea020ea0f8816804f009c4508083004e08b44b38957002a008c2c381670ea61d443aa89650f122584312853f074218341f3845682cf246400a8375042a084c0b388f3074260640af84b482cf14fc25289608107020c01388a0817b1afc1b940838dc208b4c11808303661dbcc1840838dc21dbc00a837504aa084c2528931036a267c30290cd03e253dc127879a804f187c10a8211004e0ca405e8167030e020c19c88e5291e26020c3c307065e22d20b3c3290d7102f619d832d066e02f2013c1b3030e0f5c11686250b1615e42c38581004e226c31c86150a7e129449940278366061c1eb822d0c4a00542bc8587004e0e7c30a8638804f09541eb8015074614fc0b3824f004e229a0b3c1b3030e059c30f9823042a083c10990bb219e0ba484a4167836608b49f9816707ae1dbc29f84a5036b0284498416787ae06cc0b381878e4a1d6427a41679152059c0f081f527f222da0b3c8a9113608b40d98625002a0dd41de87f30fce059c0da88bc82cf095400a839f114e059c0c343d7802a06cc1d583a10b0e008c11683e704260854c0c81cf0c4a0f5a45dd09921de0ba486848b985fe45ba45ac9810656269a458d1d304ea47da457c275248922667c580330f521ec43d587d50efe20769ef9649060e22ea37fc4091b0d1bbe60c834a8c3f06cc30f822d002a1d749f987090edd187e11680150b1615e4a2e867b0dfe14ec9f9881d094a128c45c460d8ebe4fb42c4c1c727f10f5e22b93ec845b1624116853d07ad16261168015075614ec1ebc48f094a2732116c22d1152230c45e88b10b1222e41eb81f50a7a22da1ebc89b11521d2c30f88a70dde1c9439881b591521d2c00a837507861fd442681b50c1908b645488c3117a22c400a837504aa22641eb889b074e0f9c11688b50fe6061445794f6918722c429d848b116d187e00a837504aa093c30f83c2918312fc27c48bf8c5e048a45dc5d71e3201ca459c09f030922be3e582752a0d229637181549147019c747489da4f247a413792d4912f485c17591e89127034c015489183ee07340d780a701521b8a447c74b0c0a0e4ca7d488582c6513c41a968891074fbcc1545bf8b420bd42df8f8690fb023402380af0e93169c2f4874880030004004810a8bb70224b8f45d98e6e1ca435a455f8bb6157c2ec45c180623912263c5c129e10596263864f0201005e00b81648dab005c36a4173802e05ca43bc0171e0521ce00b943e90c3005ca874845802e604a08bc017022d204600b94e08fff005cbd347fd802e5ba23f6c01718dd1fae00b956e8227005c08947d9802e50b23e7c01718e91f0e00b949a8f43005ca484769802e515205ac01701691bf600b93d88dc7005c9eb4139802e04e2015c0170055163600b858c8d9753cc2bb45858fee1fcc3f087e70b091b266e6878881070854108808312e11b1e71d90088d8326bcbf489ba8d5709bc13d90ac8cdb424c13a91c48cb3493413690b680bb095c02e81de8c0f1a24b40457f83a226b22b6c6992ac10af62ba82bc8a9b07c41e2454986ea357a2a3c069172513062a984c0824f049cc0444f59e5a0052227c1710ad90ed62e284f48713168c37e420b8b2e082a1aac12d28310d4e0fa854c80ef1a1403b430d8c4e113a066c017050e0954066400d8a920032185c7452dad0af62be865885770104993428baf6a19420c6c1ed03190a2610a8b6c82970cdc0a5425983c6))) (q (ReplayFast.packedGroup 6 0x369c6c187730b4201049fe40f18bbe0c4c076814109b21d94081848702ae0764395873908f21acc16380f104560d2c18383272c92061c3ea8dd3057622da189c14107d2121c076803706263b6c468876f030e0b1c6ef43138bbe116428b8313076510462438da705fe35921d9c48708f212e46d38d8305fe13646b2431388220104ab288011036138c189863d0976002425b83b28627121c1898da68a2f11640a085df27d2200428c85170082168caec4519901e1e042ef84e308b20504243854f0aa6155428c8e371b4e05140188059083a2c8c3918b148a330bfc2b7451781da00dc08184d91daa061c1638dd288b3177c1f484871cf222f473084e30a2e394428c880d103e12ec07584588a33177c6b583e90626398228bc5df1ad60fa473084871cf23a4c40093e9062712e423c41418bbe0fa424381d9039604fc0aa84d90cd223640a08e791cc239446b5859f006a0f6c4008809100a4fa43c0882d11ae0fba0a0c1d90396055426c88d9027e05046c18f4500660c4c28c889b10610c4e243879b1eb905060ec81cb02aa136446c8103027e121c0768375006e050402085a307b6200440293e9105a0c4c7d083031b4e138c25c85190fb6016428b874f10da0ecc2de86a88627168c02081d90396055426c88d907b62014416813f0626364428c879b8d3e11e2189c5a300820f6c4048781062519a60ec81cb02aa136409f85df090e19a43b2879b118f3d746d388291c551e6e0ec81cb02aa136409f88c71b063adc2d7878110ae1e6a463c5a100820f6c40193df0ee620a407884788ee71dcc3cdc4790d3e125a334c1d90396055426c813f0bbe121c73c8e511ad619a401a8e930852015c3cd48c5858e36ca45bc2c71bed177e73385df1c4a22dc09f8d9509b23d2c4628e6d105210ac23c4829806620a4ab248c589b23d2c6ca803311b2559444d8808916f00dc76f85df1c4a03dc07681ab2e0613646f28f4b08da21ec7d645df890e3ecc17f8e66890f380424385df09ae11e41068e671ca200fc2ca83db10121e04450cd6b0c1a17022efc4d70bbe1d9623c871b884e23122efcf4b0bbe11e2243c47909ae231c24345df88563652243c6a508f2177c700803d040e133401b85510aaa121cb438dad0e36360c7a28f4b1e7a051430683cf01d601f43b285ae8e37177c01b80ed1c0211e435284870b2e000c01e870b07b6200c9ef84970baa1a6431787351a85121e2cb871b090e35846f281452b1e20a6a2285ae890f165c23688c91b423eb4b0081451052027c243471b9b06374c7a58f57028a404c372c7790b5d177e07681ad12bd03b6076820d0bbe35f46b582f90c8f136c6b245df81da08342ef84db1e4e399c17c856e8bbf11e421980ed0c1a083426d84d70ade17043c0880910fe394417c8f168b5b135c7a543ed8852347a076c3ed041a39e479982f91f6600dc7768e3702ae13647ae8da7085203b468f82791f850fb61f685ac8b5f00ccae545ad841a392c17f8e0f08f2000c26c8f271e2e35f434f8e9316be3d421f6c3ed0c7a08340ab803705f60bf472185ad1ca2167c23c8e67084e1a7c6b580ed1d2639cc40286e516610fbe33488f500b20fbc39185168b5b0bec17e845989b237ea1f6c20d07d239847d082fb1e410fa625984cd099e2342106c24902af05041068f1107d23bc417d82fd02ad0fa60a085510aaa0fa41f68e470452371c2358f0d2d0e3bec2b584631ded0fb61f68141041a3c442a8854f05fe38240d5854287db05041068f1108f2164c00185510aa600dc76596911dfa18f41e785550dc21c3478683ed1c8e081c17f82c71b8e3dcca2086671df65afc43143ed82820fb477b870d1e1a0fa4114846d1b8d0fb60a0820d1e22116417f856b1c8d0fa610681411e220fb438683e91c8e16c417f845989b238221f4c70d1e1a15cc2d783e91ded099e010826687d315442aa845107d10fb62b983ed0b5216bc22c81ad028215442aa845127a111662a8854f0a850fb60a0820d1e22391c17f8e090356191c26c85b0841b050401b8ecb03b21ce42a885550c9e1a94115832527a60b4c010820d11ce1c2c2d685730b56169422c83ed1ded16b639587390d761a72106c141006e3b2c327873903b21a94115832511e100de0a0803705ca0b8c1708e010bbd055e07c8e46806f083417580371e6635f401884790d4a015c79388b7086601cc3c0880910fe135c78b4037841a1c6c23c814105d63c442668efd05ce391c0ee81d90396074c05f80371df2228477f403782825acc6e380370b5a0504385810303ba0764395854f0aa6072c0e987390aaa055c77f86bb0cf6135caa8857d1dee1034205859507b635e445480510f373dc4404471b841a0b9c08182b108f2092438d86a50f3635ac02b84330b821e04404887f09ae3942450c41b11bd1b165088a0d0a062852106c2b10d8a08342b74733801e319a2efcf11049239e2106c2c709b60ac410685df1141191e2a785511f39177e02181ab0e66074c1d096a306e5083626d84791bb6160400184cf041a398473c83cf0c8e399c34f88cd0dc21c343338e7310c6177c3d346c582823bc436288d30492392a362c4db1c1d050647084791bb603e417b88f90d4a03c42b58f5d08261b144048781065223ac0a08da691f30ca439c81d904560c944708ddb11f123de222887e91eb) (q (ReplayFast.packedGroup 6 0x4d5a38dc1d905a5191e323871b222e09b4952471b84de09ec86146a5aed2298a134c36904d1000e35280028dcb09e4367c27722591a96286850718d519a669f82ff05ce4bda32ac2e705e64b12323d09f245e09d48ed417182ea05c40154645a7be157a30bc09508ad18363f580e48bbf071ca7145c3877204bc04245bd9db20db20a9c1f903a5045e09881f7022e054a2d6c0dd20a516063c38897227d15be1ac93e2819b03341524563852a17d22aac59305d2202a2a9c06500c202122a7c059083e153a2a8c5930c2d153e0a1803100e5145624685148a8b063c04245198a322fbc2fe8bf28a3f0bfc41b45198c02181468545178d121aea272c4e50a2e05240a2913c8a2f3fec0a38fdc89cb5eb480340018002228a263c001098d12d600084b489c70004c1044bb8002139225bc0011a8112460008d8e890f00046ac44798002206222cc001151104ce0008132888b00046b741178002045a21dc0012e550fbe000865487d70004c0e43e980025ffa1d9c00127650836000982c83bf00046db41d9800254220e9c0012a8d072e00087d8830f0004367410b8002170a07cc0010ed103d6000942a81e700049fb40f1800203ca076c00101e902fe0008740810b00040ef4037908a1ada006c22d1a41000e62d850318ad0006000800301e2360a001c0011b2a000c1ec80371b4e1a8c07684cf001900de04280410002000c6ca80bf006e13346c8956510121e542b4864681e3135c0008d95017e121c6d340ed8002369c05f8d910c7a03c205fc40d0002000c19481d90e56153c2a981cb0e72056c1f48d948003000c19480ed03b2072c0ad8085017e00dc2a785530aaa00040a4842f187603e47ae84d90216116459140f980060214abb860d08f100060768003010a00cc19480371f665a4c2d08c3b04463d2c3d884d90f26061c71280012aed03b6076969309ae021401b8c3b1e9603b62668003010a00cc01b842f09b6135c61d80371e8a03b470a877d0f2215a2076cba5174e3ada042c0bf010a37ec26d80bf010a37ec6b58e67085e000c01b8e79117a1a8c26c97bd1ca1021605f8d6b1cce10bc081808501da1334b5784451cf103b605f8d6b0006399c0a480851ca200c4081842f006e398447280eb295603e43c6856311ea10ea042c0bf1ad600c4733842f0006052401b84cb1cc215a43c6878f27d21dd44158ba507dd000e0e980bf006e03b47338d952d26000c1068f4b010a036426b8fb30b425ebc1238e98810b000c1068f4b1b2a02fc7338033040e00dc53e84d709963ecc7c885a1079e18f41d98de5008e56a47bd84d91c4a03aca8c94471e4e3af42f1808510ba09ac3d4889f0f4e0ec41f58e6c876715442aa846b08be3eb4b438f7a841b5a4c6ca80bf1cce00dc1ec85a3086e0f9473697af01ba08346f243138f564f7cb0b4003817e399c6ca9693000611e2106c5510aaa116c28f4003806e153c2aa80030c1a210c2cb880b0f5603649ef84910ba903b610680ec81e302fc6b58d83008203c2076c0bf1ad600dc189865d0766121c61d8d82801b02fc6b5865d0766121c6c180412aca201442588010fa220246a68d6509be12cc076863f058e03c4006876c890f02fc6b5803709b2359401e848687670764395854f0aa6072c39c840d0766360c26c81550d6655421d9c3d90ec90c4e6d384d71b061d9405f83b31ad50836217820d062612dc25d410b806e132c26b8fa11cf238dc07584e3006605140858e2b0f1e1dd42d744bb817e00dc0ec854f0aa6072c3c48dcd027e055426d84d91cf252fc46344b7862600dc3cd8788890f11e4001869f2a0511662458b14888b390c6fd8e51028a0b1a1a8c14513b10c4e21780bf0e561ce43598e01028a133423c80370626135c7288e611c021654a55420d885e00dc0ec872b03961ce410686b309b605541a88ad2882332ec2828af686a300dc2a785532cde315a106c0370a9e154c62b8c5b03bb140c3c441d383ba0764395854f0aa6072c0e98739041a040c0a98351081a3bfc1f4c6bb2aa10d460e581d9041a35e405f8e4703ba074c1a888a91dfd0ece01b8c3a86a300cc01b83b31dee0d443be87910996585477e4351806616bc7b68350876700dc2d194ab1dfa1334b578f11058e3b2a106c20d1c110c4e01b84790d4a1b94421420d83b2072c0ad80bf1c8e00dc26d84d9041a3bdc2068c3a858f167c477420d83ba0764395854f0aa6072c0e987390d6e23ca0c3c149116902fe05f8249006e1cac39c86b70f123dcc23c40bf817e11e207cc0370aa215545d2877d0f021e44404856907b6166c71896871f0102fe2668249006e03e46ed80bf09ae16b477b88e91b063d140a3871b0ad218342a240bf817e13340ee81d90396074c0c3860d085621fc40484450f02170477f4187807e00dc6bc8d911b2a3ee4baf856882af595c2b98228828318f4b0840f1806e360ca058da6806f083401b40ed8aa615446ba96911b21014618395b4806f121c2ef803701da01440788e791ad637ec018814508f2000c2c084330d3e51fa076c0370626177c24380ed01e300dc20880330bbe121c23c856f00061604219860d028a01cc3c08857188a1912076c5530aaa39e472a8dfb28a610142d98479081a160434f8b71114100de0a080ed006e040c0788e43030e2312078c5df062613643b2848701e2) (ReplayFast.packedGroup 6 0x11c4634a2788ce11ac878441ba09e106c8234a15956a2fb42828be8941b188431180168f3f1e7c1d5414da86205345a1456d8ada5df4aaa410b84ae042a0eecbb903ba2ed24ffc0c70192044a4fec1950fa127ee263893893f32fcc5ec8b45030a2faa4fbc04712852456311891493eb164c40748ed91da101a4f9c20101c927c6981920304ee43a24f6d0f1241609b494649eb92d62d5c1c98b6093bb38e44ee49e9870a2d5a4f3d3c9115209ac81049e5aeee05524f1c37907222d524f0c60b0c1218dc42280370de612d2119c2330219277ebe789df219209ac85249df84e209dc8ef49dd9c9237241368eac93b7116c88f49d988be4d2a4eac5a51d6a27524ebc2d31e352506a63943b289225024eac6f71219274e21e97408d23006420545cb8d22172a4e8c5430356137a1d3c09910c205d41d349cf876e02124e6d3c904e640824e5c591139526ae4d58279135609bc94849cb8b7625924cac99520152726396873f0c7104c60338131081526264c491ce938b16ecaf99648931b26341378279248d27062cb880e932b265481149bda4fe47ec13793068cb319648e749bb8e4e59a24dcc57b081526c622e911e935f09bc13d90ca9347165c4d149ad935a3fdc1398ffc935b09bc13c901493575f048f049a7832a0d6c1d349a380665b0a390d7990e4209c413b91e28dcb429437290f8933f42f413990de933b10c48004999882e10648044997932e4e442189062932f105c20c9072924f249c3ff4179806205e24cac26b20a1264ebd292b2932306b4a3c498f808e02ca4c6d1c504e647224c5d28904d64c1a4c4d24d04d6499a4c3d00104de4062367d3550d9e48f24c2d2f32f39260e13b90ec930309e413d90de92ff316ca438c4892f325e490d4947876e0d8c4a3497d84f648ea4bdd0a704ea47824bcc465279d25de4bb827d04e24a224bbd30704ea49fa4bad00704f63f524b8d06f274a48f4bef938e92df5f744b782752fe525be84c826f21791ede3db8391073a0e14657423f847e25a24b6c96716222b941998af692d70e2c1cb839916f925a6304860b016a24d237bc6f70bce18524b3d5ff06620cf464c4965ac5201d24b1caff2f1233724aecb1315ee2a8c0c28b0a8a1b1434581495b828e05247ef495983aa4fb20f4ca6314f207a452b49578d2a55424aacac9185230b2493c04302b11ab63a686ac87df167c2d1928124890fae1f583ef09bd176e02185da81eb03d449349538dae0dca4a6c72f1299240e481847892a32114359468d8eb21a3405f4873814e21ca4a7c5f5023d25362fb835e9297577c59c8b0f0a1a2cca4a4cb33020a2e6a4a3c08501f61c6a36ec6dd2c41183e2d287350c1d250e21d80b2922b188448a4909803224224a0c00108151a3626384090d1a1f0a49fd5e9282a532249ec571076524ee89586a1225d24e60008408926f1cbc1ae83269237051482046f98df2246a277c4ef038e5b8c2bd83b2926b0d7c05f43238e5e0d7419142eba412479c175913c9267003c20a440580021012488d20712224632498d06f26fa10ac9d2492f91125c0a496c84d0aed236e62688db15fd24a62f389278dae1632492cac30d2216323cac79519b919a669f86692dde48fa2e5c3fb0b95248eb628072923f444c7ea48fd991a23f466e41ef83de2822469c8d31fe2051c837491daab6346a48dc705017d2466874869f21d5245e3029548882b131c2034413882646947f784152359104e48b842b08263fa248bcfe7083e467a1afc6930d1e163212ac28704aa0eec12f835f0dc60212362ca8d0d89244e2518912922b005c91845f18be202fa489c4a51525244617392c8921f2d646308c5d18b23152486c6af0d6202fa485c43308363f4a484c021027924160ec8af092070d7c0424411882232fa480c6f70e0602fa47fcc87065e330a47ec33515fd23ee1ce8b0491d323a447d935b0d464d4a47dc6a10d4e4d5a47cc1f7035d23d6215901e8d9b1854366858c91e723d4479904e91eb23cc20c934691e7105c218904691e3028c0508a2091df44acb8d910691d74bfc22d930091d34c24982869f2605239e52e838714d90b16350859305892396812869f203d238625b84870c29237e9fa910291b3022c274826091af403c8a9814524c9227e66c80529137227c44d48d38292050c8dd48d1a06a5e0498148cda03e050c8b348c98456095c0ec831d096e1632463c0892de523161158257010a1bf41d948bd8eae1c3a45bc755031922d68058431248122a64548fff08624882454c423084a4022415c8a910562dca454c39307222e22451c1a3032e0212450c695096d227e1c98a2688ef0514ac78477101200243c085c09137287c1ce8a6c875316941d4489781d6607a436c2ff1875217698482ff23011916749869f0c8a200a07cc84501f11246371849090631bec1f5482d808e02ba415c39d1989207e909842b1ff9206617f90fe901f015c2dd962a901b0bdc90b480b887602ba402c10b04811f6eb4086b90b4a21123ecc0f700551f4607180e101091e6e3cd90a90b22429a3cdc5970b3a44c23cac32f19191e365e58bab175e1dce19987888edf28b45158333146d1db66ab87888ed303ec09e47659d065b4c4924741999a0cc464d45b78b4216da39cc5eb2db9000e00187888e5746c417f923287af0f5c89a472385fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe4c46849678f12313419e8ad892c70ce459a48d194da0de4530450d940e129441d4501994a4c52260c963130626f2208c4c10eba140415680270fb65a0421f8c670bd21a24125841115d21ae4b59875a89830ab421f89670a0210fc28686370c6a17e415697d9049616a4468968b0e1a0dd41a99551164e2bb46e984c10cf5374e26f84bf29ee33ec2888cfe91a31404156843f049616a42b697d90a1a554431b863511a218245938ddd1a0a0ea4bec82ad004e18bc6e983791962579c36989249bbb144459bc4a514f1234621f82ad0ada092cbec850d0c5e2c9c57683931ba63a5c4684b27941612945864aed9a1a14446834501855a2b9421f89672d020ae43448ae908231044593850f0a022bea574cb7d15da360c287850106562ba24b3d5510a1a573c4b34b2996522cdc2818b3c9bb743c487d90b311ee3f3a572c24b055a5fd45d380450ba5259e41d8a070956259c572833316213766a3e85d49ba74c2498292ff0c8a40d26e8d63f2e0523d695888f52539373e8f582df2449373695e91fd05d24c5a6e5c46b260d1f063e093c4974f2e9cbf893149b8f1c1c30946df8be61b7a24ad82b0929370e07d82d29b77347c97f4db78b4e18523ffc04b0ffd36ce0e3942e80d70ff40354db18c62157a6d6c1a701611256ae78403092a17141924dab8f92277a6d3d6612dfe0a926d2c0a128393686b2887b50aa1352613d910681ab18ac06a4c01980241b42119056980310c4212937a932730044c9827904de4a3a600cc012479035606a82a4933f1264583498b817e131c34b48afa15622bc8f2498384e609e48ea497792ee267c87649639316481a38fc71f12c6260c90349818da6509a38fc96313021c7a69acd490a1634d248cc91921dd367e0d3892e81db03840764d958116364e14c97229803477c139921093df14144f785fd180127be4f78c049b231fb408f4d8f89aa50326c2c4dd087d360e280850f15ad217642e91fa9afb03ec16a4963a1be47ec13d93068a1b14344b14d79894e128c5264d758fda11fa6b7cc4106fa31ea4a2c46926790e6e4a28cc507362dca6b5c0e901d64bb26b2c4231bcd357e6af91a29ac30b9c9664d5fa43e0b9c96e4d5984ee44c24bed12b12fa4e92654d79b26b125161c7838d17110e0e654838319bd1b962468c548d9f1b3c4a286e49aaf4d5431893529aa7457417392569a9b116c8914c9f894e54ba532cc9f094a122c5324c9f993e299a58ccb190d89232e2cb85bb119534563008d149a87128c2468c62928b09f44a24721afda1c824ecc9d921f53506841845f232534fe61786389a430c541ad80848b034eac13d913285cb0b9417d82e125c10b9691282e523d515262a4858093b711a44ed4d1b988a484a68cd65527dd345605182829a231d14b3e4ce995f6140c5814cd989322f6a551c1cd154506969f780d0833306940cc8084902b127424f881499a3127463b45278a4e137a460c8c12aa12ffe39d872d0d6506560d0819501092fde1dc80fb29d1253639b894c97d315c4a544b6189162fda07dc0fb16c1172e37d8612816b172c05a4abf8d161aca55ccbe915722ffc55f4ab98a0e144c55c4c9ba316481417392c698db2af44f7c50517f917b663b8adb0a0a31b2228c5ed08a1273eba8864f01fb03f407d89cf05a1149e29384c88d6b27bc26f8583089613222f8c7570d6917b62f685f09933125c2cb965298cb31dc2458c64991b0cf4b864c7592d631be1ce839118a503fe07b80fe98d70bfcadd4c6787721a2c25b4c2d8d6230b25f4cbe9156a142c5f84c618d8a129c5924935877224d262cc72f0e4a1aca32dc7370e62196c3f64acf8eae2b3a62bc7ed09091bee2d286fb096e1842628c4df0a5e1322622cc4505f20b848bd4c45a5a60b9c8cc4c438b2a3ef41ed4c2d8d5e12dc00b4b4197722ed42828aae954707140d74477885211da322c4270c89278e300955289df13bc5a0496b92d62a8a4d1c41f134513be1c589e285430a8427743578ea20d5a448c01511210af62c182bc876b019c1da4c1d8c16182415680270b19042e115810a8d7b0f3435e4c118a16605a607d31108b64c8a58cc48f094a2a1458c850b1a212fae874845f26452f9617c82fb231d2f565648be28dd31ba49be846922592e9e233845b26492e8e8aa82e724a52e7e26f853709912e4e5c98b9f071e0e545ad41b5891606d25cfcc4d07362dda5c9cb9f19be0e3463d4811ae0220425c8c4cb0a5923fe19b8b1091fb23fc1959734907720ec47e48db91b62bb65c88ad906562bb25c8c331066e30d25bed59d06560cdc5724b79992a2c341988cbe96db4c1c23392fe96c303f40424b5f802a1faa5abd51303152d56740919724220b9c9684b31a6a6484482697df26892c9e57f850919a119e633c87a08a1b5af42868af696472d64624839518c12b0eb6f8abf2e1a2f8a3e1c60b0eb21f0c05a8ac2962b2aec603833d17bd08fe3ac822b04ae084411f4925924a02fa562cbbf158a2eba585cbd718212a8e55196f717c9104e42287cc845f48b420982f9045d2b3e42289510de602fa555c0a7015200aa546d7091771054e1d581530745285650a8a8d15562aea564cb51072a303a562c395167d2aae546850917f52a8e1c7838d16a52a3650a85010a1e2ae2544d53b0e1d29fe826843126a529f63a883be9457) (ReplayFast.packedGroup 6 0x12da2d6c5ad21fd18a68cb8723242112069f684810c5210226fbcfc71f8a0bfc7ed4df5922637be44987ed27d937a66de84311ff12216259888489f348449ab92652fa6413227bc4cb09ee13e439395c89bbb3a246ee4de5a73a117c8974de386965034aa84c5fb0564fbc549438998be0e24912859324412a0e24f848909422a0a6f0c31706ba02fa6b2cd650946129454d4d5591261212615d19105fe4cfa614c3b7059d0cce0b9833295971714a884ac7a34a0b9c96f45398a725782202cd550809118e2318423084a41d24aac95518522b1c5654c2992aa30a4615408381060b426efc2cf0cae0dc2047c08f01af018c06b4ddda772129c2518a74816b02d44924ac78a06144456341e983d2282a6edc75f12a106960d284389bb31a7c806414b8ea6052a6e9c035007e3f726bcd3b509465e3a6b7cc5d0946316a549d4c9281a57a2489c91315251ef63de96489803073c0e381ae81230244b2c419f833e30021b3c315062e0d9c2bf8084993f484434f921688c74174218938284cb48349e18ca108c6099417492ce9527327c540848d1525359654b84a71a8d224e067889299eb1dfc2d74cdd890a033c3b849ffaeee07f407289ff02a9233e7a385a1044a5654467445981f61162527ca4f09f51086975846321b9099613290fe833f10bc210842d20b1064e0cf8193010932de17c82fb235110d67ed845f20d10df61be8434994b4dbc22f9108837716ec0dd4ca1a4164b34174933e990f32045788c758cae55121b3c08506ce35f262fc3890b42165c9c14c4b94f6129c68540b58e6202d21c1d7152d990dde6258383071e0ddc65b4b098e4e2c22625cd6f18992c26397873712492b9657882d30256055256ad14905fa490a544c69f214d297626f941f0a91293e39787370e76249250fce2d0439185e2f4861681fb03f41694a1d898e16324fdd2310e36152247ecd79149d0d963c48ad5067a312a133c5f306ca099c22c43338daa14b201bc333006e227c125489b8eb22a22199c333006e046457243e988ce117499a433391361d6450e803718ea3cdc0ff8d87143e1bd438693c92fc60ab4013860b0c1223f452e840d055a11a4250821d06660fa44fd952d16121b4252eca1d1136287c63a80370eb21c349e486f50c6a361cbf181ff1e6e0ab4013860b0c1223f42068cf518be12844c583e913f60ccc0ec8b090552297263ac2ad004e00dc44d8a1f0c16182447e8a1d2fc62904255879498bf359410e4a1d887e317c44d8037055a009c50e8a1e96df31d462d4a1f913610fc67a8759055a18e49f991032f6214c49db4a1d8c16182447e882a86672dbc3b78a1f06660e4450e4c759a0a0ce465f4c5f99ea00dc09f82ad0c5e317c21f88f098bf43ac8708fcd2162165401a8c3580ae16ec6ec4ae981ba203a44dc89b0c6e00dca14889b006e092c2d486150bd20ab421f8db318692976a0b86d1039e0daa44dc03714ba226c79b876115d1226e52e82ad113625b261ac6d1276d297601b96e7055a226c21f8bed094a28ba44dca5d19ea00dc15683ab0496056474b8c350142028c44d88e9144930d66ed8c7513d52e2e35186a72265297667a97f4943f29741c28a1e95cb056401b47958f2a1e24626833318692ab6302866a94ab07fca9047958f2a0cac19c8ca091fb0d7ca6745df8366177a415c8fd10561e224b6c49d094228ca415cc3306663122352d6e31205104621d94d4806f104429e86a512da104401b83ab105500de3b082ad004e182430583a9006d20ae208876112da145c1568ae50d4a10fc31a853d105616a4125482b816258d47af80270c2a17a46338b270806361c52a882b11e22a86878845b21e923ee47d8aad154123ee1c888fa92db317c21f86a50c6a092c2d4841115ca1d8415680270c122e2c4b64c5f887e1a9431a824b0b522b9415680271ebe58d430a85e918be2c9c2018d871351317e21f8ae5055a573c4b6ca07094225b25c5c6f512692cd61ad831e95d31034a9d93f313920fa46c342c385860e92477c8ef15d23f5c2138fd095d310a421991088d4b104435287610c724fcc881852f2f611aee67b86ba95cb5f8c5728411055a1a943ad85e9161210fc12582a90b5217d430a853f0e1a23c4a3b8b6721bd1a46186869091e323c45c546a588220ab429e80b088231a9459a841093c3278433a959a88232ba4208843f18022df25e2c7b716152df6ace8b7d15ee0cb46434b358d165a02593d3ed1aea034c20441898e960622591cc0919be0de465b4aad87262ab236fc3650dbd29565e28ab4932b26b44ca49a994aa23feb9c88ff0f11267e17d931693075d8cbb38a1e87370e6c59146a5882210fc57486a5180226a2352c24b0d4a16a431b863515d210fc20882ad004e267c4c183b918022c9c050910718be23842f4835e964f298c53c833d1415267e21f824b0d4a18d41568045133d1a9635284110dd1295652a8cc28d4b1a942088c008d4b092c574843f12da011415689bb10221a94576c625306d2ba62088ae9262211a48744ae98496104415680450ba6303a4cfc0af306e4eda352c6a52ab254cc19e899f14151a963528cbe94c328144dec4a511cd260e503883b095625b24b3d287265d258e5168a37067a280a418c09101091bce41886f3098e3072473c96711ce258c57f48e786760cdc66e48d191ce)) (q (ReplayFast.packedGroup 6 0x15860fe8155035a2242243c079029b04640a6441b84da09bc1eb43c1842a49042cc9242842b165c2c98591248901e626c807882c3350c63240f3876e08541ad87eb01e504b65c18cbf057e33ea03cc14d03fa01e400a8047114a022c04d8155025a04ac09094d128d2170cabc89210652135c09f82ad01b2014c2b585610a920dac3c489e9083610341ee81610c5a184c35f96ff1ca61a5c24341618a9227a45dd8bab167e2eb45d78b1f0e9a05840f383c1193e1fec2c290552f0918b64ca80750eea1eac31689ab26b118b64218c9e883715ac02382ad01b20f8c2b884091662106c0018c5d09061b922b0cddf15c9156e13e90a689771b3c69d869f193e4d7413d90fe84274dc4109897a87c3169cb304213935e4dc20a6d4d12fa901e612483e107be07f4a6880790426392c452407987c253440fe815507420d341ee82ad00a62484abc94690b860eac614853b0dc2135c1ef82a7048e10341ba812d065204fc06c879f042a0ac4572976b283e18ec32980790df218b4a2584bb013610f41f2814d0ab61e242b084f10d36168433588690f6616dc47245618fae558c2b0906f0d3e41da2adc55b11ca13c417f869a91cb46d422e91be8d374eac13792b68ab7036434d855b0faf1f5c4438631139611748e54887a47a1a7c92247d79bb2401a2adc21b0ab601d43bb87750f561f5c318826f1396335a3ebc2070fae1a7c2db91ba8faf4e8c95c9277079a2d922adc55b04de239234dc0d90d36221c03a877d0f02212c42b87d70abe18c492248879fea4014805900d041216ec1e7859127ca1e9c443469b81b2086c34d80750efa1e0442588570cce157c24b863124ed1a6e2ad856184de117480d455b9fe20bfc83b414d83fa055409094d128d2170cabc814d03630774617414d827e0ab406c8b612d1e05342bc80750eee1dd43df87ab036213c6920845d246906c601993c50ac2167412e92b4829b370c34f869b1786053455281b10fc62104413855b09e22fea6e1cdc31c9a48e422e92449c9b165c7c596711fe5370e3d8877f00ea41a422e907696c30ab460384a31815279628a8b61180915e683a8fef05fe40221f0c1fd29a251a42e1892113ca15d42bc83e11b8622943cf8e4b8116039220dc41b086610749a34b1fa4264b4c58f91989a774d2c9ac846521f527960fe940113c90d4e6a28cdb180a34ec5cd968f057d07be1a981ee95ff0d4c57f81eb14cd34f62fa87209a5309bc8674aff86a607bc57f414d829a2f7ca8b8b4c99b309bc9464bc3978652745e34a27944e2512650c4671fb125164a290fc98df46fc236908c98134574236907a97f330245fc8a38834702c40d1880a81ff03fc38d42e585ca32824f5cc6f13d51bee72986970df530a672986bf2dfe1a5c4804a89951242aa516ccd914592cae69e8b2b2d9a34a2418c831213507be0f981ee8e3730a438d4a1d896e2872617cbaf293a2ee2521ca43293a293255bc73718320c9c09b8c2e9407280c2478ab699b333645ef4ae795ce2be2723d31705d24af2722c5030f11390e838902f05d2401a649d12f21b20ba48524241891e1294631410b82160902196c32d1925310e0208c42949307c4a5880de8a0729342818a489c7f122c5234ca5a14e117c91a49db93b6329271dc4a51725315e1fb8c569c6f24841a546418b2e190271ac77f001201ca644cc010131267e176899e92d30ee44b4474199121d026bcd53f10b92f5ebd18d78823b04745eb45178ebe145a718c74b28c10a860e782a08fb308543ec49bf804e0ab44df43a780320e9a36ac6d5172125a63ac8968918b084446248c9842a232248ec329123938be71490fe9c5b0bd497f4e2b849657a421e4e29a52a09b490b4e2590ba2bc49de4c89867a3222711c3f91aa93886be48ffc96cb16ec7ba437f872e13bc1bf8b649c3f091c06a82ae995f0044761411d87160dfc1cc8cae822b047408a802a9c3b38741cb838d17bd38765a6838b16ed383644993ec9b4f028c0508a22899314d42644d19ac8602c4a8682d684cf099c05f4a5b9a32035250dc4a514b5228670082ae82eb05d426c843e82eb05d4a688159087e169c15782471b4d0916115824a82eb05d42d486110bd215ac70680b1048a2b341a5875a848b05d412481750b52184c9ed80132cc215ac35f88a128ee0b54a0a824491430ee40ba85a90c2618449ed80130ad61afc38088a10a4d05d650d81749c3308e41574a1b8c2614ec47e85a70c265bfc2a4885d06960c5c1dc848693d313bc61e89e9175d20c661d90f08e7b1d4c15f41758c2614ec0ba42a38142286a0bac8fd1c1a152442e93cb0696184c29d885d0a920c5c18a83b90d7e184c10181750bd6121c1dc82a30e7a35f2151c2a32dc505d642e8549062e0ee405886bf0c26121c0ba8d7d053e0aba0bac85d0a920c540139477059205d4027802b040a244a30bc61710621dc2708ce111c2b128c709c4a51469384651984a7180938362a0861297cb1a842a8485d90ba20367068be5101a44fa5f2c2f105de453242ec85d17ca482417e913c9c1f07ccb72492992520dc2706c2f305da0bd48ce4e09a36e381622f90908c5303ec16744eb8c5213acb78914698e305ac53f47478e3a1d1a56fcc710a162b7a700d44301a20a926c1cd8306ed05ae216842f209d02660b580989bf70b44391c3b9062e) (q (ReplayFast.packedGroup 6 0x29c054801f06961bf44514079835a01de124836d00ee01e41a282a701c603843ab82ad111214ec09e80fd0e361afc448413d803e038c09e888902be02242a586d3292654e445e454b8a6a05ea0afc54901c6038415683ef0b8e10fc9e48d6e827b1d5c02380b31286603c484407980ee0db4124801f048e0a9c071834b027a0c543e8813d003e0d2c18a843b0a76057c04d82ad0166011c2a5819f087e0174bc386b500f2545a35ad787071a0e2c5b2805c8a97067c21f8bb118922d641c8854a8d37128c62745278d363132273cc2b241504f600f834b01b2152460c853b0d9213e42e388d909ce54e40e68cc90e1d01de1b686b5068a0384071813d00ee03f209ec07713661a241d0801f01de2224443813d008e149c3e846b586da007c12380e101c60e841a58d21003e0d2c60c853b07420ab40778889110e0044023843f17ae1ad42404887ab5e221a4fbc08b2a51221e059808b3031152e00f80d90eda13e21b6c24906da0eac123888701c60384153854b068a18a44d7c1670a85152e159801f0696152c18a89f6910f0acc00f967906960c543e88a2b0a9710fc0cf82ad0c2626bc443436d84920eac2a48247054e038406c82b309f2007c2a5836d068a3064364436d8566026c00f82ad069631649188c7102c260dc08f95291d460db44f7c43f06fd152e156861301b20acc27c801f2cf252d41a587890e4e1ca460c8adf064e5c4c2a581cd087e2364751811f121e265430289ef26b1243e5dd848d1765152e159809b055a0dfc2a58bb7121d19463288bd6986f04b4251960898530e446654bdb997e0e445c1471589461c525bdcbef14ff128c5f644f994fe13e24bccea91bd615821fec3fd12f12b160fc8ac4873b121c671839d16f52f4626584fa910f067c4434ac5a98e06ba2a5c2ad0c26036424180b3008e0e249e4851924ce2b1490a854b20a12f36804814522912eb62179008974306146014b8d879610c41094b759712545c6624b71970e330c67f81851a1927fe6608b8519fa061468548878712007c15680d90c26146456289ff187648f48059241110e57c25b4c01f055a15b44f2980722412d9624e849f18092d86bd7906e92e30ab430980d912e12d7e02388c70fa12cc600f82ad13ca0fd48904b1fa16e42a47ec879b2f5d08b61168d1719952b26033813c958b49b491197af20b52a96318880e92e325c49c6851893ff30ec8a549ef842a1a7c44397af24ed27ae1098433079526e618a81cb0109191e3168647042626e41e549cb9baa3fe46de95e5137316e402c8071042a2dc248bc01f055a245a4d7c5191ad9260634489b292f75bec5f0438593de51321aac355070a2da41bc8b74870b0e141c88ca692f304e4ba5493d803e0ab466944ef8192032c4dc8c8a870313bc0ad838113d124a600f82ad161e128c58646df83b21b7c05f4927a80e5922490d2310d661c6c00d8cf691d7532c2eb48e584e209f476048cf8bea534a0c9c1ab16be064a448c7290e621c3a38ad49d17c11aa638a86a88aab015c2aa4773adc6344c23c4763a47618c491e4705898e10222f9cc192ad6102a2bfc7050ec50036006954284d3024c2bf85f304d10fbeb2b88d90b0603f21f3c3e725fa491417391c282bb0fbc0ae45c7856615242e3463b842201a401545c7a92627a22b0c01512510ece13e8ffc872f08ac12b95210b8e0eca1bdc5a90c210d565ed8b4706f62f420fec2b31772521c5d741cb81260d8cb368d7c829b313ca438c76803f007c08c8561029a007a08dcb8d173501e6b47973280bb2e142518b82803f5c3c03c843f00ba18ec0ac811b003e07f4ad18db306aa072c03c819f072e2d9c4c0839a872f07f402e94390c76007c00a8927011a0d546d9848100f2067c15688eb119e20aa02ec079087e0172159c96b1121017631d82b30492046c0a780e1003e026c03c81fd027e091c0cf85db12860174b1b860e857b0e5c5a2838d17b10176042805d043a016c4148d7a856718ec00f81fd124251a4abc809b00f204fc15683490492091c15382bd11b213a40cf860f05660dfe5d88c3f18263124bca8c5c8567297468d837f0565183e5b39483073511ee6b0920a872f0e2c1cb8b728567183c3188bef1966325c159889c81e70cac19c8ca2803f11ec1d083b701e618ec0fe80e1054e0d54a3281cb003e1e7a264c773186d11ee0ac80f388f618ec04580890042004403c879f07425d44a0f80f309bd11ee264847b0c7513260fe957907420eac31d807903fa0554a3482bd078e04acc0c82a72cae160c26448cfacf22f5a448c9eb1589007e57885752a0a007a434c2f71ecd1fae6228cc71a3518ee31d853b07561faa1c0cbcd07022d0a3f5c01513fd1b9637290168faf0ba446746c18a5622f2131c26104c600644dc463b8d8201e421f42ab8c760aac17d8d808df71f34393872f2d6d1b96219929e8d8301e40fe82ad033e512436089fe8d370e445ad466ba9920a9406a973e8c7725e4a3142bd82aa04bc15e8ae48c1f485499e90511052499a1bfc60f0d7e1bea10fd449055a2f5a0adc37f13d101e631d8047043e07f403c815b025e19ac1538e2a8cd718ec0fe807902b604bc0eb81cd054e500449e824a8c7707f403c977702b518b610983cb083e191a00fc57d003d1616a64824a890f2b241c98391174101e603c84870232) (ReplayFast.packedGroup 6 0x394c3ab8af109b2520c18081f90a7e0a22180c01f055a1cccb3c980f087e10246c38b671ade0b9423493c2840b00040d4820484cb1c34a8f41df83be07e41328077060210fcb3c821e860300040d481de851310fc10f426583be07e403b834500020ab4025853d04ca5ddca638a5101ca0a9c124828906021dcc39089e4860300040d581de84cb000403b81df0a7a012c00f81f9068a0ab405381a7031e005407087d101e204e45649231087a19420efc0770002077c21f820504ca1bec15682b3279214644a24265803e10fcb3c8733055a0eac1d087570da6603c38292310ca1081600f892e83bf136400040f98e4e34ca048ce2f0d3e5f9a03bc0770002007c1569777298e091c153834b01f2184c35f820503f229440ef853f01ca031c04887c92a1a20f42f989d309da169cb02420580ee0ab407c86bf0c26007c0008249054e531c657853b0f9221eca3b883d09b214d40cf843f0ee22d9c1328d6e81f301dc00094c72eee03e40fc81df01ca031c10280150229081607c81ab000103e600f807706960004123820501f2007cbbb94b50a761c9c15983272c1a012c5134205803e0eac29d80f989b2133c21f8de30dd101de07c80150002010c00f892f0bb6029c00f80770fa106d65b28b7a829b2d74246835482030ab465a40f98002007c6cf4079a106206484d40778dfa0d2a000c001020201dc1538249040a01e421f843d01f215240a6843f298e0ab41ee84cb060214ec00f86c106962da4a068377036905362a4843f298e0ab41ee8535029a0c0635f87012cc21844a3b8dfa829b14ec5628e1d055a1b046b68b692fd60d4a07cc53b002a007c15683dd02c20fdc18086c1246203e42f4811e80f3007c562853b2e765ddc19482ad029a0db42a486b52f0e31c403c83bd00ba1fec3ce805f80be24a21bbc891129e1c821b6c01f055a1db44d986890aa905365629777003e0db470e814d18e22e0c58680a3020a420a1b6cbb918b6149c63842058002040403b824906520ab41b684eb04090db629d8ac5055a14d42758bb918ee31345ad873d18e50816a4e869a829b01e46f48bec8297316ca188c488203000403b94c7003e0ab4080814b0e061afcc01843f087a169cb3086110f3e161c2f487231b2208120a5c0770a820924000824702020a9c03b853b029a0dd4a6397770652007c15683a12e76052c21e83ef07ae1564251848b06da2aa45c78505019652ec5cb436d881a5ddc9d7801f055a0364051836d0f36032ca5d8377127a041429a82bf16590f5e21f801f2e7610341538247298e5ddc19482ad07ae028c08d8aa7120e2ddc06594bb077a2e543fb850b0fc22e741a2875724620f745b1811f12a231e42fa82b10db50f5e9d7801f055a03643cd83d70c0225241bb43ef803e5cec1ba8329055a279459880cb29760d14918811f0bea1e7c15883ef094631b21f7cbdf17f637045e3414b82960e1646786e686ef41ec846880f1f890db600f82ad0186332cc0a805e82970ca41568715169a007c1568bdf1576052c602414d86ea1c34156816114a2032c20697770652007c0a68301297648c45a085ed023e180425185f515b22d6c1e580a3028a423a0a6c0d9055a0534617860109462d6c0518b1e840b24841a5410180ee1c341b68249000201dc29d820506ea0ca400f82ad2e765e1c1de87fb0f3a040402e8b7b0146017c1eb8601161d04066f496ad02010db603b853b055a35bc116c49f19a108160fc821e82032e345b240798ada28541a2941f183501de0008077158a0acc00a82a7048e531cbbb82490652007c156861300f204046b6944d18e2146421f843d09d6150c1ef83dd099608b4065820529760fdc19985f50e420e14bf7422d855a184c00f89e501861c8411685f518b22e42080c2ad0c260acc0b0810101965ddc00f80d909f20c0491894bb023e34f45a04301869631f43644101855a0acc6388d6e80f3040403c413d887e1462080c2ad158a0acc3098d6d13e6031cbf0852f08a611acba3407993e6031cbf082ad0c262b1415996790f120ab4297890f08a612ea03bc001048e092403b80792cf210fcbbb8153038e087a03cc0770d325ddc0a980cb0192071c1d194c7065201e4b3c813d19ee0db462c86b309ea1d0c20682ad0c261a641ba94c72eee4ebc00f80d909960f7c60d860d128204042d982b106b227940618ccb29a6084c1e58145077e08542eb87f710aa1f743bf830100e2106c02b914e86db10142658c1a827b0ab4309977702a6032c1d193af01b2272c1ac864713c901e6bbb815301960ab4b3c816080ef0e8cbbb801f069624dc27a81530196071c156861300ee013c30688df089d01de15683a32eee007c1a5893709ea054c06580c9038e22542bf80770be6105416483df0c1901de00f834b112a0ab430983ab2eee054c06580c713a614dc22986e6800301dc2a080770492091c1538079027a0d140cb81f901c2057c000854901360ab41f784e913de4f244f38b0a82bf18a407e816d0dae0fbc1b84001800223640b695b88003065c3cc854903f204f4b3c8015055a184c05380a9003e1f4409c815f00020db4206854b16160ddc4c98555894617b22a5c2ad0c26007c06c84f90bda2d044f189951066227490a93590aaa4d721b6c64d07c5057e21e809b003e0ab41bf89711b0623ca09ec01501c2)))) (q (q (ReplayFast.packedGroup 6 0x1f43d741bf8a8e53220c7c07709b24a6203bc07708d2431203bd2ab01c6038480d84250246492406c818f22ca01dc123928280ef082c0a18076831f406c2d181232492036475c80f1031e56b4951418f8422007c0348aab125d048e80d92ab0066015c00f80d90b76165c21897af00e21ddc3c087d510ae59242eb83070d320cbc1a59282822306040de407da5521f943c8814300620bdc351856911024a9c074927b283e0c1c1a040778ef201d2002c42123f2001492c92fb0b2e01dc81980330862015c03e90dd01ba60bc40787770c5e1f54091965080fb063c09f811122fe10848fc92fb000a49642dd90330862165c35a92d7037e18bc2ea95f510ae0a1c3d98f8b04f209ac03e92fc837f4bec819818f027e04448bf842123f2001492c80330d6a4b5c021805700ee165c0df8287037609aca23927c837f01dc157418f884247e497d800524b216ec819843100ee165c0c74111884247e497d800524b216ec819843100ee165c088818f8b5e1ddc3c087d510ae594445f85d4822340cc0a292f680ef4bec03b842d25ed01de97b80d9000a496497d85bb084247e42cb8eeb206600cc02b80710f02215c2eb8c170d3201dc96540ed88522e9203ed53924f9001697d8005052a49f4143842123f2165c819824725960a9c11c80ed21ba01f4136836d0f521eac3df93df04b6159421885d70d321922076c005054e0a5493e842123f203b4135951925ad03b60028247259608e435c878c80ab165c7c5841f06250016819800522fe4bec21091f9048e4b2c10587b10efe153c9738547299210346ff4005800a437421091f901da09ec13b826d25fa4b5c93e965f00aa06ac65740559dd6001486e80ed00aa10848fc827725ae09b493e827b25fa40cc123864706c24b2c97d801f055e1ae431784b5282e29044d1869501a24b9a076d033048e4b2c088842123f24bec7c587b10efe5a640764111800a191c86e40eda5ce151ca64840d0c99015621091f904f609b497e94e724f90016088903325f610848fc8eeb00aa063c0df88430f564f7c3d787e50f621dfc3d493e900664b5c2cb80ed22fe001443292e7048e57a4965830702862abc1c8833e837f1524076c0ed1ba1063e2108055031e091c9de418f82fa4bec21091f9022240cc02a92d7000a063c46c84e924fa09ac12392cb087657a45d592e7037e0cd4557443b95862c2c204c68b0be1001681992fb22fe00140a182472595044602a92fb084204fc088917f0a9210240be9033000b10848fc80051085102600f80b08223007c02a80b10222010c97d821108423bac0fb818f0aa613a401580870876170c0a792f70d7235e496586a70f11044600f81112c7d015602a801f1b5a015400f8247259640cc97d8211084247e48bf820b0f621dfc2a792e70b9257a41cb94d903420abc3938737075625a431c4055848e4b2c97d842123f240cc1ba85970d6a45fc10582f302861ec43d7877f0fca153c97385c900d257a42a3830708122b5c19f8341081a19fc3a886a71dae01d402a94ef2ff11ad677581a701da52b2326c64d00e901f603e807b0d6a4baa210c6db0ad64b8421090dd008a3a6c97e846113224baa210c09b0ad64b8436d846d08424bf42d485e910e91b6e97d86db0552092496590330ad64b842158595006a1b6c1438243054e496402b85bb2ca257d43dd87d50efe213c0398b99027e1a64b6f89a902ea180497e46db8ad64b8412492cb2066090c01a92fb24b200dc21580570b760abc06c801f0daf01c43bb87810faa215cb248b99060e3daa35ac56324f91a6e06e8aa48ca309241a9464d82924bda324c0dd0edd191e06e9032800b501400243ef855a0fba315cbb1177212ac5144629b04e2fca2f9d18725820b9c90045ef8eb218e22f6d4d127d9176e393899a8b1332dc273435580ae0d522bfc59d0f81156662a848f148908ee11d82ae8aab0abc14d824a8a971fa41a54527955e30445d744f9a4d24724174925089eb321435386a3248513b600f81df07722ffc1a544bb871a0e2c0de4479856623a2229c0a114890d9e1b380fc82830f3c0a04447886257d20dec1bd153e114c5a681ff0aba2d3c0de8a9f003e129c50c41bd88f22d0c25d81bd1692111c32e84e316a207b433a8b3f16a60accac687f5109a14bc61c8b4a89c707b4285867f067a5742223c4e3088e2862271c1bd16920ab4a5a9679169e14ec3968b51168601dc5a986130a160cf42fe932a888f111c0f584e30ec218e429d852f168617e45a98b4b056653da271c4a7169d12ee19b8b3e837b138c5a78761296a286425d8b45088e06f42478b4689c7111c25d8b45037a12345a341bd87ea06f42c484848977127c5a782ad09422862223c479088e2d1c39494b5091e286223cc4531699111e3948447296a2862223c6250c56111a229c4a3094a2d3c1568a1886d317a46bf426988f20da413485ef27f5113e6d586ce85a30b3c16880212cd909762f0825c883717d44b74405a0fa423c137907887df2f8400f82ad0c922f221f5c4671e110f5e0ac81ff0ffd0dde23f848503aa185a05fc0bf062e138a1b6c03927890d5601995f686a7090c01b430197de28bc2578bec85130fac6284265aca2415a102cdb51c4209dc375404f87be013a076c01f01d9077e03b834500020ab40ef8265040a531c124951f0d7e) (q (ReplayFast.packedGroup 6 0x21a05ac4251fe5021e71984692352021c04d8e08810f169c10885e906c2185431a87c3016900068af82352352021c02380010c5e18c48e185a706a7386c43e86130d7e18440a6853b0b0e590c6fa4001a2be0c6411a91a9010e011c01984310b76165c10b8057101e111c32180d9091e0a1c427944727d245b41f8826f04d646bc00091c2863310c42cb803300ae5bf418c965c810f08d48d484310b2e00cc8488e0901ba11ac40791c30c5e0d82000c24b10fa169c719919d0dee000441680b1055e021c0ca86d1076a12d211ac0570b76076411a828708d24244218859708ce470ca9c8e8d22da4674135960b2dfa0c663d584a71a1d076602b8597006610c43dd87d50efe213c03884a70c85052e18c831b231e03fe16d8004817f090c8a640918bf646da001c2ad004e1d64304860b012202fca1283e3009a003c0088013055218d43e484cb0e0e1c3437a853b0a82104c210893501fe0ca430586090eb20ab401389350e3619342a485c70d1a000c479814a81ff1bd4125864d100902fe2a0870d0e0e024432486090eb20ab405f82a90c6a0d4c28180ff2e0a19fc0ec93c8817f150437a870d0e0e0244324860b0c121d641568027055218d41248935071219ac35180bf19021c6c10e808101ce23c445493c91b1a380a351c19f0cff23c45b393c3106119ae07f97048a4f29142528c5a8a0718d411f80368123024421f41d9a77a5c144f4409189b202420d8c0dd13e9024604882a90c6a10f411f95e8816b1d64156802701a201a446e8625126a0aa440240918c120ab4013860b082619ac1ef93db0c921d6412582a90c6a0ca429d843d016a1bcc28183f7282e30740ec870d0a8215242e38789036202444ef45038c6a1d64379867f0a760ab43518acb0e1a15243c485270482140a351c60b0eb2238233fc60b0c121d64156802706be2382335c3df0c164f6c30482ad004e104c326c25704560ee471b824a8c930ab4a4b4647881610f230fd4151192573a2f8d4c901aa5fec33545e7b06e244a2e6d2b504d649022cfc8d114710c7e09b831e8ad3200440488030faa1e0440e452389ba5d721e8c09b09b202042b4809b09b2173402d85e709b208742cf81a907a2136c1db82492b3658b406c85231b2e35ecb1d8d768bcf136410e84db04ae09247878fbb11ee368a2e6c09b09b2020410e84db0b9a001479882e12c6630ea2e6c09b09b2020410e85cd1d9a0bec7208c3a8b9b0ba426c821d143e30ea291c52304ad168e233821c87a3168c4e4968b055a136c1e883b707721b646bc98048b470ab426d81d70e5a0ee439d86b306964ffc05845699cfe07440d3879e8acb2724b164559a7ce59222a9cc77055a29321c3d46911f10de608e838718a62efc1bc8c46870f1b845858387072630f21b9c11900a505b60b683728a9f153c519848b1461153e24784a517e9149e1208a428a0f05b4643836a89ef0a541254373939e0dca274c03709bf15ac12543d18e760f44b1644cd839a07444814487a0860ba4813443b9076128c3b2425f803e0ab40618ccb067a00320a6c43f07be169c243843d00d2150429d870d09da1eb400a82ad0d7e0d84b308d9104be053421d448789da092c22bc56b087d10ee474800c8843293c0eb8924883f2a24852436783b20d9a201c40304f609e48594403a4ce09dc85b43618bd2187a129c2530f4d0cfe3189204866b00e464c431390ba1e22144c7891772149c5da425f82e251da12dc70b0be1078639383170e35063e3b082ad004e063c0f0860b0e0e18244a841e1855a1d8429e80b1031e4fe40e481c703c2132c29784cd099e3494918828904be00842b984570756096a0f0c7612dce14f49fc81c70392078455f8a912c6a0ab405886990c5e097c2d485a70626137c478839b15e20eac87d90ff213643c49e185cd1885097e55f8f5f055a18542f483ab0da2100c12d804d284a0f8c00982b313f623cc2ac425b833e23c41cd8aa083c33d7cb1a82ad0162009c2d283a909ae048c3d08c67121a067c478839b1f2e2df486f418f84b61d849fc81c9055a009c0c7860b0c121bd431a8924831f096c3b093f90392071c15680271ebe07842d383e3031e13dc091800f0da210520f0c2ad0a7a097c478852f16e21d8429e852f04be58d415680b127f20784b7395270bf20ab4478839b06821d444fc895d050a0cd410b9655067d0d066628cbd1a222dca19fc9f907361d4419f8b891a02058c5ba433f90e21a7c1d597e6866b276c34f8d4d2219097e12d825f06263d7c3b093f90392071c15680270c2a048c2f486d1033e0f8c49984f68627169c0cf425f84b61d849fc81c9055a009c30586090dea2c2425a425b8ec24fe40f0853d2dce0ab42fc853b0a5e2ae4538825b04be23ec2898509090e335212fc25f06260cd4a7b897316790cd657d850716050c4e5908507165d097e28985091a5a3354a7b8d3884b70e6c5b8895d0a1633c467c94f71975082e66e9686831f17a41f18615002235a2091c5e70d9901f6010801104be033203bd01b024601f4924805700ee477400f80d9255616ec0c792830ad64a6401a86d6831f01dc12491dc824701dc8ee92ab085615ac94c407d80ee090c8ee407780ee048c123924880ef4aac941818f22ca0bcc01e80772532082c3d88793203601f495684d1255215a4953407d8416) (ReplayFast.packedGroup 6 0x16ec13880811aba35cc1e882d906120d3c6b18c8315c203a4211833d05821f4c2eb41d1843a044412486512c5a036400f81af1c720f2412b8209006a015c0e88f051d563bbc215941d04e2094403880811b8a1ddc76483d12a620ec20e8c21d022238e412486512c5a036400f825700ae06bc4178f291d7e09c40408de707a20742139c057006a16542dd842b11d5074612b83b707723ca41398ebe835f38e412b83b7077206bc0e88f291d7e3c1438c959b1d2e12f4139ce271dc2050c184834f15c1074641f8256835f095c1db83b91af635dc6b887192b3612f46b98309069e2f02088c1c903a20ee43aa873d04921944b1680d9003e09cc3818d7b1aee1c641f7959b01363a5c0d781111ac50fbe1dc87031aee0fbc00f821d010218c42ac4703803e036412b85bb043a16541dc803500ae10ac038878110ae175c34c871907d5156612b85bb0b2a0ee46ce8f090e9e10ac38c86990ab109ce10e82570ede02041398d9d0e9e00d402b842b124d09ce2ca8257076e0eec3818d5d1af656e41398d708edf165412b876f04fa1c0c6bd476f876e0eec79788e51ab6353a39ec76f0ee6026c3bc873d1cdd1de613e827b1c911dce02d810d07a2372413c8dec8edf095c3aa85bb043a0f243ad80810466016c08680412cba0f443d48df31b7e37b431f84612c22375a3adc46904391d562d18fb48e9f095cb128ee4846708cc1e8810c8e7b085c13b89dd1e5d1cce399827904d645aa399d14b04e644e2375c6eb2f510296001889a800f0374003406f805e10cc0a280068017015c037869f001501be21985c0801751ec2a84007801601bc00380090f0a0292005c77d0ef61e443c1800b020d0b1e21282c68e530114b514715886206c2388c8c70fa2068a387d083233206c48a94705acaa2edca3a4703806a10ac300880e8de709e48a446eb8dd609e466c46eba3b209cc905452b8a8614ac33a854511790ece7e383b320151b9e30e82928d531c4435446db855a1514309451d88d614742b590a68a3b1b9c37584d9211a085c03b85f90db61474b2a82130de6217a37dc9e5055a153a379c59d046a44aa375c4d722651b9e26591248db3022c42846b5807a16dcad88e350f6101de22e8ccf00ee13648da40778d6a4e6403b86d88db70bfc2cc863d2812208c40d87b310c62ab442f46d988ba333c26b93a109964e4c36c80eb05fa418443387931102419a36cd519269508d63d7884b0f6200f417f863d2b6e3aca03bc45d199e13648da939900ee419c0a280ad922e007c156954a80ef117466780ad055a007c03b811f09b246d429d93992b22030a03bc01f09ae4e8402385f911222b440d6923509b246d417f80b3011601dc833826f155e05149cc40ad999e135c2fc80ad2a322242056c0470bde02b429f8234815b011c05698370a76244a35ac46b1361166eb1b8904899b073c26645458e0e0532076c03501d9007600e86b483c31cdc0f041ef95fe155c0f7419b855a166a055c0430156066c1e885448daf07d42ab973b003e383a1d3c011074d1b363f68b268d8f07e443946b5801e388a208c3d108211a961a4889e8d47129c2478cea8d1b14dc539467f855a149a335c3490d71046e08d84a309162e3a2f3c6c71332267220cc5e7263a106481f45e7882e10c481c459b8b36007cb30978d0b4e067c46185e70d720a9c2fa89a90eb517eea8e824a8bcf166c71c81de8b8f17ac71c86a48b371694b3045878eca12a441d4539a14e478413897e68a07169c71e4471828a0d52210c4210e9e1d4465f44219a0a1d5466143f1997e12bc66043978eba34fa0a5c26f251502d617f938281231d8469f4087a8da34ac2fb40019fe6470405a914d010e470c0008091029620243d986011f15052e8e0814b10fe46a205ad1bd016a052c8d480872386166c7f9824322be470411b8249231d02d60a591a9006a3fca043c14b2352021c05a85a908b618442f491b6816b02d40a591a9010e11a422d8613212246dc1bfc539016102d61cb83f1029646a405a808708d2116c3099091236e03842fd95e10e1a0a9c4fb968310ba0dfa1f8c14b087d0e5e7f9800123810c8e09c962682973fcc19191c3010e052c1b091b68297052c70243538b4e5aea191d1c1064600048c74323a3820ca43188090846f10cc60b947b1749052e8e0814b046e18c42d391c2846f011c043863106a6470a11ac5e7015d052e8e08091000309241238001229902468de91c1010e463c0ac86b90d4e052459c4087812246a40438467238502460a59091012245b404391c3055217d423291b6829702448b682ad017f011ca234091810e470c7f982ad004e18bc0488243229a4704137805508ba11ac8d791b7212201a404680472c8600aa048cff30ad6453400091c0810f021c8488ff3238202440008e9b229902460439091055254e48b691c11fe610c431a82ad004e18bc1218247229a165c04891af0b9257a44b480bf10861eac9ef855f1d1a463c8a6919d04d60accb6f81f7072d02fe8c7914d1c66217416d814b07460014191831d096902468e08ff30862021c848862f2c2e213c9f4964f08e211cc0484087810e45348e08ff3005e0ab4317843101ba02fc8af80570b7601c43bb87810faa215c11b855f04920c1c34c918f02b2281a05fc0bf010f47047f9862f000203744d191af0b92))) (q (ReplayFast.packedGroup 6 0x66601681988a3f00b43634195805a0652228c02d08a1143601685ca89eb00b43e144c7805a240225ec02d185912de0168ace896b00b44fe4445805a1be220dc02d12711056016894287df00b420a43eb805a23821e9c02d0fa10f4601684c6879300b425a43bb805a12da1dcc02d0889061e016818681e300b40784085805a02120b1c16316350ede97f930323f60fb481a43b185b60bcc8bd434f85ea00021a3c677068e1a2c00f96811c310b662138d2e81eb1cbc07a42d790422f5a163c97520dd06ee2cb81ba858b07fc3e742c18d1254aa0efc7570cea00b434481df0d6d0aee20d898484a7066c05841d9abd250340684141881a1bfa032c1d923360194235908280cb094c8c981412322019412bc0470ba5094e0ec845d2335089634f800082830764233919a80cb07648cd845d08ce464c8c884cb09ae3f948ca80010b3201948a991990c6210c42dd84470baa0a1c42785f50282458a032c02d03b2466c233919108ba464c265919508d6420c26b80010b320054046804716be1bf409c8fe5003e0ab42b1824300ca458c89f876904de00cc2a4822517761ebc2fe97b883b70c04b468a3483b33f9400a81db210607642d3887d008e386c016843d0e221b6c05896430a8258d43098f5f1bde18dc09183b5143907660ed9083233246441e485950856095c1248247227e454c10385bb0632116c0ec91932ca217a414383a92baa54e4000919522c60aec31e825284af46048c88035233210ac0ed90832332116c8c985e90752575400091950d4218f4a058e9b1019076e0ed82570ad644fa12bc1db2332165c04d843101ba095c00082c122c609b40888d4111161eac1b0915327be18bc123855f0d424602160c2570002466421881db005e026c6a083e10bea18bc14a870e857b187caf4425783b6026c6a087070a05076e234919083af0cdc5ec41d1857a2ec4624839116b1012e025960c839307240e8921704f64d720e8c27704fa49120e4d0ab226a09e487f410d85da0b64177913a81d305f419b810516ae0f4a040c1cd166901fe99c846d26a9016e27a8d1d240500b601681d1021a013402d402d849200b426b805a805b0edc1dd802d01d201fc0e480811f7e09ec1378df32b723b120e4cda301023efc7dd8f8b0f564f7c12b85bb26c901fe07483b1005a07246cb803301023ed40eb807f2789075e1db83bb04f609bc6f395b91d7d01fe1d8805b09b2132c71382c500fd072601681c903ae357404081da84b71fbc6a841d781d200cc12b80570b760ec41dc807f17fe10cc34f85d710aa0d2c3bf876a83930ee41e88bff1c6d03a67348d6701d210c41e88df91cd2095c73a800b00fd03a66d78e751cd2095c0168d67010239bc01782c081030434648805a805b016c12b802d008e096c31780811b5e359c73a87151cd1020612d805b0096004408681d70e7e1cb40e4873b0c7203a43b88081058d03a6016805b008e012c31782d70e5a1cfc31c8e3901d10b5e12b8da91c4e358c38a800081d30ec402d8047005a095c10482d7069e0b9c07482230f561ecc9ef83eb0b76190c2188da31b1235c431f83cd0bc61e921f5c05b008e095c6f38d971efa3afc02b826d0d790ec62cb95ee869f095c6df8d731dc21c5400242d780261742163d52b00fe05545ff955084b7020412d42c5846a3e4a160c6310e29096e02d8047021a072410f8ddc84a31684119c2ff0d69076e2358d9c835f1d045738b1c821b04341e881d70392055408681db035e0edc1dc81d1069608cc1bc83a31c91076e568805a835f06bc10b810d07a2103412b822b03ae0edc0ed856501b23d94125825102a60de47978f291af618c44e042518772159400f834b04671cec3e641af842e04341e881af2c5a184c0a686750c9906be08683d1076e0ee415686490162590cb1a817d05ae0edc1bc83a31c163b3479480e905ce1902086c40d04ae0edc086943b035e08cc71c8db92c5a18bc6f382511b5e165c32188570f663e2c1358add1b910946119835300b508cea1d8564835f50ecb16943b04ae016c11585650b4e06bcb5d824a835f0434206805b287615943178249035e08760018502835f03740178257035e270422f8f7c835f117c72b410da87615946ae943b00fe365c040840d077238e46b8962d0c5e043442b87b30222359c12495a32b3e14346bb41118b2e09b41b6410d84ae190c2af85970d4e359c1248d7681031cb40e493f880b7016c6cb81af021a020402d8111043a359c6b1823308da3672119c1d703920eec2e38eb51ae2368c13684230a3d06be086809b0102016c08881d703920eecb1b8d671ae6168c6ce85c72b7e3ad46b886e11b4609b43eb410d8102016c08683d11ab9020602d8111049219446bb962d003e0edc1dc873b159a096c1d1405b80b61944040962d013650ea040c11100b61944b168249043a02040d78de71dc23c141e896b31c4e3eec0a182c6835f007c06c824904ae0ee41398699159a2e041f5405b843a00d412b83b91e6a1d6c040823300b604341e88de71be636fc21582e9058a37c4bbf8f191b89044608881af1c72094412b875b00b604341e88de71b9236e4135831884a3087412883d108d23572128c1af043a11a408641d1848a095a0d7c111043a095c1db83b91c720924328962d01b2007c0d781d11b2e35ec6bb8d710b2a) (q (ReplayFast.packedGroup 6 0x163c8748469043a4c422c7c04515f91596991932b09de43a4207c40f0442095c243940089df00bc2c884310d35121e21e843f08ae092c243932b08d643a42778766890f115c125843f087a5e441af8beb029b547c383814c833b121c7fd41918322067404245618082374a01fc03f007a55ea2aec1f7023255e2202c7510e96352a13ac275080a452c136916a8ab3128424f8a9a89ab110c25accb9091e298a221c4b514de29cc53d8a21030a110c1ca846b11a912d62478b7f19ce22cc6774479814e1bf40ca42cf859e31d416943d18726167c2528b2286cf0d9c42e439d896a06842b2435185fa452a18bc2f905f6000215cc4ed049503fe17a80fe84a30e745ea410190ba11e43c4406baf1a10f421f83d1000610f4bc6843f07a215740e386350ec20fac15485030da2135426f843d02025e3421f83d12dce15740e386350ec20fac15485030da21354b1a96630b8a07ec05881c5038609241d58561178a01ac67b840b0d2a0d2a035c43f09b201949d7862f087a103400d806b09ae132c18b86990572171c2ac825124d243fc90b8e2919324d6a128c351209e094490943518ace164c7fe8351241d15669ab926526a643e438a904c862f01943978559060e0c5c2a4858f26ae48449688d6b1c0d163e3c489d9193e1a7c465926887a35f1c08082af1b8e508c080836127de009c0ba875f1bb6366c62c83d10bd6380226ac0d109e607621d4c6131b8e1c340ba4353807227020a6c2ad029a184a128c14504a1094e355865880ab0d4c840805504a63a6c89e4253842e0d4c84082532306015443e91870b1e135c26a918880ab094c02a918286a73f8c8c580dd04a6460cbc8846b231a0d4c89e824b0752268c8c2835f08be461a1afc5c90b4e17a439f874106be57a21d4c253230611ac8c6862f08be0ea21a9c253230611ac1a9918c87530d848c3425387b219ac1d4916108d242041ec9575006e116c129861319ca461a1d4c46921021d5489e83a904de09ac8c68e8d23010ea63aa8469210216e47f18425227a116c8c385e91d1a0ea442e88368eab11a4840804508ce116c8c691870b522bf202ad18d0ad63f8c8c58631227a11ac840804700aa461412584ef08ba461a02ac055134609bc06c944722c1135626a80008cd7460c2dcc4672319135632e885d09a911ce21884728b1f117c746908089ab19748c586b92b750dce1b983aa89732d5c7b04059816223c41d5839b1f9e43ec87c862f097243fc32285930d3e43c42af804d10ae016484d87b321e600cc2b395fb00ca434c02582a90cd61d5225cc0b111e20eac1cd8fcf21f643e4317858f21e616e402c855f0baa1a642c8874f21f9016602c884f10aa4fa43bf84b909aa43da3a7d6352a4d163e05888f107560e6c7e7862f05521d3c39a87550b1e164430a90fc8eab43e43aa8307138a42cc12394c921be2ef43538b708eab57a441590b321be190c124834b10aa426c09f8cf48e9f3f3c87c862f0d320ae42af95e910aa42cc3bf880700ae170403284dd10fe43c226ac5c100ca135426990ff0c8a43c201dc03b006a01047e347418b4e0d8409183c88e7f0aa41b044ef808e023403485c904223a8c057851f10c2038c27782a711891cf618d95e9054e0aa435f8d190c251cee00c967486770cec666472d86562ac2328c56b0ca10c7e0cb80a9014e1bf41e9423d847a0c7a38cc0030bdd17de32091cf04fa4722225c44b0bed08ce2c982328b6f0bfc17b840d0016115c84c82472125159e34f803d05fe16dca8187af0ace212cb3d4711855a009c48a4087810e005a0ebc1d71569109e3888429084e41ca388d3810866416a20ec90b222a10747eb470f9fb23f1c13c8fce8e07051c48d45c380665dba228c7610a5e114207ac2ad004e0e8c07a8f1a895b0accaa28378869f0bcc1a743b983fe170a130c4ad0772008413080fa871b04141c680648bc7178c4e746ff931a262237cc4a311cd042e12582a90215098614b826086070e2c181451f81c2147a36fc2ad004e1e82256c2992e2d0c06bac8ce90a0a144466a4135826a211a0edc1db060212ac2568c048ad3015c2dd85688d9b140c21f46858e4a1d6478d466f9466007c55d44b7896e0ab401387db0c8e17a4058853d0b4a135c21f96810d121a1c34282ad004e1b349db44b78c8e1b7c3ae86af0776169415680270cde1e8425b46df8c8e16943ae86af07761852323c75d055a009c36f8e1b105a20e4c07858b122a60dc32346df98b218d415683c90d0a1a2405896430dbe60dc0578043173d1b7e058843f0a7a4eda1b3c3670a9101b65f98a3900da2b02363c0a10379087610e8360846b168411a414d829a386a35ec0cb0a3e294235bc9e31776181463f46b5a08211ac7e6464d86be0f22239c4730c9919de3988aeb27d91486007801911490dae1b58378896712cc290464dac9e016470b46418806424a14ec29d055d09d6202827504f644e230fd1bb211609ec8a342eb85d6187c000863f85ce001230fc2e91171185e2348467216d00b601696d084d300b41344377805a0dda2f1c02d13710d9e016836682bf00b40af4193805a064a0e5c02d0395175e01686de8ba700b46f045d1805a28720d1c02d0345172e016861684cf00b413345c7805a27ea22cc02d08b1168e01688a28acb00b44054559805a262a07dc02d01f5) (ReplayFast.packedGroup 6 0x143437b85cb0c6a07dcabc841b0e323d7a366c6f70a7a0b5a2e5c6f70a7a07dc0e681cf02de172c36646f780061bdc00f80588def0acc37ac3ab18e1143637a850d033d1bd6001801f023201620a5c14b26611bce2518aba8bcb1c2430a85e50d871c244ea874e8cf3177c242438383da0e0c72e459d8aa229ec68382ad0946342a2a8c4a51a0d143e2b985830bd235d21d6c6f9065d08c602b83ad046114165038765093606ba259c8af04f634a2208c46b21dd0fa62ce97c286fb1bec614811a85ef1544a8e42eb841a176a160c01f1599096600f82ad1295076e6508fd081d303a41608abd06fa2f82074c2eb0a76076c0be80e905ee28d2074c0e9181609645fe82c1157a142c33c82c1157a09645fe865d09c62f82074c1db02fa0b0455e9679146a0bc45dd82b301d22f82175cc0503b605f417541db97c20b040ed8abd06fb0cdc5dd41db83b606f2198c6c306f9076e0ed853d18090bae5f0825917fa0b0455e850505d6521a160cbe1058214ec606853d037a007c51a82f10a5e2e82160c01f1c26301212cc259157a007c51a82c1180a14f40de853b05ef14bc6068c0317c20bc40c242c187d2096612c81b505ee096629e81bd03c610446068be112f609645e4833103b630142878f610ff61fc40c294f708ca531212cc411181a06f45f08f610ff61fc409d825918160b042594259882230340de8be11ec21fec4208259067a3014297940d110a300a287c52f180512cea0684b3180510465dd853b180a2f8419b81dba93a076c5fe850507d32af400f8e1483b752742ab83e917de143c0ed8abc87d3155c17bc43d07ea1bea175cbe109762eea120c2411c7d0b7617582dd05ea0bda014c3e900510ee6a328db3077105467b088352989053e00f8151029e104236fc21518690e1e08c83868dbb14743dc46918af61a42366c6d105ad191eb358c590792191c85585a7055a009c42285e908be48e21a9d0ff0b5a49a4829921706a64d6a363d33b24c6411435dc5bb1131148600f80270a410b7e07f8609115e0b7c45846a384921c8203fc07f21f11a56aad891d021504761ba95450239156e2ad979a8cb7005432d45c389421a8a2b8c5710d29033600880cc899b1c2c34e43a78082170a0e5c1c3099900760e781ca8037006c00e4269838609a2011c023074d0ff600783fc8c1f0dd43074459928e1162355c02f0e291a6e07f8e46883b107448f46958afa315a2acc55918951a2e3af86ba8397070c0e542f785be0bdc89d42dd8002001416e82ea8cf313b4085433f867e481a335d4c9006d182645d80ff0c1242aa151c66b054519ce1788a3701462892335c2f1014628a232dc8910ce619e221bc0cb07ea52f4a5d84371d465dda32ac14500a919369f9882082870f2c4b7814304e9182e46590b28aa71c8c78d431d8b4e1bdc1e482a90006169cb31843d0b4e1bdcaf4831d1e3513260f08f1a8767022cb94424f8e1e0ecc13d827720a10336010808b0199020e3178553014217e44b08635189a07c40018c7b2c6a38c41c9874b0fea53dc14287c718e6085c141824d04820aa460a824f0992128462086d118b61b7440b9683038e0754069963d01060b24267804f0129132631785530dc212843668c5a895f0bdc17a914a81e71e5425780f2865f58c46468adb06722ce20f5c1f103d62c02079c0f3191e313c1978ce081e703cc2644405878652dc202460985be425a042c14f02a2021201dc03b1e8e3ffc017909c812b224c015809527d917ae2d5864f0dbd025604a80848b8f1a2c40843e187c210fa2e2c7510e9a2f8229cd7e70a7209ac13b90ca89872c5c3fe84c31aa916e64c994470d9d0c4e47486b90625167e0328cab05e60b748f4458f9952156c6ac92408ab709e42ad456580ca1bcc8df4551809205620edc01f03b508ce0a284330465002e219800a8a9f10cc2a845458f7a21fa294c65b1c1906ce00f802703661b42286c5a7284912a600f82ae890f387c45042f1813e1b1a16ac1750e0e1ae456682f082eb1c3400a86f502ea182c304864c82eb0834386870705aa05d429d8ddc85ab1c1c204407d804201f416a440f8c6a25a2106c6f50a8a1c04383840f05e217641068486887710ec5be4487803e2df41568aef0a7610ee25488da8843364416b440f8a8a007c178853b13521274473439d803e0ab421d42f180060bc438386b90a820e7420788f10162246453c84a71a11103e1ce85410e0e1ae4085800305e2007c29d8535084230dc2b6439d8e0e1ae4001870d0a8a05d20eece4501420772151c2a303790d7e36b83f316ed0bc629d840d05e25f8c265804d06c2092c62f841885e31034177c2d704db189438c42458166242420a423f8c261a2c286840884430bc41778000821740f4994810b265611ac874840f0ecd042e122925f0216088421f843d17d608441af4221821643a406e802f2ef2091492f824324060884942856309ee066c9918a2f08e627c498d8739127d088687480dd08d209b49888beb0e9228ba085c24524be088412192030b2e0e7470d8c0f0bd22bf4af086150c22003c29487590c6a08fc085439daaea4a141219203090e10fc035843d105a02c4023817d0a9e09ac981839d034e1cf402a92c50caa37f22a7c54f15da3842122c2450aca11749958e9b0aca11045f545658456092c99182210aca))))) (q (q (q (ReplayFast.packedGroup 6 0x27e04f81238316040c52a40038106000c21e408380760ab40138123031e1f6c31a800305ae020c0e7848503aa19e446041cf800618d409182d7090a0ab401d8027031e1f6c08585df14c1063e00182ad004e143c16b41238c6e000c9fc81c7281e063c1e78122831f000c0c7938c824718dc01d94291352063c08540bb83ca07c45b94083800618941058d98801f02e405d8c1e8007000c15e800f0246020c18e82ad2f1a10fc30a85030d221b4441684d91801003e7af803b0106003a091c0830076000c7af8123001f0344205800f0bf5048e15e80031ebe0ab403580272f1a10fc09185030da2073c5c8854281070af4156802707f6020c31a84f481070af41fa803b0c0e01ac18e82ad0e9e2a1437d8a6511d20e2c04142bd857a532401d835d007619ac15ec2bd007600dc1aec04d04950af601d82a9063a0ab401385c904860af4af48a93081e169c2d2819f099e24ac189431d863a0d8402682a9063a00ec1ae824a86c30aa418e803b006e0d76a64835d15250c7621f803b063a137a1aed82b0c4a13cc26382a9057a0f24af481bf06ba2ef4a2c42bd8b9200ec31a863705520af2171c6130a760d8448993ef055d09062a380d081071b6c37d8241010504362cf810d00aa0be417191e680b747d402d837f212e11a422f91eb06c247ba1bfc37f0db6525c309437f8076386c8f5861308b647bc106837e80b70ab4013803b07c647ac2d383e1212e21f425b940109ae011cb21806b0996016c2948a8487c70ab401d91e70b2a108c22d846923de425c2f4943509c21494746913b23e247a4075810d11c647ca1f0c3e1055a009c01d91e723ea278426c8707227621a400243e18a06117c8f743d18c5e34dcb3589bf14190f3e16b96790a7a14ec29784d4879b16841f44193869213640ac40498092007ca3780f703250eee156849f01d10ed618a89ce867b0ab466d801f055a351419e8b328713580c92243779652557469a4101875604021b4c7530b8a2f8a1b3c01f1571094e32c82530cd90d4e69b85eb2cd50cee2dd843311310cce106951e85fb0ce458e42e58e3e1a9c2c7429986760d92056c2ad0a3219c428980ac84cf1e8c903423385e60b6c8be421d8532099a104c20900020bec7ee420985f20bf4806420592b623320d1c3cb29a605244b74109885e042a07ac67b178a192c1b740f3932656e436740e79ffe09e482d40d781e62902069c73300c900fe01f9140812b3f9c173902a80c70a2ca204059820a0152020c6c9021500ee1b4862f049218dc31a8063087e00ec1ba870d29da067c43d83a302fa14f429b86c313a2010402c867f07123fe43898dbd08ee191400040598cd225fa020c5d3283d00ee06b805906d2018c21f83770552091c31a863704920ab43178f5f2c6a0f841c48095069612dc01d80d31256010407380f50f92008438d8109278503d649580f5034611a427341a38a0e3204084c2e51dc613e207ac079190e4f0a073cbb108a6039a069c36900c610fc1bb8095069612dc06b96351ebe0f8402c8249055a361c45493c908c6034c1bc82fb0a0e279ca5281fb0c55034e031843f06d20aa4a0b88ec808341147fe9053209e403c020846901ea3f3c3668064812b0d14183806306d2092406b96351ebe0f841c4805902fa10fc1bb82470c6a18dc317853d033e24ac04a8de30ada5544210876d097e30641dd85d70a1a1b34a1a84e700ca116c23b9048812b499482689c526a501661b480030566018c9e48063087e01641b44063848e0da431a863704920ab4013862f0b4e025405880d3081a082406b850309b24ebc1ef96631ebe048c21e84d70996068c035881706662e4423e8bc500c6070c4ec835306ce1bec2c980e7040a2ba4084420986d2000c04a83aa834701ac2a140f585fe232a069c0d306d2000c04a8059855a0162069c369012a034c00186f481cf426c30590fa81a70da400182b3012b025429e82d706d2087400180951c36169c15486350c6e0ab4013847f0da2505c06980cf022a3d7cb1a83e30246300407a85d10026078206bc00306d102561b48003081a05f42d3824706d218d431b8249055a009c31785f90a0613646db8f5f2c6a0facb3181230bba068c9d780d70a1e1b441fa951b0bda071c0ea8c01099614f41ba85e50aa611f434b83df0d32025407383b50412191c0008de5086a0514083878f27be1dd42af85af24e9082620682090466164c2af88531096199c31e872b08be422417f90a2841319843328233041237dc22f872b2006225c7f54233994a0bfc846845f2369082620682090466117c85a85b720f508ce93891cb0466455a104c2090b761aac4e183cf079a446a1dac1ef076a561ca7b8c73094a292a1daca53094a31ea06bc43d03460da47af85a7055a009c09196630c6e18d41f584d90a060aa429e83b5048e092426b84bd01ae0664aa28a650df60f442278205021238bc29c800b00c912f601084c91911068e1b486370b4e18d41f582ad105a011c0d1843d306e0ed20d8d1cd200e48ec0d8923e87c30da41568027097a549a1b4c5cb06d232d41f08e1f1225153e34f854e8de34f044a946cd8352053c49745cb996a0da46ee442192ae0d2a1b4c6db196a13b42d286f10d7e0da4210450d8a720814084854513d9106e3ab89a086ef1bdc0fb86350d9a106c29b83768837) (ReplayFast.packedGroup 6 0x2fc472e87f30f962ea405c862f00c201dc2cb820f06da1eac9ef85d50c8616d41494077800601dc90a418f855a07440c788f12135063e0e881e682c717d40b181d1038e063c0f3c1e7041f01842cb813d0c5e091c7e790b303e700cc0c241e7855a23c20e3c1d1027a020c15688f121bd063e00181791b01061661a89c5027e5b1a0b1c53d000615042fa813d05ae1b44b718c010e6a1364155867e804b05441568a2f0e9604f404180030a9a1fec42080253062058a012cab517e200945f64163891e2f9a0abc00330620ab429f8a7b091e33ba0a9c55114f502ee0f980bb0a7a32fa0a8c00302a660c40a84153855a063a0a8c2ad096904f600183d0826f039409b875d0a7a0ce209bc0e500060ab409b8a79094a123c682983119d904de29e81ed1c621fec420802501ca020c07ec88f0a6e33ea072c13d026e342c0a8801f161e330407281f9043e065c07e839317dd054609e8ddc826f15045c2813d1a0604dc67e8bef0146058c660413d827a330429e8b85026e33f40a0c1e7030a05441ca846529ed04f629d8d0a826f14bc09b84a51a0504de66081370a6a342a09bca7718ba007c58780e502de0e3c29980fd83f2007c58789bf1a060b5c10f9487005a02a4053832281cb2e1407280fd1a0622dc62e40fd81ca1b8429789fe81cb2e1405180e8810309e413b910a802702041078013008a038407182a70452055c2ba80fd01ca04dcad7879e826f168c053813881cb004c0228081035a038c00f824480270924009820101020fac00f82ad0ad604dc577843f0875004e072824901925124040801307d615ac09b854105820e843ab86d3087e007c1f78d8716f9016600f82ad04be046c061805902c102061248243002604f4b59840907d60384107804508f2007c1568ad1074202041e986fd011a2e9c19784a30a76239a09ec3eb02a604f40e380c9048615ac0a0813682a71c2c009413d93e6004c1f5801f055a15ac20483ad026d004e1399777027a09241f5801f02a615ac12181c70192032c2108013044e0504566827111be0c96a368f1a84e309c42294141aeee007cae78325074a1a4c4a08141087226a2229c6b91599108606580c70ad64f6c2b98455220509ce107804501c209cc07080452d6604f4124801f041e0eac153847902ae2b344d28f1a827b09242b5813c826f090c09b836ba62a438481b925d09de4c4a139d3db0756054c2ba8479287904f61f580d9048604f498a932f24c220fc820413d855a5f8c09e41af803e0ab43b2882b0842124cbf081ae841b090c1ec819f041909c626683a52ea1083612483d92eee007c10683a508fd08fe00f96791351083600f848516f904de1ec97f4809309241ec80490db6083409b97f4841b0f643dc4137854e090c024840d0db604dc10683d908ce3f6413884532045083606c80350c2e09cc1f88699060e0b0209bc3d9144d0126121824907b201249e481370b2a0834513801f07b24f244d4823f16f9083681a90df1dc6496a024c249298e012425b820d2d16500a106c20d0f6d012625e804903a20f642128423139a41ca024d4c72eee500c2a0804906d512f615383d908a512de156819b0b5251dc4bc448587b210fa23fc43f135108de1c880a3050900be2c8802f046d11f615680e906d211f404d819f003e2f64bc88ab5063e06f40c68bb088fb0ccc21f819f003e26a4bfa44538bea440a19ec49d067910d6b5985d88843007c156858713510fc6be59648847f0ab411f43e984f6179a171d0f908d64d520bcc4d709b2485c03092111ffa0194189800b048e472203bc46b2135018603b8179089e01849ac82e327924cec21a92132d4a0194436842080ef05e4227806126b20b8c99d846921f5018603083e907e201da227c00326b20fa40bc800326b2110e28e825700ed10d62b583e926b216a4001933b08b618442f4934a8843371c9ad43f184ae05e609b904f07e205349ac84cb09ae4d449ad859908420194276930511d205e2210c4d9026d103e0a283ff89b201921fdc14500c90fc609b82ad0a3a27649ac83ff0076083209bc13707d700ec1994137a676119c9ac40ab80060b8a030c46b21f500762ad808b24260fac02186cd260a0b6c17a92d326b61f6400e93d3026e0f4ca4280ab0a82527c03085c70e690fae909806505fe4d6c26b83e988ce4cea1f1cc7b18d2126452943e1879e448408543cf80060f521e4c10b12de44821bfd1f521b609ec97c4361a11a09ec8df426186b2506c1ac826086bb000c69b433980061932162c4fd05890c7600193f2858b042c4b78ab8857b5b9c2a1420b816e1b420f2c433028a30d20e7c5132b4d048e001861280fb20ac11c83291352529ca4787370d1e01f41628b6e813f020c4d4801f013e155c1f88a628107073c041809f0245073e156809f14c5020eb738083055a027c0e798310969073e04f82ad137a298a0c7ca630247129465f409f91fe007c04f8123166e3412091c8ff003e027c19c8526813f26a429d882b0652007c29e839b02460ce453c8d0d170e3d843fd879d013d048e3c4882b0a761d4429e801f024629ec51083951ec2079c3fa884d039e063c53b85fd0dda15dc38b86a12ef5073e29e801f0a5e110a091c53d0246129c2478b8516fe063e0419830824714f41cd81f10ea214f400f832907861fec3ce88f10245)) (q (ReplayFast.packedGroup 6 0x1b6c00b8013022200441538049003e0f7403a8137130a17d41e44017af2202b400880210c1a07e415397770db6012400f82ad01b2005c09b97f5130a17d426c84d712ee03a428a81bd094611345ef866f0a860e3417593f10511005ebc880ad0022008430681f9018e046c1868571002d02b636d81270276046c0248ac5015a037a08dc0490df60ab408d837d014602b486f413b824e0a9c36d80cb14a254a409d9791019615c436d80490a5619dc00b86270895005e00b86b882770a9c065952914a2531c02482ad026e25dc4c280e906d206f457584a306e22f7c5e98bcf1b965e7a09bc0490105049e08086db0026044452882a7019654a4024801f086e020c1e44111854e012412f82bb0df5040621f84d70d71037e26c97f481930d9419b8298818304146cf8054817f052c90440ad803e0ab40b080c3066e332a041c01f055a0eb2031d1fd05fe4c5a024c08300c6013404180bf2fc227cc06480492fc6361c24a868b035d012603180bf0026090cbf08083055a039405683332f4201241b540bf817e5f8c04182ad01ca018c00983332776030429f892a818301141cd8b670da61ca4a1340bf833e02b611f8083887e15ac031c24b04220a9c04180632bd259e4056853b063e136426b8100815b092c0418201054e067c07080632bd201a4108801f087e60ac2c281bf1352120c35e89f7027603ec1e9833308fa13044d3835b0a6205ea031c083066614ec1009569087a14bc03180bf132e02b49c640bf803e0ab406c89a90a324c7c8209207264a4cbc0198472810759e4199824b2fc20a9c00f8083017e10f44d4841d07760fa44cb4083a96a1c9c199824b13e65f841538083017f60ac0ec80ab899610fa041c10b2eee007c21e84fd058a0d9c9ea82a108ea1c7a03ac3f509850146488823304cd003e00780e4802b01448288083002a15ac7fe4051802a3ff4028803b206a3a6c2b5820d208901460559045000600547fe845b06f617a4824403d829a02aa00ac0151f9e014403a80c1007a414423282a90bea412200ac05100ea005405f403d802a0184028807501824144318821701d202fc127401580c2014403a80c120a218c415680e900c203048288631042e093c07080e3002a091c80782b90d9a178c0329029007a0b9c63888ca802b038c0458047003e0ab410b8015206a0a9c12596572b7215ec462817106c608f457740c1833602aa041c467208901460288075a08a01d4233905080eb00ec81a846908b63f3c82480df06661382028c05120a201c601d83330155014610b89ad00c2132c26b904b20a618f42df903520a6018401d905108ce41148268c710ace0ffa01cc46b0222103404d859720a2037403a809b042e0444038878110ae1ddc3ea872100a2414406e840d05c6049c01c82e509ee020c15740398136085c01c824708060304b2882870951049e04d811105c6414410b80710f02215c02880dd081a00e4093869905ca091c20196c707e1049e10b8721081a125c0418403052a0aba028c12700e251ec02841278136044482880dd081a165c03ad695081e0b8a028c1110136085c00f905101ba103401c8075048e100c24b805107e101d604d87210496158c22f934c80e3026c088905101ba103401c807500e2015c2018247260e052417141118db602aa06fc061042e0194194904d06260b6426b9044810718bc2af844e80f74cc417492c8806322bc259839e804b00c40f2400f8ca20aa4007807b010600940ab82ef0b39009609f81510c5e04dc0124083824e0dd429e81510ea20ab409e808302221fec3c587f710de18bc19c875902a6058c0f881671842316c5f680b90cc6028430280df050a062410d82190e2e1aa461a8e7c82cf054c252816394ea2914331969b0d19049e156813d14f214f42528d0480f7003c1d580778eb214ec19c400f831e01dc09e8083000618bc030807b001e13043668247132a019437f8031030a02de2cb80b68183000c317880f138202de2c89214801f0ab409e8151010604443fa87c70fe61f2c03d806100ee026c12685f52cae56e42ee80c1050609fc2c8800f1476541c537820b02a20ab4001813d010604443f987cb1476541c537983114ea07d43fa87c704fe291410c8a79115a081c03082830b221fec3ce87f70fc21f74317828d052216ec321871d109e21543d387930cbe57442888a0b0686059c52b8a73024e0adc42481070605003e12682ad027a054404181110fe61f2c3fd878b00c2026c31781f1001e02e406f81f30519003eb2b81b70136058c05b89f7001d058e0a8813d18461d44609800300c2020c3178a492bea17bc1238735184a198c93440c180ee595c0db824d055a04f40a8808302221fcc3e5800300c218bc8fd824b206a165c019822b0182308c60985ef0e6a51c461240c1851a0a3c05c80c10b6a58aa088ca7d077a07c453c407b80ee026c09e815101060ab45178bf1175207c43a88e5d01721fcc52487cb00f6000c030862f022248540bc8467241504462cb8f8b0d761eac14993df0b6a175203dc003055a4c1c22e84672602095c97f4077827a054404180030c5e058c3908bb117e201dc0c7806121be47ec983927f0072044403d85e10f5215fc3df8663066209720c7c92b0a82074203bc18f00ee1504495407782a20ab400181630e4228bc0f8813d0106) (q (ReplayFast.packedGroup 6 0x44c12e831d0ec2000c6c5897707c10456312801b022904de312801b306e045409b41138c4a006c18e875902320af4089844d0365097618e87591e3d076e12e81db08d6416a12ec46903b509660f88068807f15841d3803e84af0b848b9424581ca170c24680b2801b0034501423f801a369a11ec00d088501f600683e28027004c03e423b801a2fe206bc00d01ad08de0068a8284670034282422d801a19ca114c00d0765089e00685b8843f00341af421b801a095a0eec00d03b908460068a2c841f0034151420d801a121a103c00d0751080e009849080db00340364201801a31820fcc00d0539023e006808e83eb003470c41f3801a5a920f7c00d0aa907b6006823a83d300340f441e780260f5a0f1c00d2d4d077e0068e1e83a700340f74115802604520e3c00d1c2106fe0068a1a8373003458c41b7801a29820d7c00d1bb9066e0098d54831f00346b2418d801a23f20c4c00d0ab106160098412830700344b6417f801a258a0bdc00d0b1505ce006898282e3003451e416f801a244a0b4c0130da9059e0068a6482c700343624161801a20b208bc013022d055e006944682a700341f94151802605ca0a6c01310ed052e0098860827b0034502413b801a546209cc00d1d1104de00694d48227004c0894135801a2a12099c00d290904b600986e2815f003405740b1801a02c2093c00d055d047e0068202823700345094111801a2912086c00d149900ae009802a8203003451c40fd801a28da07dc00d14bd03c6009858c81c7003451f40e1801a2a1a06fc00d146103660068a808197003450b40c7801a2a5205ec00d14c502ce0068a6e815b003453a40a9801a2a2a053c00d148d028e0068a588137003453c4089801a2842043c00d1539020e0068a0080eb00345124069801a288a02fc00d144101760068a9880b300345044049801a299a022c00d14d501060068a96805300345364027801a2a3a00bc00d141d004e013800d8026005c006401f85660052009c43f033e0ab400980e4802f135c2764013802e14bc0094017802e01040228029001a0ca400f848d160e339c0f6888f17cd01162468cee8083005c15680450a320102022c013002e59e400697e105160f9404d80290ea60ca400f89c716263404686838319f2100428f8b89057e27e2020c00d0052005c19484ed0cba24ac016c6cb2d3900a600b8013003e2bdc662848d0bfa32e4bf0809b0a7a2dcc0f19679198614bc1cd8340802f14ec009c2d714fe004c52884a3001a0ca400f973b197e5e4c3fd879d1706017c62d4013855a5edc04d82ad094624a4bc58753002e004c054805d031a316a00bc0cb055a0064044808d014e60dc5bd8481025a1cc4a6e4013801a5e2c194892902fe1fcc3f384a3055a2dec05980170272004a00bc0cb03f20f4c0e9816f02d20a2cbb9863b14b5004e2518cf3055a2dec300800d2f160ca4494817f0fee1f843f980cb039a1bf464a868318f20ac4009954127de17c436c870480271d4c1d7809b13ee308430e87c5026a02f4658400d803e0ab4024800d05ae06d4bc397b70196004c0fc8a510152029c153809b2a52005c251849f0c023084ad087c51962074ca8686fd1a0e2de407e401780920034007801700520cf40854029802e0034007804905ae004c52880a701520ab400f8029005a53242e38040805b005c006800f00920b5c0098a51014e02a415697b7003e0a2c0b7802d0dfa010640a810a8053012400682d70026294415697b7003e147c3448e850802205420c4017855a007c024800d001e127459982d70026294405380a92f6e09642848d310a3e1a2420096ec80270ab4024800d2f0e06d400f8017001e004c24e825917362ccc1c880a30a1234c40ef8123289a351c38184b8802f007c024973b055a0034bc381b50946127c300875317b62e0c1e1823701461fec3f982170f3a1f2c1538c21049608ac37381b909fe060a009c10b055a007c024800d001e12745999787066e08b2006c2ad0db6005c0208013008a003402c872901660234c1b8731284e01a45ae856b005101a603480170082011402c87290026003405998370e62509c36d804909462f3c6ab4069802e010402280590e52004c00680b3306e1cc4a1382a7003e0124b9d843d07ea085c03a809b055a44841808b2512aa180425187530f8a08dc5b54059887a00341fa83f92f22032c2b8801700820114009807501361b6c024801f055a07e40538aab10c20a9c4628bf701e203ec4fb879900b201540858b6906022c944aa860109461f143818af480b301241ce400d808201d400b979100920ab4006825f00b2090c0348087021501a605380ac808310f406383f50196005c03480ef00ea5e4436d8049003e0a9c12589f72bd2038c21f80471d46263c1ee8415023e36444a6808906361cc43788523074204340418040818f01a402cc017111201d4024801f2e060162034c069087902b61fe851e810f012400f82ad0186144428596a12ead01a60fc82a7002e029c0549791049603842e4806910c2231203ac017087a01d40fc80a9014e0a9c22b824b01c257a4099863a80eb005cbc886db00920ab444480ef00ea004c022802b011a15ac014837d086a047a03ac017087a5e4436d824b0b9210fc0238ea32d46021c35c401782021b6c024801701065fd200bd791015a) (ReplayFast.packedGroup 6 0x2a436e913108be4e7c9fa811508a21bea094c0e505650496804827b1fad0486317800f024208f40cf4121800641cc317800f085e4e9208ac0030ca2084a089d313265e11b4875411185fe0152087c04702ad0436086903700e2410422e86b5043640ea086c10d00824102086c3d908ce40da083c69f1d2654dc28d4105820a13640cf41058a76225426c81030d9a14f4082853b0735041601d8a26820714f408783b9008214ec26c819f10560e6cbfa813b16d90406269815881fb064c21f400ba14e42ac83c8fc70016424a07dc4290dd1039633a80e500761b02072c6750836009c08780e481f313dc09340a3839a028a078c81f00e503be1028c3081d700ec35140e580760b52071c0032cd502ee0f880ba81b304640a740cf8006196a02dc05b23ed031e0018638818b000cc1840c1800654ea054c0031375028e0e582688123000c048409780060e5a043c57d13ad01d60a986d704b2087a024c237048901163a686328083010400181268083011401d804900e2092c27b8239033e0102034c06f02b1010601d824b0456008435c8041000603944158069277a4efc16e819d00de367c0f480dd0c1101bea3281190f3d01a635c882b0f1231240888c3303e25e4c3fb87e12abe2b4ca3281590232183c3cf88e8809300ec17b803b00910106020806905a6000c35f406981ee00ec0ac804985aa048a022c06b004d0106091803b02e900de48c8b8b1275009e0018021007606bc35c82068043000c6e3401d821a000c00e8089004e010401b80450c0a00843ae804900d21d2ca9a80ad0fee1f843288345301e028c64e80a918f21424158825b02060f9a034c01d011200dc0138045004234940548125000e03643ae810d008201240e995350fee1fcc3f087cb0d66316455f867d01460aa4187812901c60ac407d9507049a16f2010c0410c0a04341cc8003018e198c9ae83a302760124124834b00620d6401040458ca2000c022896f021a009c020801d01120124a9a87f30f96092c126822b052a158c07180c5051a082c06c4045821a000c01b8045003a022406081ad00d1011642e84c10e3e06a40994037804e00740228088804f0074044810d0a8201a40828036803b00742a0810d003a01241c5806902a60ef43fd879d0a6a52040134037809204341c5806902a60ef43fd879d047e062a00ec10d00820e6400e804907560dcc3a583bf018e1fd4331806e803b01d4086804107320074063875d068e028c024874b077e1fdc3f083493052064c0548311006d007603a810d00820e64001862f0cc61d149ae93090c0601241df87f710de092490b81c9043209bc366929500ca0d0c123801d014649a400a81e506ad01d60868041073201243a583bf0fea213432e810d00820e64302857680e705e4905406f909a14dc61c8026808b0104302810d00820e6432e80490d9654d2010c089018e091c2718c190151006e1bc83a300c900460ca80ee800f09b41e780210022001c0ac4009800618bc1e582130dbe094a003c3290006189431c87432a76001c01096e70022362ca68843f087a1b44124821b07ca0d0c15485f529a6006c9ff838702420dd478d8bc300120ac4340830f0fc61f7c41387f329b60efc5ee401b875603c40fe4007887e008400894d1136e1b440ac94690006362c312801b04920f7c1ee86392a76001c03983ab06e22f140308021002205640018d8b29a254ec312801b0da209240039469136e0f7c1ee863900e60eac1b88bc502f25b9c10d87210012103409f8045275e01bc87e869f20aa0d0c7e797370b5a3a7c8694073812e51d4b2a8cad005604b416684c502ca03e2037c00304360924317806f01ba135c116846b042a1a7c407824724ed01be03783ab049d01be0de818107560052022c249000618bc037804505e24ebc3cd82470225011626b80010d3e01d41168251008a12e4043406f8a3a46fa003c21b02b25b9c09f80030c5e10340be85370996135cb2a8247019e0774037800704ea002434f86631fde0374080400981fa1294603400780de4ebc17f80070d3e157c42a87930efe041c00480eb00e64012003d3af0426001c2bc406fa75e00c4000806f000e41d2037c06f08d641da037c0dd00dd033e9d780030c5e10343cd8113019e3f6c89981e52171044e7e2907b186a4232067c0cf0426429c4359124819f103434f85670f1216dc7e34021887e000c32880cf07aa60c431285ef1b16092c154822b0226042c0108b15094a05fa010c6250006362c2f7983107aa033c1548651049608ac08980210709044e0e9830102c60ddc89089551c620e4c30287f30f9621e438b94f8819f000cc1881d30c4a18e43a183d50bde362c00d8329087e10f41ec83e507ee033c180816306ee44841ef83dd078a129444780a10c0a1fdc3fd882510262cac0a88169088211ba067c003087e362c12483d5306218940088021019e1b3c14480f189ae13aa067c6250036000c2f789bb087e091c6c5834b055210f41fb86390746033c16482cb07be00ac18683dd01e1033e3128685064e17d44ac4021b06e0582008c011026e097418e87590ec2000c01084d9144d008671d8172802304dc089825d063a1d8439280031b16189408a80110042033c0cd86d107ea555c04b81b70226097418e87590ec2000c6c581b30d4644841bc82e28367)))) (q (q (ReplayFast.packedGroup 6 0xc10640db800612a206cc0030401034600181f8819f000c35b40c9800606d2024c0030091031e00181f4818b000c0f740c3800607b2060c00303bd02fe00181c68173000c0df40b7800606ba055c003031902a600180c2814b000c0c440a3800605ba050c00315dd025e0018a688123000c09c408f8006049a045c0030235021e0018b3280bb000c02e407d80062cb203bc003160101d60018b3a80cf000cb2a81df2f62078a01cc4bb17c5009626d8158803b0d3c25792448037040c0ac401986ea04a2008c10d0866042a006c9950866264a004c24f08661b3a003c0812139000e3288075001214f41d58651002210fc004853d01621d849fc81c32dce10f400e800700ea030400c8371178a19440bc80030552045439084cb063200340ec84d911ad00660048761018e4fe40e28651002210f421f80a91b2600645e8809080131944008843f003a01d4054800900361574a3583ab004a08a4159813f081a194408a80030c5e02dc0bc8033007230d485982470201009632880750022002400d855d075602c4003865100061c8437d401b801204fc3288011087a10fc00e800700ea03040548115000603442748f6f004a006c03393ff070e04c4095808680cf103415983ab016e05e4075803906aa42ca00dc025001219440088007087a034427480a91ede10fc03a80c100060aa408a80d9016253440be81f70276135c0af9545095a1bec10a889d0a92006c6fe8178804b19440088007087a0344004843f0552098c04780250452022c0238202804b00240548f6f0ca201d41548025070e26ba012c6510022001c00182a9087a023c00484e9069204fc21f801d081a01d408a862f03960eac04293ff275e135c09882150b66259461a813501ba42e420f90b518d641ea004c651002210f421f801d000e103403a80a900060aa408a862f0142091c004802504c601f403b80a3025a025c0dc806708162fa41a58215060e271485a846b24e5019e033854a812f0d7404b80191b25028e06080a900061b3c0dc875d06a6028c1b7407d821e10fa012c07d004a02c203ec00901421944008843f000e01d4001807729a603ac0dc80c100060d4c78d4077800e1bea012c0090ca2004421e843f000e0aa402380c1000605ec37d813b012e052c1b881b901e5002605082470ca2004421f801d000e01d408a80030c5e1bec03b807d001204ec02381a9044e1bfc26b80d3042a0092004c65100ea01f41238011087e0074206800329a603ac0d593af04ea051426b800880fb0eac05880ea80ef194400880a9014a13ec0e6843f00ea030415485f50a5a043c2a1817d0ca2004400386fb0152029427d80a103a601dc21f807d09b22a8a03ec0a9055209341948651002210f421f8375025a0ef43f987f50f961f1c14080ab09ba038c03e40ab8ca24ebc123801d0022103408a80030c5e165c05580dd08d6203c8ae81c124ad02ae08a85970ca24ebc1238011087a0074206862f00fa1a641ae855f0c32215c3d98843014e111c40780db0521029e85782e720f5029632880ab002102863288011087a10fc00382a90496076426880a1021602a4b408651022a000c37d81350d3e1a54208810f017d028632880a92d02004400380c880fb194400880070552090437784e880ef00440038166803b01dc0528011000e01d4001801d002a093c11d8211071e2a3200ec077014a0044003807500060aa41ba83a30df6059c1e585f506b202e403e8003000e1bec1e5824d055210f412084e90652029c00e8c27091e0284a66874b1a45029e24584a5295e528c07082e90fea1814496407d80060aa400386fb079609340b8837500fa1d2c21e824109d20ca41df87f30f96541c63184a5014d02e6818902d08ca3f2a03bc077021e02940088007000604ec4ca86fa814b01d4049c53d003f0eac00f4077887e004603b8011018a0454317800f086210b400182c7030501de008862f001e1894c1b80c5022a10c4211800303060584073813b27910046008876105ad0046317800f018e024c31181150c5e003c20b8431000601dc6ca8995014a101cb928067002102964c3899680ef188408a862f001e105c2188003014a265c1f48fd280eb01d403b40a58c46000c203873b0795024e250848901bd01d63ac831d026e1c64388840d0e3218643ac831d0152061c00182a9022a18bc052813f2dce05c40b381350ea2033c126949f2cea15040498075087e135c448821506ea09841e187f30f960a3ca838291045616ec05c84e9014e25940428ff8819f192408a80030e421c2c018869f29a502962a08759063a02a40c387190c92030400182a9019e0dd40ad80a50e424fec2f588de819f1c6406781330e3218643ac831d0c92000c15484e9045604f429d81b702e239f40b3413d827a25bc21e96ad048104ce00181150e16085420687190c92091c1a5830702665ab455b843c8267000c3178132826f14ec37d413384a627141e540c9827a239c24c80c906ca0bf457c412185da043208ac137022a02c40998120826f045409d80610ca2000c09b804702ae26ac2e64137822a04ec0308651000604dc9c08279244104de08a8651000602c40d4813b024215940308007081a04dc92082f9187504de0308651000626ac13c93f509e104ce003853d0df504b6b6e81872d61045609080070006) (q (ReplayFast.packedGroup 6 0x2ac0318217007e02d412380d30d76023404d808f028a0a1c08440c38126030a069d26f05fe4552061c017015602d410b803f00c6091c06982ff018649ba069c0ab048e02d40319155042e00fc061c05701f206ea031cfe705fe417200bc217002e0d3c0208055003a0bfc0618062814b029455a40178082005c0ed80fb1875005e0ac801701a6016200bc217007e057411187b10f2605640868fd11fce415c0a38859002d034ea2897aa81a30bfc31f4005800a1a7c96f40cf912a032205dc2170175033696f90d5066a494a065c53d016d030e23690ee8183085c2c4404385da010a05ec2170762326a059c0b300c902ee05d82f908f502ee12b806481670b9c928406b879600c4a6982130d3e01aa057c0110392093c32086cf0f36163c34f8024815b264c4ca814501a502a621e80d907ea028a052c1490ca9027e1e693c48127002404740918d3a03d2044c4d718e202240ac80ab049213ac18b842d175902262068105012101f618b8ad480bf41dc7f882ff20150136b888ab2808b042493440238ad6003e21f8009801215ac0cf800e8013003c004802300820b1c218897c806f024c8f940238012003c011842f00f9008e216800e801b1c2cb5840098276003c0cf800f001a55fc0208089001201342c7400980820134004400d801e01040118249001a00242c7400d801e31c40078041006e01740238037004609240078041116a09ac0ab800d256900de0118249001e09e4454804702ae010400689aa8047003c079802311d2010434a827d006e07cc11080aa805b01048be913b04f641fa009c0410b02490a007c013094e003a009c0a900461a64009800f002202f405780ad0a7602941c98a7d0fea1fe43e3885b013e00b4022861b0166035429e824d1a2a017a016c53b014a003c34f802c813f008c00780bd072629f43fa884d0fee21bc0208011021649cc04f830b0492173c5b08762815f155c05b40a9820214ec05b409f8e9a0efc3fb886f0e8e1ab2009c09f002500a60208011049e4ebc08484030bed008e011853b112a00a204dc04126fa352490f409380824bd413d90d8811b010484291a704f64502045cdcd0d36373a011c0910045022602088ef279209f402ec427126100a602e80e5004631c4055801907160e6429e802881030334057400780820204003827d244500a601484ab19bd021e008811a810710ac2198d5e80fb0104092907280f7010403990f104f64cf202ec02300f6128402e407b893e008e05b853b004614f41cd40238022008c12580b70a7604040208077002a018493380250b2a15ac99e4077915602da011c0b70a76024c011809b016e14ec0528101001e330c05d839301ce126c3fa8ced0f8e030412680dd0505008e05b853b0492023c143892b112a008a035c0410022084c012825280d303fc03d40498022092a021c2f300c9007600e920702224cc2012c08f050e16ecb604023808200440728061002a040490a9267092e1ed4b2840219d2e1ddc3c087d510ae59245f283070612535c0024011809214ec091802100d2091c12180490a76155c00880250e420f2c035840d011e0a6c109802329a6068c08382b503ce091c034865d0d72023c1218011004a4fbc021406b8022090c03b80690cba091c02482130d421ae4a6981a313d62c441dc882a80d30044121824700420104034806b0486004401080410e4201dc04780490a76155c063801306e62df2034c06900f901ae0088243004201040478025081a220c3164069809200840358243002236140184007800e43c2024c02501464fbc0474021852a023a008c0110042090c123800300220124123806928da1eb412180c501063c6a034c0ab0022090c0438049048e009406380c5010601a46cf8acd00a217cc23085008093091c0438011004a023c0618021009202c408b853d27de069416b4049811e0a5412180250982265402493ef015205244c94049811e0a5412184c1018e021c01293ef01d6145c0d28048810f135c008c243048e004403a808f052a021c01e84c1132a264c0a480b102320162043c247048600440478295018e1ae402086eb098226544c98429087e20aa008c2470486023c14a80b1034e01040ac805909ca03bc13788d3266201544b3810b0022159a041c70b018e0eac0d089ce8087031c0758076804b090c04180410ac6009405880770086023c11c83ab0a7619d406b40258086090c12380830082158c0d681ab0286009402c4043848601042b189950e42023405780b10436010c0be8d270dd6034c23b89928107090c1238083011a02bc021813b00e9020e2b1804100ee0ca406380d101061c8405582df15e2194c35c8acd023211141d540838082158c03b832900fb050c0ac805880ef091c4b7407590ba02aa02cc01700b201d4252808680eb0164074853b00ea181400b80e300ee0e4ca7b852f00f9016625380178116022429d80cb019e005c093808302820162067c52f019d049e045853d0111033e045808989460222055c041019e14f405540cf815614ec15983ab019e083c05890fc82373a5c1254115a7a648c42cd4109aca2015c491410383aa0ed205ac0b52349040605285ff001d03e6143808e81e704240864003800603e206bc00301ad03ae001823281d3000c07440e780061012071c00303d50386001818e81bf) (ReplayFast.packedGroup 6 0x425c85396032149001600280ab000e004c00b80ab000a004c00e8041001e001c10b808f00620094125808709ee031c016878d022500c60038d9f096201ba00ec0070179004e007800501560074020801302420052009c013042e092c008803105c20b6c1db4031842e092c003803105da4b3423392d48063004400383ed2579007610b8005001e02ac003801d0082023c27b806f1b3e136c012402d8f5a0c92012c007042e1824034846d0115007610b8005049602ac003801101d2085c020863100a1005e03082ed05c24b1a009c00702160bb416d92d0801f136400280070156085c26b82dc800b091c0558017000a009400986cd001d004e0558007042e004c36687ea802700ec10b8d270156004c36680330156001c10b80bb006200745aa402582760012009c007279210ac21982e125b9001600b8005048e136c009401d811e0a1c2b48025039e0422009c03b0156001c009801d006e11b40164037800e0252009c03b042e349c0558007002600dc021804b008a0dfc17383608097001c053827b1aa5011604782871e8e085c08480250ad205140e7808c808702ac01b8f470076085c6938007278a1ec43bf804300ae0cec2e08c6f158d010e7a393c50f62201c0038ba32b1e302201bc007085210cc56340138156001c10b91b90106004a018c00700620be404e4031800e02ca016cfc505ce3f2a00ec0072cfd004e01d80ab000e085c009861f05ce00da00bc4d70009004e0558007042e46e435d9254801f001c00a82f905c23f82002c0050d9a02ac003813b0f0d00160078005087e024a002c00f048e004c0cf8d1f0156001c06182e9000a0332009c03b0156001c10b8e4319265d14236968500ba1aec939400f8156091c007803b079a001c06882170d9a3fe46de80010cd237a4174869f004a4542007c24709b202ac00380d1042e3fe46de800105d245440168de90d75001e00384d7042e005c007824b018e085c03a8007002602ac6bc8e250b06195c224954506e25194025400f802e004c12386cd0156085c18b84eb002a0184032800f02d600cc17f926901f2042200bc13b0027001c26b8013000e007412384d9007602ac10b831700ca01e4275801500c235b417f816b04f61aec9344013800e13640478287003a091c01d83cd0156085c03b840d002e0c1c018857900860bfc00993a708e249d2021d08d22b60d84118836c80630074123808f050e01dc00b8315060e00ec10b8045008601540184043842e4ebc01d80ab013e1ea43ea8042808b0074123808f050e01dc00b8315081a00ec1e680ab042e01140358055ad5a0a5c0cc404585fe085c9d7803b013e1ea43ea80550d3e011202acfed2ca2456200bc40d042e4ebc01d83cd0156507c038806b01d2027c3d487b10f7e1dfc00b806305fe42348df8e9522d1005e10b93af007610341e6806b013e1ea43ea80ab002e18c410b805f2ca249da00bc7ab27be1ea43ea87bf007602ac10b82ff00aa005c74a8df72ca241ea038c35905a1018e0008217274e15e44539274808b103410b93af013e1eac9ef82ff008a36c402ac2ff042e017c8ae854f2375005e8a791670676005a022d08d08d646fa021c04308d6085c6fb96492171010e10b805f2c9249da00ec007015601c426c8217003a0d3c02a82ff082100f601e80471122020200bd0251fbe08d480e400f87f60052004c53b0191001e0478287002e010c01d8247001e018c004840d000e193c9e99751287a01ec1a586b10d5e0874022407b842e04fc9ff88890052163a022c2170dd61bfc05688291329001e05582190076085c00386cd062e13ac00a806500c20bfc0a28044800f085c003858f049e100c6d280ae80c7003c0558043048e005c04d80630c9e4f4c57281ff0192103468f86c705f202d2031c09b001e02ac10b80430076349c123808f002e01ec3668c8115e204647a3834d0b06195c9e2952d010a0d8c15280631122347c060409b801e02ac0218247002e0d2c04d93d3022a1d7c064840d1a3e1b1c17d80c28137005c021808f001e0d2c072941f0156091c03d864f0d621abca1e84fb043a10fc0558217013617c411740c185661b1a007c08f0086091c1a28343001e02ac10b803b1a4e023c14380170182103468f86c705f60be405a86cd01863d1c9e287a90faa034c06b853b0a7a25aa06bcd8f2241034e935826526f5030600b80c90a76067c04dcd1f12561b1a021c08f002e085c1258011047202ac02193d3013501ee03d8d1f0181030e9bf938320ba0cec93740b5a2aa469435d8fe680f7085c18b93c709cd001e003807a8137030c68f899f1c5a4cfa021c0ab0086043402a82f925fe01842158dba802f005c07b809b03c2010410b80b527a62bc4b9385b10b06023c0d583ab030a11141a5829f010902d621f809b062a005c049808f019214ec1d5814d0321018e3d487bf00ba23bc2368062813710fc00b80b5042e026c12540b58186085c1258011016a347c069821704960044415810b262e4c4c34f8bf081a7085c067c0c70495030e055846305ea5f8a05ac017042e092c35c809b818e4f4a00bc43f002d018e02e88ef2c9a1b9447a40178126005c38580ce802f04ec04d840d002e018c10b803b02ba347c03596b10ade0f1a04dc09b0126347c031409b802e018c01d842503b5018e00b80c3081a))) (q (ReplayFast.packedGroup 5 0x2c141958af2804705cc2558b92803b4cf401790f08033499c931846d2165005e161808e802b008c0474005800a0cfa009c00523f5003e00283048017001490a4009a1be4c1c23692fe800f115c002800104960044074808f0472001c3d6878d067d001e22b80ab0002023c12584f704720014125801101d20e8c06283ab29d6001ca3686b9005a05b49e981fb09ca1bca003c00501d22b8c19f4001800e00040654007849200140058007001200640784009800a002c00380e50002004a003c001012600240028001000e002c1248247001e0acc078400f86960c1c0e8800500c2005403985452391001e12480050016001c04488a8800f003c00584d91a4e000412381d1000a01cc00a8035000d004e1cd817900e6005469380350025003e12480050016003c693803f1152000412381d1000d004e1238006801f002c0448005049205e400081d08017000404987970191000621f80050002002c0d48249002e02ac0238157027605e429e854109ae065c03e800f00263164070863106e2025a009c0a909d5002e21f8001048e004c26c8005049205e4055853d09ae002c007827d017d004e00081ab09ae005c123840d00b2092400980aa802f0004055811903ee0554095812f002e092409d817714ba152408782ce802f00040fb811902aa04aca6885410a420e1c29b8249009e00ac0fb808f00ce0e8c12a8098800f0014030800700e5003e00283512489000621f84d9000210fa003c015239215a41ed4001800a09240128001000e257c0bc82b3008e0924055853b0cea047c00781030829001e00280250492091c003817900320acc29d801c800f257c000c005004a0924123840d0156001c0bc84eb00fa082404784bb05660a1c01e800100522aca003c0b1004a0eac29d811f011e0924123843d003a0d149188757130226cc343944301be1164003400b800a002c8524013800a4ebc009800b002e11ac02f4025800a0924055805328d200942d5895f02f212ec048853b01723872012c02501b5004e00280132149009600282490782014c9d8813f048e10340558287016200940bc854909d612ec03e82b3283e00a429d85db28d600e4b7a8bde804b001405893af050e04fc20683ab07421b841a680312d5a0092018c3ab0a76035405140259b7a3fe40849137238e22348e8400f81522d52000c005179a051400791371b42000200ec0050039005e0028017028a41e200ec0a9239a48ec91e900709de429200bc005179a05148a584ef226d004e00287630361003e0028bcd028a0892003c005000e57e47e34007800a001c2359241000a48f402d83892295001e00290792156) (q (ReplayFast.packedGroup 3 0x184004801900fe007401080ec8007000400294eb28ca001c055824b00060044063800b1796004c4b594770701002e07e8005805202ac002856b001610fc0498ac30216032408697d90a7601b45ec8ab5125618a4a9a81452e7a003a005c0ab000a15ac12186b92d663a5c21f80930016042c08697d90149002e0498d2b0f5a1ae40eb802b136a0c841d28017001a2a8c01193c8800b002c024804101d22b0c002400b815601043d6946d005a001c067802f014200ac01285ff0732002a017c013000604744b5402d805a0104049800501d100b604980ab019e00ae026969f0e5900a601d8000804b009419b832c804b) (ReplayFast.packedGroup 2 0xab000a001c29e853b12d60eac020800102b2000c121856b2792002a001c005000e010400080030035001e01380010156001405b840d000e5194a7581590006090c2b58e9703e61a9400585db1ede535ca418381001200545e5400b83e602ac2b5896b003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37452 : (runProg 6 (evenMask 217) (s37452,get4 s37452 0) p37452).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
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
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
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
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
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
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h40 h68 h84 h86 h88 h90 h96 h102 h104 h106 h108 h110 h116
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37452 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,(R Z6755 u68 68),(R u1 Z3 1)⟩,⟨(R u79 Z793 79),Z4733,Z7230,(R u79 Z793 79)⟩,⟨Z1809,(R Z5407 u86 86),Z1809,Z1809⟩,⟨(R u38 Z2769 38),Z6112,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u1 Z207 1),Z3875,Z6889,(R u1 Z207 1)⟩,⟨(R Z1098 u24 24),Z4879,Z7424,(R Z1098 u24 24)⟩,⟨(R Z2025 u104 104),(R Z5586 u90 90),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3025 63),Z6244,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z455,Z4152,Z6992,Z455⟩,⟨Z1309,(R Z5009 u96 96),Z7635,Z1309⟩,⟨Z2247,Z5782,Z2247,Z2247⟩,⟨(R u110 Z3217 110),(R Z6475 u108 108),(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨Z688,Z4462,Z7107,Z688⟩,⟨Z1506,Z5152,(R Z7766 u116 116),Z1506⟩,⟨(R u113 Z2533 113),(R Z5991 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3359,(R Z6620 u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3704,(R (R Z6790 u68 68) u116 116),(R u65 Z28 65)⟩,⟨(R Z887 u20 20),Z4758,(R Z7254 u116 116),(R Z887 u20 20)⟩,⟨(R u40 Z1829 40),Z5469,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u127 Z2834 127),(R Z6150 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u38 Z263 38),(R Z3994 u90 90),Z6909,(R u38 Z263 38)⟩,⟨Z1167,(R Z4910 u96 96),Z7451,Z1167⟩,⟨(R u40 (R u38 Z2043 38) 40),Z5648,(R u40 (R u38 Z2043 38) 40),(R u40 (R u38 Z2043 38) 40)⟩,⟨Z3086,Z6287,Z3086,Z3086⟩⟩,⟨⟨Z512,(R Z4263 u86 86),Z7014,Z512⟩,⟨Z1389,Z5042,Z7661,Z1389⟩,⟨(R Z2318 u46 46),Z5833,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u63 Z3244 63),Z6512,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z711,(R Z4540 u96 96),Z7131,Z711⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),Z5192,(R Z7816 u116 116),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2550 49),(R Z6024 u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3460,Z6672,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,(R Z6827 u68 68),(R u1 Z45 1)⟩,⟨Z969,(R Z4813 u90 90),(R Z7290 u116 116),Z969⟩,⟨Z1871,(R Z5528 u90 90),Z1871,Z1871⟩,⟨(R u49 Z2926 49),Z6182,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z317 15),Z4052,Z6936,(R u15 Z317 15)⟩,⟨Z1256,(R Z4951 u86 86),Z7570,Z1256⟩,⟨(R u106 Z2112 106),(R Z5714 u96 96),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3127 63),Z6342,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z567,(R Z4326 u96 96),Z7043,Z567⟩,⟨(R Z1418 u20 20),(R Z5076 u86 86),Z7697,(R Z1418 u20 20)⟩,⟨(R u110 (R u106 Z2393 106) 110),Z5866,(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,⟨(R u127 Z3263 127),Z6546,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4580,(R Z7171 u116 116),(R u15 Z741 15)⟩,⟨Z1629,(R Z5340 u86 86),Z1629,Z1629⟩,⟨(R u113 Z2632 113),Z6051,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3521,Z6711,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3832,(R (R Z6853 u68 68) u116 116),(R u65 Z126 65)⟩,⟨(R Z1070 u86 86),Z4848,Z7341,(R Z1070 u86 86)⟩,⟨(R u38 Z1930 38),(R Z5550 u90 90),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2972,Z6212,Z2972,Z2972⟩⟩,⟨⟨(R u88 Z382 88),Z4108,Z6972,(R u88 Z382 88)⟩,⟨Z1293,Z4979,Z7596,Z1293⟩,⟨Z2189,(R Z5750 u96 96),Z2189,Z2189⟩,⟨Z3177,(R Z6438 u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z621 15),(R Z4406 u90 90),Z7070,(R u15 Z621 15)⟩,⟨Z1482,(R Z5114 u90 90),Z7735,Z1482⟩,⟨(R u49 Z2510 49),(R Z5956 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3298 127),Z6572,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z758,Z4692,(R Z7199 u116 116),Z758⟩,⟨(R u106 Z1758 106),(R (R Z5370 u86 86) u96 96),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2707 49),(R Z6082 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3575,(R Z6735 u68 68),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3641,(R (R Z6761 u68 68) u116 116),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4740 u96 96),Z7237,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1815,(R Z5414 u86 86),Z1815,Z1815⟩,⟨Z2781,Z6124,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z225 65),Z3881,Z6895,(R u65 Z225 65)⟩,⟨Z1141,Z4889,Z7432,Z1141⟩,⟨(R u40 (R u38 Z2031 38) 40),(R Z5600 u96 96),(R u40 (R u38 Z2031 38) 40),(R u40 (R u38 Z2031 38) 40)⟩,⟨(R u127 Z3050 127),Z6252,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z482 u42 42),Z4176,(R Z6998 u116 116),(R Z482 u42 42)⟩,⟨Z1343,Z5015,Z7642,Z1343⟩,⟨Z2251,Z5786,Z2251,Z2251⟩,⟨Z3221,Z6486,Z3221,Z3221⟩⟩,⟨⟨(R Z695 u46 46),Z4476,(R Z7113 u108 108),(R Z695 u46 46)⟩,⟨Z1510,Z5156,Z7775,Z1510⟩,⟨(R u113 Z2537 113),(R Z5998 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3394,Z6627,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3725,(R Z6807 u68 68),(R u65 Z32 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R Z4785 u86 86) u90 90),Z7259,(R (R Z915 u86 86) u90 90)⟩,⟨Z1833,Z5495,Z1833,Z1833⟩,⟨(R u127 Z2849 127),(R Z6159 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z284,(R Z4006 u96 96),Z6915,Z284⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4918,(R Z7463 u108 108),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u40 Z2047 40),(R Z5659 u96 96),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z3093,Z6298,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z531 15),(R Z4274 u86 86),Z7026,(R u15 Z531 15)⟩,⟨Z1394,Z5046,(R (R Z7679 u108 108) u116 116),Z1394⟩,⟨(R u110 Z2329 110),Z5853,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u127 Z3250 127),(R Z6522 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u110 Z715 110),(R Z4548 u96 96),Z7136,(R u110 Z715 110)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5317 u86 86),(R Z7848 u108 108),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2574 113),Z6030,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3488,(R Z6682 u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3771,(R Z6831 u68 68),(R u65 Z69 65)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R Z4820 u90 90),Z7299,(R u88 (R u84 Z1007 84) 88)⟩,⟨Z1897,(R (R Z5532 u90 90) u96 96),Z1897,Z1897⟩,⟨(R u113 Z2940 113),Z6190,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4068 u90 90),(R Z6941 u108 108),(R u79 Z331 79)⟩,⟨Z1273,Z4962,Z7576,Z1273⟩,⟨Z2135,(R Z5728 u96 96),Z2135,Z2135⟩,⟨(R u63 Z3139 63),Z6402,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z585,Z4346,(R Z7050 u116 116),Z585⟩,⟨(R u84 Z1440 84),(R Z5082 u86 86),Z7706,(R u84 Z1440 84)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5871,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3267 63),(R Z6551 u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4588,Z7177,(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5349 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2636 113),Z6058,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3531,(R Z6716 u68 68),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3849,(R Z6862 u68 68),(R u65 Z130 65)⟩,⟨Z1075,(R Z4856 u96 96),Z7352,Z1075⟩,⟨(R u40 (R u38 Z1937 38) 40),(R Z5565 u90 90),(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨(R Z2989 u42 42),(R Z6222 u116 116),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u1 Z414 1),Z4118,(R Z6977 u108 108),(R u1 Z414 1)⟩,⟨Z1297,Z4985,(R Z7607 u108 108),Z1297⟩,⟨Z2198,Z5764,Z2198,Z2198⟩,⟨Z3199,Z6444,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z645 79),(R Z4419 u90 90),(R Z7079 u116 116),(R u79 Z645 79)⟩,⟨Z1493,Z5130,Z7740,Z1493⟩,⟨(R u49 Z2516 49),(R Z5963 u68 68),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3319,(R Z6584 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z762 15),Z4704,Z7216,(R u15 Z762 15)⟩,⟨Z1783,(R Z5376 u86 86),Z1783,Z1783⟩,⟨(R u113 Z2732 113),(R Z6091 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3591,(R Z6739 u68 68),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3661,(R (R Z6774 u68 68) u108 108),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4747,(R Z7243 u108 108),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1820,(R Z5419 u90 90),Z1820,Z1820⟩,⟨(R (R Z2802 u86 86) u102 102),Z6130,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z233 65),(R Z3911 u86 86),Z6900,(R u65 Z233 65)⟩,⟨(R Z1153 u24 24),Z4895,(R Z7441 u116 116),(R Z1153 u24 24)⟩,⟨(R u40 Z2035 40),(R Z5606 u96 96),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u127 Z3061 127),Z6260,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z486,Z4184,Z7003,Z486⟩,⟨Z1366,Z5019,(R Z7647 u108 108),Z1366⟩,⟨Z2261,Z5824,Z2261,Z2261⟩,⟨(R u63 Z3232 63),Z6492,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z703,Z4502,Z7118,Z703⟩,⟨Z1514,Z5170,(R Z7794 u116 116),Z1514⟩,⟨(R u49 Z2542 49),(R Z6008 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3417,(R Z6656 u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3732,(R Z6816 u68 68),(R u1 Z37 1)⟩,⟨(R Z938 u20 20),(R Z4791 u86 86),Z7264,(R Z938 u20 20)⟩,⟨(R u40 Z1837 40),(R (R Z5510 u90 90) u96 96),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u40 Z2871 40),Z6164,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4018,Z6920,(R (R Z297 u86 86) u102 102)⟩,⟨Z1235,(R Z4939 u86 86),(R (R Z7480 u108 108) u116 116),Z1235⟩,⟨(R u40 Z2055 40),Z5668,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨Z3110,Z6311,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z545 79),(R Z4298 u86 86),(R Z7034 u116 116),(R u79 Z545 79)⟩,⟨Z1400,Z5050,Z7687,Z1400⟩,⟨(R u110 Z2377 110),Z5857,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u127 Z3254 127),Z6530,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4560,Z7146,(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5330 u86 86) u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2593 u116 116),Z6035,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3495,(R Z6687 u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z88,Z3794,(R Z6837 u68 68),Z88⟩,⟨Z1026,(R Z4824 u90 90),Z7321,Z1026⟩,⟨(R Z1918 u102 102),(R (R Z5540 u90 90) u96 96),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2952 113),Z6196,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4078 u96 96),Z6959,(R u79 Z343 79)⟩,⟨(R Z1283 u90 90),(R (R Z4968 u90 90) u96 96),(R Z7583 u108 108),(R Z1283 u90 90)⟩,⟨(R u106 Z2170 106),(R Z5739 u96 96),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3153 127),Z6410,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z603,Z4360,Z7055,Z603⟩,⟨Z1456,(R Z5086 u86 86),(R Z7720 u116 116),Z1456⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5890,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3271 63),(R Z6560 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4638,Z7187,(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5355 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2664,Z6063,Z2664,Z2664⟩,⟨Z3553,(R Z6721 u68 68),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3861,(R (R Z6877 u68 68) u108 108),(R Z164 u20 20)⟩,⟨Z1084,Z4862,(R Z7372 u108 108),Z1084⟩,⟨Z1977,(R Z5576 u90 90),Z1977,Z1977⟩,⟨(R u106 Z2994 106),Z6227,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u1 Z426 1),Z4130,Z6982,(R u1 Z426 1)⟩,⟨Z1301,Z4989,Z7622,Z1301⟩,⟨Z2214,Z5774,Z2214,Z2214⟩,⟨(R Z3203 u46 46),Z6452,(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4426 u96 96),Z7096,(R u79 Z656 79)⟩,⟨Z1497,Z5137,Z7746,Z1497⟩,⟨(R u113 Z2525 113),(R Z5970 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3326,Z6598,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z766 15),Z4712,Z7221,(R u15 Z766 15)⟩,⟨Z1788,(R Z5380 u86 86),Z1788,Z1788⟩,⟨(R u113 Z2743 113),Z6096,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3613,(R Z6746 u68 68),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3694,(R Z6784 u68 68),(R u65 Z24 65)⟩,⟨Z881,(R Z4752 u86 86),Z7248,Z881⟩,⟨(R u40 Z1825 40),Z5431,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2806,Z6139,Z2806,Z2806⟩⟩,⟨⟨Z244,Z3978,Z6905,Z244⟩,⟨(R u88 Z1159 88),Z4901,Z7445,(R u88 Z1159 88)⟩,⟨(R u40 Z2039 40),Z5615,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z3071,(R Z6276 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u106 Z498 106),(R (R Z4258 u86 86) u90 90),Z7008,(R u106 Z498 106)⟩,⟨Z1375,Z5032,Z7652,Z1375⟩,⟨(R Z2266 u42 42),Z5829,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u63 Z3239 63),Z6498,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u110 Z707 110),(R Z4522 u96 96),(R Z7125 u116 116),(R u110 Z707 110)⟩,⟨Z1518,Z5181,(R (R Z7809 u108 108) u116 116),Z1518⟩,⟨(R u49 Z2546 49),(R (R Z6019 u68 68) u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3437,Z6667,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3739,(R Z6820 u68 68),(R u1 Z41 1)⟩,⟨(R u84 Z948 84),(R Z4798 u86 86),Z7271,(R u84 Z948 84)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z5519 u90 90),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6170,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u15 Z308 15),Z4038,Z6931,(R u15 Z308 15)⟩,⟨Z1241,(R Z4946 u86 86),Z7488,Z1241⟩,⟨(R Z2105 u42 42),(R Z5709 u96 96),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R (R Z3121 u108 108) u116 116),Z6318,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4308 u86 86),Z7038,(R u79 Z556 79)⟩,⟨Z1407,Z5054,(R Z7692 u108 108),Z1407⟩,⟨(R u110 Z2384 110),Z5862,(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u127 Z3258 127),Z6538,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4572,(R (R Z7164 u108 108) u116 116),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5336 u86 86) u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2597 49),Z6042,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3503,(R Z6704 u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3813,(R (R Z6845 u68 68) u116 116),(R u1 Z92 1)⟩,⟨Z1038,Z4834,Z7331,Z1038⟩,⟨Z1923,(R Z5546 u90 90),Z1923,Z1923⟩,⟨(R u113 Z2958 113),Z6203,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z353,Z4092,(R Z6966 u108 108),Z353⟩,⟨Z1289,(R Z4975 u90 90),Z7588,Z1289⟩,⟨(R u110 (R u106 Z2180 106) 110),(R Z5745 u96 96),(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨(R u127 Z3164 127),Z6416,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R Z4384 u90 90),(R Z7063 u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨Z1478,(R Z5105 u90 90),(R Z7730 u116 116),Z1478⟩,⟨(R u40 Z2471 40),Z5947,(R u40 Z2471 40),(R u40 Z2471 40)⟩,⟨(R u127 Z3292 127),Z6566,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4678,Z7192,(R u79 Z753 79)⟩,⟨Z1712,(R (R Z5363 u86 86) u96 96),Z1712,Z1712⟩,⟨(R Z2672 u20 20),Z6071,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3561,(R Z6729 u68 68),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z194,Z3866,Z6884,Z194⟩,⟨Z1094,Z4866,Z7412,Z1094⟩,⟨Z1990,(R Z5582 u90 90),Z1990,Z1990⟩,⟨(R u106 Z3008 106),Z6232,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u65 Z441 65),Z4140,(R Z6987 u108 108),(R u65 Z441 65)⟩,⟨Z1305,(R Z5004 u96 96),(R Z7630 u116 116),Z1305⟩,⟨(R Z2237 u108 108),Z5778,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u110 Z3213 110),Z6460,(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R u79 Z660 79),Z4450,(R Z7102 u108 108),(R u79 Z660 79)⟩,⟨Z1502,(R Z5145 u96 96),Z7758,Z1502⟩,⟨(R u113 Z2529 113),(R Z5984 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3352,(R Z6611 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z786 79),Z4726,Z7226,(R u79 Z786 79)⟩,⟨Z1798,(R Z5396 u86 86),Z1798,Z1798⟩,⟨Z2753,Z6102,Z2753,Z2753⟩,⟨Z3617,(R Z6751 u68 68),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3633,(R Z6756 u68 68),(R u1 Z4 1)⟩,⟨(R Z810 u96 96),(R Z4735 u86 86),(R Z7233 u108 108),(R Z810 u96 96)⟩,⟨Z1812,(R Z5409 u86 86),Z1812,Z1812⟩,⟨Z2771,Z6118,Z2771,Z2771⟩⟩,⟨⟨(R u1 Z211 1),Z3878,Z6890,(R u1 Z211 1)⟩,⟨(R Z1100 u24 24),Z4880,Z7426,(R Z1100 u24 24)⟩,⟨(R Z2027 u104 104),(R Z5587 u96 96),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3037 63),Z6246,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z459,Z4168,Z6993,Z459⟩,⟨Z1311,(R Z5010 u96 96),(R Z7638 u108 108),Z1311⟩,⟨Z2248,Z5783,Z2248,Z2248⟩,⟨Z3218,(R Z6476 u108 108),Z3218,Z3218⟩⟩,⟨⟨Z692,Z4464,Z7108,Z692⟩,⟨Z1507,Z5153,(R Z7767 u116 116),Z1507⟩,⟨(R u113 Z2534 113),(R Z5992 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3375,Z6622,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3706,(R Z6791 u68 68),(R u65 Z29 65)⟩,⟨(R Z888 u20 20),Z4764,Z7255,(R Z888 u20 20)⟩,⟨(R u40 Z1830 40),Z5471,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u127 Z2837 127),(R Z6151 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u38 Z267 38),(R Z3996 u90 90),Z6911,(R u38 Z267 38)⟩,⟨Z1171,Z4911,Z7453,Z1171⟩,⟨(R u40 (R u38 Z2044 38) 40),Z5650,(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨Z3087,Z6288,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z518 15),(R Z4266 u86 86),Z7015,(R u15 Z518 15)⟩,⟨Z1390,Z5043,(R Z7662 u108 108),Z1390⟩,⟨(R Z2319 u46 46),Z5834,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3247 63),(R Z6514 u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u110 Z712 110),(R Z4542 u96 96),(R Z7132 u108 108),(R u110 Z712 110)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R Z5313 u86 86) u90 90),Z7817,(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2551 49),(R Z6026 u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3462,(R (R Z6678 u108 108) u116 116),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,(R Z6828 u68 68),(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z997 84) 88),(R (R Z4815 u90 90) u96 96),(R Z7291 u116 116),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u38 Z1873 38),(R Z5529 u90 90),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2927 49),Z6184,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4058 u86 86),Z6937,(R u15 Z318 15)⟩,⟨Z1257,Z4953,Z7572,Z1257⟩,⟨(R u106 Z2113 106),(R Z5715 u96 96),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3128 63),Z6344,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z579,Z4330,Z7044,Z579⟩,⟨(R u84 Z1428 84),(R (R Z5077 u86 86) u96 96),Z7699,(R u84 Z1428 84)⟩,⟨(R u110 (R Z2398 u102 102) 110),Z5868,(R u110 (R Z2398 u102 102) 110),(R u110 (R Z2398 u102 102) 110)⟩,⟨Z3264,Z6547,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z742 79),Z4581,Z7172,(R u79 Z742 79)⟩,⟨(R Z1630 u24 24),(R (R Z5341 u86 86) u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2633 113),Z6052,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3524,Z6712,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3842,(R Z6854 u68 68),(R u65 Z127 65)⟩,⟨(R Z1071 u86 86),(R Z4849 u96 96),Z7343,(R Z1071 u86 86)⟩,⟨(R u38 Z1931 38),(R Z5562 u90 90),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2978,(R Z6214 u108 108),Z2978,Z2978⟩⟩,⟨⟨(R u88 Z393 88),Z4112,Z6973,(R u88 Z393 88)⟩,⟨Z1294,(R Z4980 u96 96),Z7597,Z1294⟩,⟨Z2191,(R Z5752 u96 96),Z2191,Z2191⟩,⟨Z3184,(R Z6440 u116 116),Z3184,Z3184⟩⟩,⟨⟨(R u15 Z622 15),(R Z4408 u90 90),Z7071,(R u15 Z622 15)⟩,⟨Z1490,Z5123,(R Z7736 u108 108),Z1490⟩,⟨(R u49 Z2511 49),(R Z5958 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R Z3316 u96 96),Z6578,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u15 Z759 15),Z4694,Z7200,(R u15 Z759 15)⟩,⟨(R Z1761 u102 102),(R (R Z5371 u86 86) u96 96),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2719 49),(R Z6083 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3578,(R Z6736 u68 68),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3642,(R Z6762 u68 68),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4741,Z7238,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1817,(R Z5415 u86 86),Z1817,Z1817⟩,⟨Z2790,Z6126,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z226 65),Z3885,(R Z6896 u108 108),(R u65 Z226 65)⟩,⟨Z1142,Z4890,Z7433,Z1142⟩,⟨(R u40 (R u38 Z2032 38) 40),(R Z5603 u96 96),(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨(R u127 Z3051 127),Z6254,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z483 u42 42),Z4178,Z6999,(R Z483 u42 42)⟩,⟨Z1355,Z5016,Z7643,Z1355⟩,⟨Z2252,Z5787,Z2252,Z2252⟩,⟨(R u110 Z3222 110),Z6487,(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨(R Z696 u46 46),Z4492,(R Z7115 u116 116),(R Z696 u46 46)⟩,⟨Z1511,Z5167,Z7786,Z1511⟩,⟨(R u113 Z2538 113),(R Z5999 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3397,Z6628,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3726,(R Z6808 u68 68),(R u65 Z34 65)⟩,⟨Z917,(R Z4786 u86 86),(R Z7260 u108 108),Z917⟩,⟨Z1834,Z5497,Z1834,Z1834⟩,⟨(R u127 Z2852 127),(R Z6160 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4008 u96 96),Z6916,(R Z294 u86 86)⟩,⟨(R u88 Z1218 88),Z4919,(R Z7465 u116 116),(R u88 Z1218 88)⟩,⟨(R u40 Z2048 40),(R Z5660 u96 96),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z3094,Z6302,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z539 79),(R Z4276 u86 86),(R (R Z7028 u108 108) u116 116),(R u79 Z539 79)⟩,⟨Z1395,Z5047,(R Z7680 u108 108),Z1395⟩,⟨(R u110 Z2330 110),Z5854,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u127 Z3251 127),(R Z6523 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u110 Z716 110),(R Z4550 u96 96),Z7137,(R u110 Z716 110)⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R Z5327 u86 86) u90 90),(R Z7852 u116 116),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2575 113),Z6031,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3489,(R Z6683 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3773,(R Z6833 u68 68),(R u65 Z70 65)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),(R Z4821 u90 90),(R Z7302 u108 108),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨Z1911,(R (R Z5534 u90 90) u96 96),Z1911,Z1911⟩,⟨(R u113 Z2943 113),Z6192,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z335 79),Z4071,(R Z6943 u116 116),(R u79 Z335 79)⟩,⟨Z1274,Z4964,Z7577,Z1274⟩,⟨(R u110 (R u106 Z2167 106) 110),(R Z5729 u96 96),(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨(R u63 Z3140 63),Z6404,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z588,Z4354,Z7051,Z588⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5083 u86 86),(R Z7709 u116 116),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5872,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3268 63),(R Z6552 u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4628,Z7180,(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5350 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2645 u116 116),Z6059,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3536,(R Z6718 u68 68),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3854,(R (R Z6869 u68 68) u108 108),(R Z139 u68 68)⟩,⟨Z1081,(R Z4857 u96 96),(R Z7357 u108 108),Z1081⟩,⟨(R u40 (R u38 Z1940 38) 40),(R Z5573 u90 90),(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨(R Z2990 u42 42),(R Z6223 u116 116),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u1 Z415 1),Z4120,(R Z6979 u116 116),(R u1 Z415 1)⟩,⟨Z1298,Z4986,Z7611,Z1298⟩,⟨Z2203,Z5765,Z2203,Z2203⟩,⟨(R Z3200 u46 46),Z6446,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4420 u90 90),Z7080,(R u79 Z646 79)⟩,⟨Z1494,Z5134,Z7742,Z1494⟩,⟨(R u49 Z2517 49),(R Z5964 u68 68),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3320,(R Z6590 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z763 15),Z4706,Z7217,(R u15 Z763 15)⟩,⟨Z1785,(R Z5377 u86 86),Z1785,Z1785⟩,⟨(R u113 Z2733 113),(R Z6092 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3594,(R Z6740 u68 68),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3677,(R Z6781 u68 68),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4748,(R Z7245 u116 116),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1821,(R Z5421 u90 90),Z1821,Z1821⟩,⟨(R (R Z2803 u86 86) u102 102),Z6131,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z237 65),Z3915,Z6901,(R u65 Z237 65)⟩,⟨(R Z1154 u24 24),Z4898,Z7442,(R Z1154 u24 24)⟩,⟨(R u40 Z2036 40),(R Z5607 u96 96),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u127 Z3062 127),Z6264,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u106 Z489 106),Z4186,(R Z7004 u108 108),(R u106 Z489 106)⟩,⟨Z1369,Z5020,(R Z7649 u116 116),Z1369⟩,⟨Z2262,Z5825,Z2262,Z2262⟩,⟨(R u63 Z3235 63),Z6494,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u110 Z704 110),Z4508,Z7120,(R u110 Z704 110)⟩,⟨Z1515,Z5178,(R Z7805 u116 116),Z1515⟩,⟨(R u49 Z2543 49),(R (R Z6011 u68 68) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3418,(R Z6662 u116 116),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3733,(R Z6817 u68 68),(R u1 Z38 1)⟩,⟨(R Z939 u20 20),(R Z4795 u86 86),Z7266,(R Z939 u20 20)⟩,⟨Z1838,(R Z5511 u90 90),Z1838,Z1838⟩,⟨(R Z2881 u24 24),Z6166,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4028,Z6921,(R (R Z298 u86 86) u102 102)⟩,⟨Z1236,(R (R Z4941 u86 86) u96 96),(R Z7481 u108 108),Z1236⟩,⟨Z2083,Z5669,Z2083,Z2083⟩,⟨(R (R Z3118 u108 108) u116 116),Z6312,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4300 u86 86),(R Z7035 u116 116),(R u79 Z550 79)⟩,⟨Z1401,Z5051,Z7688,Z1401⟩,⟨(R u110 Z2378 110),Z5858,(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u127 Z3255 127),Z6532,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4565,(R Z7147 u108 108),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5332 u86 86) u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2594,Z6036,Z2594,Z2594⟩,⟨Z3496,(R Z6688 u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3797,(R Z6838 u68 68),(R u1 Z89 1)⟩,⟨Z1027,(R Z4825 u90 90),Z7322,Z1027⟩,⟨(R Z1919 u102 102),(R (R Z5541 u90 90) u96 96),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2953 113),Z6198,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4080 u96 96),Z6960,(R u79 Z344 79)⟩,⟨(R Z1285 u90 90),(R Z4969 u90 90),(R Z7585 u116 116),(R Z1285 u90 90)⟩,⟨(R u106 Z2171 106),(R Z5740 u96 96),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3154 127),Z6411,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z612 u68 68),(R Z4374 u90 90),Z7057,(R Z612 u68 68)⟩,⟨Z1465,(R Z5087 u86 86),(R (R Z7724 u108 108) u116 116),Z1465⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5915,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3273 63),Z6562,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4644,Z7189,(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5359 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2668,Z6064,Z2668,Z2668⟩,⟨Z3555,(R Z6722 u68 68),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3862,(R (R Z6881 u68 68) u116 116),(R Z165 u20 20)⟩,⟨Z1085,Z4863,(R Z7390 u108 108),Z1085⟩,⟨(R u40 Z1978 40),(R Z5577 u90 90),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u106 Z2997 106),Z6228,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4134 u90 90),Z6983,(R u65 Z434 65)⟩,⟨Z1302,Z4990,(R (R Z7624 u108 108) u116 116),Z1302⟩,⟨Z2229,Z5775,Z2229,Z2229⟩,⟨Z3208,Z6454,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z657 79),(R Z4428 u96 96),Z7097,(R u79 Z657 79)⟩,⟨Z1499,(R Z5138 u96 96),Z7747,Z1499⟩,⟨(R u113 Z2526 113),(R Z5978 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3327,Z6600,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z767 15),Z4716,(R Z7222 u108 108),(R u15 Z767 15)⟩,⟨Z1789,(R Z5381 u86 86),Z1789,Z1789⟩,⟨(R u113 Z2744 113),Z6098,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3614,(R Z6747 u68 68),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3697,(R Z6785 u68 68),(R u65 Z25 65)⟩,⟨Z882,(R Z4754 u90 90),Z7249,Z882⟩,⟨Z1826,(R Z5432 u96 96),Z1826,Z1826⟩,⟨(R u63 Z2814 63),Z6140,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z247,(R Z3986 u86 86),Z6906,Z247⟩,⟨(R u88 Z1161 88),Z4902,Z7447,(R u88 Z1161 88)⟩,⟨(R u40 Z2040 40),Z5630,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3073,(R Z6282 u116 116),Z3073,Z3073⟩⟩,⟨⟨(R u106 Z500 106),(R (R Z4259 u86 86) u90 90),Z7010,(R u106 Z500 106)⟩,⟨Z1381,Z5033,(R Z7655 u108 108),Z1381⟩,⟨(R Z2268 u42 42),Z5830,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u63 Z3240 63),Z6500,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z708,(R Z4524 u96 96),Z7126,Z708⟩,⟨Z1519,Z5187,(R Z7810 u108 108),Z1519⟩,⟨(R u49 Z2547 49),(R (R Z6020 u68 68) u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3452,Z6668,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3741,(R Z6821 u68 68),(R u1 Z42 1)⟩,⟨(R u84 Z949 84),Z4803,(R (R Z7284 u108 108) u116 116),(R u84 Z949 84)⟩,⟨(R (R (R Z1868 u68 68) u108 108) u116 116),(R Z5520 u90 90),(R (R (R Z1868 u68 68) u108 108) u116 116),(R (R (R Z1868 u68 68) u108 108) u116 116)⟩,⟨Z2912,Z6172,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z309 15),Z4044,Z6933,(R u15 Z309 15)⟩,⟨Z1247,(R Z4948 u86 86),Z7567,Z1247⟩,⟨(R Z2107 u42 42),(R Z5711 u96 96),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z6330 u108 108),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4310 u86 86),Z7040,(R u79 Z557 79)⟩,⟨Z1410,Z5055,(R Z7694 u116 116),Z1410⟩,⟨(R u110 (R u106 Z2386 106) 110),Z5863,(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨(R u127 Z3259 127),Z6539,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4574,(R Z7165 u108 108),(R u15 Z734 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5337 u86 86) u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2598 49),Z6043,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3505,(R Z6706 u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3823,(R Z6846 u68 68),(R u1 Z100 1)⟩,⟨Z1046,Z4836,Z7332,Z1046⟩,⟨(R u40 (R u38 Z1925 38) 40),(R Z5547 u90 90),(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨Z2961,Z6204,Z2961,Z2961⟩⟩,⟨⟨(R u40 Z360 40),Z4098,(R Z6968 u116 116),(R u40 Z360 40)⟩,⟨Z1290,(R Z4976 u90 90),Z7591,Z1290⟩,⟨(R u110 (R u106 Z2181 106) 110),(R Z5747 u96 96),(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨(R u127 Z3165 127),Z6428,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),(R Z4392 u90 90),(R Z7065 u116 116),(R (R Z616 u68 68) u108 108)⟩,⟨Z1479,(R Z5111 u90 90),(R Z7731 u116 116),Z1479⟩,⟨(R Z2477 u46 46),Z5951,(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨(R u127 Z3293 127),Z6567,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4680,Z7193,(R u79 Z754 79)⟩,⟨(R Z1736 u42 42),(R (R Z5365 u86 86) u96 96),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2673 u20 20),Z6072,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3564,(R Z6730 u68 68),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3868,Z6885,(R u1 Z200 1)⟩,⟨Z1095,Z4867,Z7415,Z1095⟩,⟨Z2015,(R Z5583 u90 90),Z2015,Z2015⟩,⟨(R Z3013 u90 90),Z6234,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z446 65),Z4142,(R Z6989 u116 116),(R u65 Z446 65)⟩,⟨Z1306,(R Z5006 u96 96),(R Z7631 u116 116),Z1306⟩,⟨(R Z2238 u108 108),Z5779,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3214,Z6464,Z3214,Z3214⟩⟩,⟨⟨Z669,Z4452,(R Z7104 u116 116),Z669⟩,⟨Z1503,(R Z5146 u96 96),(R (R Z7760 u108 108) u116 116),Z1503⟩,⟨(R u113 Z2530 113),(R Z5986 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3353,(R Z6612 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z788 79),Z4728,Z7227,(R u79 Z788 79)⟩,⟨Z1799,(R Z5404 u86 86),Z1799,Z1799⟩,⟨(R u38 Z2761 38),Z6104,(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3618,(R Z6752 u68 68),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3637,(R Z6758 u68 68),(R u1 Z5 1)⟩,⟨Z811,(R Z4737 u90 90),(R Z7235 u116 116),Z811⟩,⟨Z1813,(R Z5412 u86 86),Z1813,Z1813⟩,⟨(R u38 Z2773 38),Z6120,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u1 Z213 1),Z3879,Z6891,(R u1 Z213 1)⟩,⟨(R Z1102 u24 24),Z4881,(R Z7429 u108 108),(R Z1102 u24 24)⟩,⟨(R Z2028 u104 104),Z5596,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3045 127),Z6248,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z471,Z4172,Z6995,Z471⟩,⟨Z1314,(R Z5011 u96 96),(R Z7640 u116 116),Z1314⟩,⟨Z2249,Z5784,Z2249,Z2249⟩,⟨(R u110 Z3219 110),(R Z6482 u116 116),(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R Z693 u46 46),Z4466,Z7109,(R Z693 u46 46)⟩,⟨Z1508,Z5154,Z7768,Z1508⟩,⟨(R u113 Z2535 113),(R Z5994 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3376,Z6623,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3719,(R Z6792 u68 68),(R u65 Z30 65)⟩,⟨Z889,Z4766,Z7256,Z889⟩,⟨(R u40 Z1831 40),Z5472,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u127 Z2840 127),(R Z6152 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z268,Z4000,(R Z6912 u108 108),Z268⟩,⟨Z1181,Z4915,Z7459,Z1181⟩,⟨(R u40 (R u38 Z2045 38) 40),(R Z5653 u96 96),(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨Z3088,Z6290,Z3088,Z3088⟩⟩,⟨⟨(R u15 Z519 15),(R Z4267 u86 86),(R Z7024 u116 116),(R u15 Z519 15)⟩,⟨Z1392,Z5044,Z7665,Z1392⟩,⟨(R u110 Z2326 110),Z5835,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u127 Z3248 127),(R Z6515 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u110 Z713 110),(R Z4544 u96 96),(R Z7134 u116 116),(R u110 Z713 110)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5314 u86 86),(R (R Z7846 u108 108) u116 116),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2572 113),(R Z6027 u68 68),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3465,(R (R Z6679 u108 108) u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3765,(R Z6829 u68 68),(R u65 Z67 65)⟩,⟨(R u84 Z998 84),(R Z4816 u90 90),Z7292,(R u84 Z998 84)⟩,⟨Z1885,(R Z5530 u90 90),Z1885,Z1885⟩,⟨(R u49 Z2930 49),Z6186,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z320 15),Z4062,Z6938,(R u15 Z320 15)⟩,⟨Z1259,Z4954,(R Z7573 u108 108),Z1259⟩,⟨(R u106 Z2116 106),(R Z5716 u96 96),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3136 63),Z6346,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z580,Z4332,Z7047,Z580⟩,⟨(R u84 Z1429 84),(R Z5078 u86 86),(R Z7700 u108 108),(R u84 Z1429 84)⟩,⟨Z2401,Z5869,Z2401,Z2401⟩,⟨(R u63 Z3265 63),Z6548,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4584,Z7173,(R u79 Z743 79)⟩,⟨(R Z1631 u24 24),(R Z5342 u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2634 113),Z6054,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3527,(R Z6713 u68 68),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3847,(R (R Z6858 u68 68) u108 108),(R u65 Z128 65)⟩,⟨(R Z1072 u86 86),(R Z4851 u96 96),(R Z7348 u108 108),(R Z1072 u86 86)⟩,⟨(R u38 Z1934 38),(R Z5563 u90 90),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2983,(R Z6215 u108 108),Z2983,Z2983⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4114,Z6974,(R (R Z401 u68 68) u104 104)⟩,⟨Z1295,Z4981,(R Z7602 u116 116),Z1295⟩,⟨Z2193,Z5762,Z2193,Z2193⟩,⟨Z3195,Z6442,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z630 15),(R Z4410 u90 90),Z7074,(R u15 Z630 15)⟩,⟨Z1491,(R Z5127 u96 96),(R Z7738 u116 116),Z1491⟩,⟨(R u49 Z2514 49),(R Z5960 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3317,Z6580,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z760 15),Z4696,Z7201,(R u15 Z760 15)⟩,⟨Z1765,(R (R Z5372 u86 86) u96 96),Z1765,Z1765⟩,⟨(R u113 Z2727 113),(R Z6084 u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3585,(R Z6737 u68 68),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3647,(R Z6763 u68 68),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4745,Z7240,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1818,(R Z5416 u86 86),Z1818,Z1818⟩,⟨(R Z2800 u102 102),Z6127,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u65 Z227 65),Z3886,(R Z6898 u116 116),(R u65 Z227 65)⟩,⟨(R Z1150 u24 24),Z4892,Z7434,(R Z1150 u24 24)⟩,⟨(R u40 (R u38 Z2033 38) 40),(R Z5604 u96 96),(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨(R u127 Z3056 127),Z6255,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z484 u42 42),Z4180,Z7000,(R Z484 u42 42)⟩,⟨Z1356,Z5017,Z7644,Z1356⟩,⟨Z2259,Z5788,Z2259,Z2259⟩,⟨(R u110 Z3223 110),Z6488,(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨(R Z697 u46 46),Z4498,Z7116,(R Z697 u46 46)⟩,⟨Z1512,Z5168,(R (R Z7788 u108 108) u116 116),Z1512⟩,⟨(R u113 Z2540 113),(R Z6000 u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3412,(R Z6654 u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z35,Z3729,(R Z6810 u68 68),Z35⟩,⟨Z934,(R (R Z4788 u86 86) u96 96),(R Z7262 u116 116),Z934⟩,⟨(R u40 Z1835 40),Z5504,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2855,Z6162,Z2855,Z2855⟩⟩,⟨⟨(R Z295 u102 102),Z4011,Z6917,(R Z295 u102 102)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4920,Z7467,(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u40 Z2049 40),(R Z5661 u96 96),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z3096,Z6306,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z543 79),(R Z4290 u86 86),(R Z7029 u108 108),(R u79 Z543 79)⟩,⟨Z1397,Z5048,(R Z7681 u108 108),Z1397⟩,⟨Z2347,Z5855,Z2347,Z2347⟩,⟨(R u127 Z3252 127),(R Z6524 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u110 Z717 110),(R Z4552 u96 96),(R Z7142 u116 116),(R u110 Z717 110)⟩,⟨Z1553,(R (R Z5328 u86 86) u90 90),Z1553,Z1553⟩,⟨(R u113 Z2576 113),Z6032,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3491,(R Z6684 u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3774,(R (R Z6834 u68 68) u108 108),(R u65 Z71 65)⟩,⟨Z1023,(R Z4822 u90 90),Z7305,Z1023⟩,⟨Z1912,(R (R Z5538 u90 90) u96 96),Z1912,Z1912⟩,⟨(R u113 Z2946 113),Z6194,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4072,Z6944,(R u79 Z340 79)⟩,⟨Z1280,(R Z4966 u90 90),Z7578,Z1280⟩,⟨(R u110 (R u106 Z2168 106) 110),(R Z5730 u96 96),(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,⟨(R u127 Z3151 127),Z6406,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z590,Z4356,Z7052,Z590⟩,⟨Z1447,(R Z5084 u86 86),Z7710,Z1447⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5874 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3269 63),(R Z6558 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4634,(R Z7183 u108 108),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5352 u86 86) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2655,Z6060,Z2655,Z2655⟩,⟨Z3538,(R Z6719 u68 68),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z159,Z3859,(R (R (R Z6875 u68 68) u108 108) u116 116),Z159⟩,⟨Z1082,(R Z4858 u96 96),Z7360,Z1082⟩,⟨(R u38 Z1943 38),(R Z5574 u90 90),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R Z2991 u42 42),(R Z6224 u116 116),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4126 u86 86),Z6980,(R u1 Z421 1)⟩,⟨Z1299,Z4987,(R Z7618 u108 108),Z1299⟩,⟨Z2204,Z5766,Z2204,Z2204⟩,⟨(R Z3201 u46 46),Z6448,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u79 Z647 79),Z4423,Z7081,(R u79 Z647 79)⟩,⟨Z1495,Z5135,(R Z7743 u108 108),Z1495⟩,⟨(R u49 Z2518 49),(R Z5966 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3324,Z6594,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z764 15),Z4708,Z7218,(R u15 Z764 15)⟩,⟨Z1786,(R Z5378 u86 86),Z1786,Z1786⟩,⟨(R u113 Z2738 113),Z6094,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3595,(R (R Z6743 u68 68) u108 108),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3689,(R Z6782 u68 68),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4749,Z7246,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1822,(R Z5427 u90 90),Z1822,Z1822⟩,⟨(R (R Z2804 u86 86) u102 102),Z6132,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z238 65),Z3934,Z6902,(R u65 Z238 65)⟩,⟨(R u88 Z1156 88),Z4899,Z7443,(R u88 Z1156 88)⟩,⟨(R u40 Z2037 40),Z5613,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u127 Z3063 127),Z6272,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u106 Z492 106),Z4188,(R Z7006 u116 116),(R u106 Z492 106)⟩,⟨Z1370,Z5030,Z7650,Z1370⟩,⟨(R Z2263 u42 42),Z5826,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u63 Z3237 63),Z6495,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z705,Z4510,Z7122,Z705⟩,⟨Z1516,Z5179,Z7806,Z1516⟩,⟨(R u49 Z2544 49),(R (R Z6012 u68 68) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3420,(R Z6663 u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3735,(R Z6818 u68 68),(R u1 Z39 1)⟩,⟨(R Z940 u20 20),(R Z4796 u86 86),(R Z7269 u116 116),(R Z940 u20 20)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R Z5517 u90 90),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R u88 Z2889 88),Z6167,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4030,(R Z6927 u108 108),(R (R Z299 u86 86) u102 102)⟩,⟨Z1238,(R Z4942 u86 86),(R Z7486 u116 116),Z1238⟩,⟨Z2096,Z5670,Z2096,Z2096⟩,⟨(R Z3119 u116 116),Z6314,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4302 u86 86),Z7036,(R u79 Z551 79)⟩,⟨Z1404,Z5052,Z7689,Z1404⟩,⟨(R u110 (R u106 Z2380 106) 110),Z5859,(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨(R u127 Z3256 127),Z6534,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4568,(R Z7149 u116 116),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5334 u86 86) u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2595 49),Z6038,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3498,(R Z6702 u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3799,(R Z6839 u68 68),(R u1 Z90 1)⟩,⟨Z1032,(R Z4827 u96 96),(R Z7327 u108 108),Z1032⟩,⟨(R Z1920 u102 102),(R Z5543 u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2955 113),Z6200,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4081,Z6961,(R u79 Z346 79)⟩,⟨(R Z1286 u90 90),(R Z4971 u90 90),Z7586,(R Z1286 u90 90)⟩,⟨(R u106 Z2172 106),(R Z5741 u96 96),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3162 127),Z6412,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),(R Z4376 u90 90),Z7058,(R (R Z613 u68 68) u108 108)⟩,⟨Z1470,(R Z5103 u90 90),(R Z7725 u108 108),Z1470⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5930,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3274 63),Z6563,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4648,Z7190,(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5361 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2670 u20 20),Z6068,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3557,(R (R Z6726 u68 68) u108 108),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3863,(R (R Z6882 u68 68) u116 116),(R Z166 u20 20)⟩,⟨Z1086,Z4864,(R Z7396 u116 116),Z1086⟩,⟨(R u40 Z1983 40),(R Z5579 u90 90),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u106 Z3003 106),Z6230,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4136 u90 90),Z6984,(R u65 Z437 65)⟩,⟨Z1303,Z4998,(R Z7625 u108 108),Z1303⟩,⟨Z2235,Z5776,Z2235,Z2235⟩,⟨(R u110 Z3211 110),Z6455,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R u79 Z658 79),Z4432,Z7098,(R u79 Z658 79)⟩,⟨Z1500,(R Z5140 u96 96),(R Z7754 u108 108),Z1500⟩,⟨(R u113 Z2527 113),(R Z5980 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3328,Z6608,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z768 15),Z4720,(R Z7224 u116 116),(R u15 Z768 15)⟩,⟨Z1796,(R Z5393 u86 86),Z1796,Z1796⟩,⟨(R u113 Z2745 113),Z6099,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3615,(R Z6748 u68 68),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3699,(R Z6787 u68 68),(R u65 Z26 65)⟩,⟨(R Z885 u20 20),Z4755,Z7251,(R Z885 u20 20)⟩,⟨Z1827,(R Z5443 u96 96),Z1827,Z1827⟩,⟨(R u63 Z2815 63),Z6147,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z261,Z3990,Z6907,Z261⟩,⟨(R u88 Z1162 88),Z4903,(R Z7448 u108 108),(R u88 Z1162 88)⟩,⟨(R u40 (R u38 Z2041 38) 40),Z5639,(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,⟨Z3082,(R Z6284 u116 116),Z3082,Z3082⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4260 u86 86) u90 90),(R Z7011 u108 108),(R u106 Z503 106)⟩,⟨Z1382,Z5034,(R Z7657 u116 116),Z1382⟩,⟨Z2295,Z5831,Z2295,Z2295⟩,⟨(R u63 Z3241 63),Z6503,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z709,(R Z4534 u96 96),Z7127,Z709⟩,⟨Z1520,Z5188,(R Z7811 u108 108),Z1520⟩,⟨(R u49 Z2548 49),(R Z6022 u68 68),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3456,Z6670,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,(R (R Z6824 u68 68) u108 108),(R u1 Z43 1)⟩,⟨(R u84 Z951 84),Z4805,(R Z7285 u108 108),(R u84 Z951 84)⟩,⟨(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116),(R (R Z5521 u90 90) u96 96),(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116),(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116)⟩,⟨(R u49 Z2920 49),Z6174,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z314 15),Z4046,Z6934,(R u15 Z314 15)⟩,⟨Z1248,(R Z4949 u86 86),Z7568,Z1248⟩,⟨(R Z2108 u42 42),(R Z5712 u96 96),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z6332 u108 108),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z562,(R Z4314 u90 90),Z7041,Z562⟩,⟨Z1413,Z5056,Z7695,Z1413⟩,⟨(R u110 (R u106 Z2387 106) 110),Z5864,(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,⟨(R u127 Z3260 127),Z6540,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4576,(R Z7166 u108 108),(R u15 Z737 15)⟩,⟨(R Z1627 u24 24),(R (R Z5338 u86 86) u90 90),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2608 49),Z6044,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3506,(R Z6708 u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3829,(R Z6847 u68 68),(R u1 Z103 1)⟩,⟨Z1048,(R Z4838 u96 96),Z7333,Z1048⟩,⟨(R u40 (R u38 Z1927 38) 40),(R Z5548 u90 90),(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨Z2965,Z6210,Z2965,Z2965⟩⟩,⟨⟨(R u40 Z366 40),Z4100,Z6970,(R u40 Z366 40)⟩,⟨Z1291,(R Z4977 u90 90),(R Z7592 u108 108),Z1291⟩,⟨(R u106 Z2182 106),(R Z5748 u96 96),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3166 127),(R Z6430 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),(R Z4400 u90 90),Z7066,(R (R Z617 u68 68) u108 108)⟩,⟨Z1480,(R Z5112 u90 90),Z7732,Z1480⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z5954 u68 68),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3295 127),Z6568,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4684,Z7194,(R u79 Z755 79)⟩,⟨(R u106 Z1752 106),(R (R Z5367 u86 86) u96 96),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2700,Z6079,Z2700,Z2700⟩,⟨Z3566,(R Z6731 u68 68),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3873,Z6886,(R u1 Z201 1)⟩,⟨Z1096,Z4877,Z7422,Z1096⟩,⟨Z2016,(R Z5584 u90 90),Z2016,Z2016⟩,⟨Z3018,Z6236,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z449 65),(R Z4146 u96 96),Z6990,(R u65 Z449 65)⟩,⟨Z1307,(R Z5007 u96 96),Z7632,Z1307⟩,⟨(R Z2240 u108 108),Z5780,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u110 Z3215 110),Z6472,(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨Z671,Z4456,Z7105,Z671⟩,⟨Z1504,(R Z5147 u96 96),(R Z7761 u108 108),Z1504⟩,⟨(R u113 Z2531 113),(R Z5988 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3355,(R Z6618 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z789 79),Z4730,Z7228,(R u79 Z789 79)⟩,⟨Z1800,(R Z5405 u86 86),Z1800,Z1800⟩,⟨(R u38 Z2767 38),Z6106,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3619,(R Z6753 u68 68),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3639,(R (R Z6759 u68 68) u108 108),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4738,Z7236,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1814,(R Z5413 u86 86),Z1814,Z1814⟩,⟨Z2775,Z6122,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z221 65),Z3880,Z6892,(R u65 Z221 65)⟩,⟨Z1129,Z4882,(R Z7431 u116 116),Z1129⟩,⟨Z2029,(R Z5598 u96 96),Z2029,Z2029⟩,⟨(R u127 Z3049 127),Z6250,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z481 u42 42),Z4174,(R Z6996 u108 108),(R Z481 u42 42)⟩,⟨Z1341,Z5013,Z7641,Z1341⟩,⟨Z2250,Z5785,Z2250,Z2250⟩,⟨(R u110 Z3220 110),(R Z6483 u116 116),(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R Z694 u46 46),(R Z4470 u96 96),Z7110,(R Z694 u46 46)⟩,⟨Z1509,Z5155,Z7774,Z1509⟩,⟨(R u113 Z2536 113),(R Z5996 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3378,Z6626,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3722,(R Z6806 u68 68),(R u65 Z31 65)⟩,⟨(R u84 Z906 84),Z4767,Z7257,(R u84 Z906 84)⟩,⟨Z1832,Z5484,Z1832,Z1832⟩,⟨(R u127 Z2846 127),(R Z6158 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z275,Z4002,(R Z6914 u116 116),Z275⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4917,Z7462,(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u40 (R u38 Z2046 38) 40),(R Z5655 u96 96),(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨Z3091,Z6292,Z3091,Z3091⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4270 u86 86) u96 96),Z7025,(R u15 Z524 15)⟩,⟨Z1393,Z5045,(R Z7673 u108 108),Z1393⟩,⟨(R u110 Z2328 110),Z5837,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u127 Z3249 127),(R Z6516 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z714,(R Z4546 u96 96),Z7135,Z714⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5315 u86 86),(R (R Z7847 u108 108) u116 116),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2573 113),(R Z6028 u68 68),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3467,(R (R Z6680 u108 108) u116 116),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3767,(R Z6830 u68 68),(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4818 u90 90),Z7296,(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1886,(R Z5531 u90 90),Z1886,Z1886⟩,⟨(R u49 Z2932 49),Z6188,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z328 79),Z4064,Z6940,(R u79 Z328 79)⟩,⟨Z1260,Z4960,(R Z7575 u116 116),Z1260⟩,⟨(R u106 Z2119 106),(R Z5727 u96 96),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u63 Z3137 63),Z6348,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z581,Z4338,(R Z7048 u108 108),Z581⟩,⟨Z1430,(R Z5080 u86 86),(R Z7702 u116 116),Z1430⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5870,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3266 63),(R Z6550 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4586,Z7175,(R u79 Z744 79)⟩,⟨Z1659,(R Z5348 u86 86),Z1659,Z1659⟩,⟨(R u113 Z2635 113),Z6056,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3528,(R Z6714 u68 68),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3848,(R (R Z6860 u68 68) u116 116),(R u65 Z129 65)⟩,⟨(R Z1074 u86 86),(R Z4855 u96 96),Z7351,(R Z1074 u86 86)⟩,⟨(R u40 (R u38 Z1936 38) 40),(R Z5564 u90 90),(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨(R Z2986 u42 42),(R Z6216 u108 108),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z406,Z4116,Z6976,Z406⟩,⟨Z1296,Z4983,Z7604,Z1296⟩,⟨Z2197,Z5763,Z2197,Z2197⟩,⟨(R Z3198 u46 46),Z6443,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4418 u90 90),(R Z7077 u108 108),(R u15 Z634 15)⟩,⟨Z1492,Z5128,Z7739,Z1492⟩,⟨(R u49 Z2515 49),(R Z5962 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3318,(R Z6582 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z761 15),Z4698,Z7215,(R u15 Z761 15)⟩,⟨Z1770,(R Z5374 u86 86),Z1770,Z1770⟩,⟨(R u113 Z2731 113),(R Z6090 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3589,(R Z6738 u68 68),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,(R Z6768 u68 68),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4746,Z7242,(R u113 (R u65 Z847 65) 113)⟩,⟨(R u40 Z1819 40),(R Z5417 u86 86),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R Z2801 u86 86),Z6128,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z232 65),Z3903,Z6899,(R u65 Z232 65)⟩,⟨(R Z1151 u24 24),Z4894,(R Z7439 u108 108),(R Z1151 u24 24)⟩,⟨(R u40 (R u38 Z2034 38) 40),(R Z5605 u96 96),(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨(R u127 Z3057 127),Z6256,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z485 u42 42),Z4182,Z7001,(R Z485 u42 42)⟩,⟨Z1364,Z5018,Z7646,Z1364⟩,⟨Z2260,Z5823,Z2260,Z2260⟩,⟨Z3225,Z6490,Z3225,Z3225⟩⟩,⟨⟨Z702,Z4500,Z7117,Z702⟩,⟨Z1513,Z5169,(R Z7789 u108 108),Z1513⟩,⟨Z2541,(R Z6007 u68 68),Z2541,Z2541⟩,⟨Z3413,(R Z6655 u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3730,(R (R Z6813 u68 68) u108 108),(R u1 Z36 1)⟩,⟨Z935,(R Z4789 u86 86),Z7263,Z935⟩,⟨(R u40 Z1836 40),(R Z5509 u90 90),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2859,Z6163,Z2859,Z2859⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4012,Z6919,(R (R Z296 u86 86) u102 102)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z4938 u86 86) u90 90),Z7477,(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u40 Z2050 40),(R Z5662 u96 96),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z3101,Z6310,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z544 79),(R Z4294 u86 86),(R Z7030 u108 108),(R u79 Z544 79)⟩,⟨Z1398,Z5049,(R Z7685 u116 116),Z1398⟩,⟨(R u110 (R u106 Z2375 106) 110),Z5856,(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,⟨(R u127 Z3253 127),Z6526,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z718,Z4558,Z7144,Z718⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5329 u86 86) u90 90) u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2577 113),Z6034,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3493,(R Z6686 u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3793,(R (R Z6836 u68 68) u116 116),(R Z87 u68 68)⟩,⟨Z1025,(R Z4823 u90 90),Z7306,Z1025⟩,⟨Z1913,(R (R Z5539 u90 90) u96 96),Z1913,Z1913⟩,⟨(R u113 Z2947 113),Z6195,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4075,Z6945,(R u79 Z341 79)⟩,⟨(R Z1282 u90 90),(R Z4967 u90 90),Z7580,(R Z1282 u90 90)⟩,⟨(R u110 (R u106 Z2169 106) 110),(R Z5738 u96 96),(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨(R u127 Z3152 127),Z6408,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z594,Z4358,Z7053,Z594⟩,⟨Z1452,(R Z5085 u86 86),Z7711,Z1452⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5879,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3270 63),(R Z6559 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4636,Z7186,(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5353 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2658,Z6062,Z2658,Z2658⟩,⟨Z3540,(R Z6720 u68 68),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z163,Z3860,(R (R Z6876 u68 68) u108 108),Z163⟩,⟨Z1083,Z4860,Z7361,Z1083⟩,⟨(R (R u38 Z1949 38) u46 46),(R Z5575 u90 90),(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨Z2992,Z6226,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z424 1),(R Z4128 u86 86),Z6981,(R u1 Z424 1)⟩,⟨Z1300,Z4988,(R Z7620 u116 116),Z1300⟩,⟨Z2212,Z5767,Z2212,Z2212⟩,⟨(R Z3202 u46 46),Z6450,(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨(R u79 Z648 79),Z4424,Z7095,(R u79 Z648 79)⟩,⟨Z1496,Z5136,(R Z7745 u116 116),Z1496⟩,⟨(R u49 Z2524 49),(R Z5968 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3325,Z6596,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z765 15),Z4710,Z7219,(R u15 Z765 15)⟩,⟨Z1787,(R Z5379 u86 86),Z1787,Z1787⟩,⟨(R u113 Z2739 113),Z6095,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3596,(R (R Z6745 u68 68) u116 116),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3690,(R Z6783 u68 68),(R u65 Z23 65)⟩,⟨Z864,Z4750,Z7247,Z864⟩,⟨(R u40 Z1824 40),(R Z5430 u90 90),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6136,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z239 65),Z3976,Z6904,(R u65 Z239 65)⟩,⟨(R u88 Z1158 88),Z4900,Z7444,(R u88 Z1158 88)⟩,⟨(R u40 Z2038 40),Z5614,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z3068,(R Z6274 u108 108),Z3068,Z3068⟩⟩,⟨⟨Z496,(R Z4254 u86 86),Z7007,Z496⟩,⟨Z1371,Z5031,Z7651,Z1371⟩,⟨(R Z2264 u42 42),Z5828,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u63 Z3238 63),Z6496,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u110 Z706 110),(R Z4516 u96 96),(R Z7123 u108 108),(R u110 Z706 110)⟩,⟨Z1517,Z5180,Z7807,Z1517⟩,⟨(R u49 Z2545 49),(R (R Z6018 u68 68) u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3434,(R Z6664 u116 116),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3737,(R Z6819 u68 68),(R u1 Z40 1)⟩,⟨(R Z941 u20 20),(R Z4797 u86 86),Z7270,(R Z941 u20 20)⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),(R Z5518 u90 90),(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨(R u88 Z2900 88),Z6168,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z300,Z4034,Z6930,Z300⟩,⟨Z1239,(R Z4944 u86 86),(R Z7487 u116 116),Z1239⟩,⟨(R Z2104 u42 42),Z5704,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z3120 u108 108),Z6316,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4306 u86 86),Z7037,(R u79 Z555 79)⟩,⟨Z1406,Z5053,Z7691,Z1406⟩,⟨(R u110 (R u106 Z2381 106) 110),Z5860,(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,⟨(R u127 Z3257 127),Z6536,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4570,Z7151,(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5335 u86 86) u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2596 49),Z6040,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3500,(R Z6703 u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3800,(R (R Z6843 u68 68) u108 108),(R u1 Z91 1)⟩,⟨Z1037,Z4828,Z7330,Z1037⟩,⟨(R Z1922 u102 102),(R Z5545 u90 90),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2956 113),Z6202,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z349,Z4084,Z6962,Z349⟩,⟨Z1287,(R Z4973 u90 90),Z7587,Z1287⟩,⟨(R u110 (R u106 Z2179 106) 110),(R Z5743 u96 96),(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨(R u127 Z3163 127),Z6414,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4378 u90 90) u96 96),Z7060,(R Z614 u108 108)⟩,⟨Z1471,(R (R Z5104 u90 90) u96 96),(R Z7726 u108 108),Z1471⟩,⟨Z2454,(R Z5943 u116 116),Z2454,Z2454⟩,⟨(R u127 Z3291 127),Z6564,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4676,Z7191,(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5362 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2671 u20 20),Z6070,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3559,(R (R Z6728 u68 68) u116 116),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3864,(R Z6883 u68 68),(R Z167 u20 20)⟩,⟨Z1093,Z4865,Z7397,Z1093⟩,⟨Z1989,(R Z5581 u90 90),Z1989,Z1989⟩,⟨(R u106 Z3005 106),Z6231,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u65 Z440 65),Z4138,Z6986,(R u65 Z440 65)⟩,⟨Z1304,(R Z5002 u96 96),(R Z7626 u108 108),Z1304⟩,⟨(R Z2236 u108 108),Z5777,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3212,Z6456,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z659 79),Z4448,Z7101,(R u79 Z659 79)⟩,⟨Z1501,(R Z5144 u96 96),Z7757,Z1501⟩,⟨(R u113 Z2528 113),(R Z5982 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3351,(R Z6610 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z785 79),Z4724,Z7225,(R u79 Z785 79)⟩,⟨Z1797,(R Z5394 u86 86),Z1797,Z1797⟩,⟨Z2750,Z6100,Z2750,Z2750⟩,⟨Z3616,(R Z6749 u68 68),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3703,(R (R Z6788 u68 68) u108 108),(R u65 Z27 65)⟩,⟨(R Z886 u20 20),(R Z4757 u96 96),(R Z7252 u108 108),(R Z886 u20 20)⟩,⟨Z1828,Z5465,Z1828,Z1828⟩,⟨(R u63 Z2826 63),Z6148,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u38 Z262 38),Z3992,Z6908,(R u38 Z262 38)⟩,⟨(R u88 Z1165 88),(R Z4905 u86 86),(R Z7450 u116 116),(R u88 Z1165 88)⟩,⟨(R u40 (R u38 Z2042 38) 40),Z5647,(R u40 (R u38 Z2042 38) 40),(R u40 (R u38 Z2042 38) 40)⟩,⟨Z3085,Z6286,Z3085,Z3085⟩⟩,⟨⟨(R Z506 u90 90),(R Z4262 u86 86),(R Z7013 u116 116),(R Z506 u90 90)⟩,⟨Z1388,Z5035,Z7658,Z1388⟩,⟨(R Z2317 u46 46),Z5832,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u63 Z3242 63),Z6511,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u110 Z710 110),(R Z4538 u96 96),Z7128,(R u110 Z710 110)⟩,⟨Z1536,Z5189,(R Z7815 u116 116),Z1536⟩,⟨(R u49 Z2549 49),(R Z6023 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3458,Z6671,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3759,(R (R Z6826 u68 68) u116 116),(R u1 Z44 1)⟩,⟨(R u84 Z952 84),Z4809,(R Z7286 u108 108),(R u84 Z952 84)⟩,⟨(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116),(R Z5522 u90 90),(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116),(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116)⟩,⟨(R u49 Z2921 49),Z6176,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z315 15),Z4050,Z6935,(R u15 Z315 15)⟩,⟨Z1254,(R Z4950 u86 86),Z7569,Z1254⟩,⟨(R u106 Z2110 106),(R Z5713 u96 96),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3124,(R Z6338 u116 116),Z3124,Z3124⟩⟩,⟨⟨Z565,Z4322,Z7042,Z565⟩,⟨(R Z1415 u20 20),(R (R Z5074 u86 86) u90 90),Z7696,(R Z1415 u20 20)⟩,⟨(R u110 Z2390 110),Z5865,(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R u127 Z3261 127),Z6545,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4578,(R Z7170 u116 116),(R u15 Z739 15)⟩,⟨(R Z1628 u24 24),(R (R Z5339 u86 86) u90 90),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2610 49),Z6050,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3517,Z6710,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,(R (R Z6851 u68 68) u108 108),(R u1 Z104 1)⟩,⟨Z1063,Z4845,(R Z7338 u108 108),Z1063⟩,⟨(R u40 (R u38 Z1928 38) 40),(R Z5549 u90 90),(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨Z2969,Z6211,Z2969,Z2969⟩⟩,⟨⟨(R Z374 u24 24),Z4104,Z6971,(R Z374 u24 24)⟩,⟨Z1292,(R Z4978 u90 90),(R Z7594 u116 116),Z1292⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z5749 u96 96),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z3175,(R Z6432 u108 108),Z3175,Z3175⟩⟩,⟨⟨Z618,(R Z4404 u90 90),Z7067,Z618⟩,⟨Z1481,(R Z5113 u90 90),Z7733,Z1481⟩,⟨(R u49 Z2509 49),(R Z5955 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3296 127),Z6570,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4688,(R Z7197 u108 108),(R u79 Z757 79)⟩,⟨(R u106 Z1753 106),(R (R Z5369 u86 86) u96 96),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2706 49),Z6080,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3572,(R Z6733 u68 68),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3874,Z6888,(R u1 Z206 1)⟩,⟨(R Z1097 u24 24),Z4878,Z7423,(R Z1097 u24 24)⟩,⟨(R Z2024 u104 104),(R Z5585 u90 90),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3024 63),Z6242,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4148 u96 96),Z6991,(R u65 Z452 65)⟩,⟨Z1308,(R Z5008 u96 96),Z7633,Z1308⟩,⟨Z2241,Z5781,Z2241,Z2241⟩,⟨Z3216,(R Z6474 u108 108),Z3216,Z3216⟩⟩,⟨⟨Z679,Z4460,Z7106,Z679⟩,⟨Z1505,Z5149,(R Z7762 u108 108),Z1505⟩,⟨(R u113 Z2532 113),(R Z5990 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3357,(R Z6619 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z791 79),Z4732,Z7229,(R u79 Z791 79)⟩,⟨Z1808,(R Z5406 u86 86),Z1808,Z1808⟩,⟨Z2768,Z6108,Z2768,Z2768⟩,⟨Z3620,(R Z6754 u68 68),Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37452 ok37452)
