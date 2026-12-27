import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s39494 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178765) (lf 97860561813540) (lf 57349)) (node (lf 86441664369572614215221262) (lf 15033172035) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1613893) (lf 900805695434719260) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 945830694914506760) (lf 6912794663) (lf 6912794663))) (node (node (lf 79791760533807327459983364) (lf 3277113) (lf 1062942977796046890) (lf 79791760533807327459983364)) (node (lf 11745452171) (lf 131952335061104) (lf 11745452171) (lf 11745452171)) (node (lf 99740291233317385788735498) (lf 117660629778496) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177933) (lf 12819251250) (lf 16175177933) (lf 16175177933))) (node (node (lf 13892722831) (lf 3375457) (lf 1098979471933538360) (lf 13892722831)) (node (lf 33538661834789) (lf 927827290380009496) (lf 33538661834789) (lf 33538661834789)) (node (lf 16443400389) (lf 8043618184630142189620) (lf 16443400389) (lf 16443400389)) (node (lf 13724936103172250566708) (lf 127550328922200) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 14429642887) (lf 878307490117713936) (lf 15838576732) (lf 14429642887)) (node (lf 105565532897460) (lf 981897974504865816) (lf 105565532897460) (lf 105565532897460)) (node (lf 778331) (lf 9298167925027583557696) (lf 778331) (lf 778331)) (node (lf 114852675792889672121417788) (lf 6789203536828359393292) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1597575) (lf 3424537) (lf 5906071588) (lf 1597575)) (node (lf 4362346525) (lf 981883685752750132) (lf 4362346525) (lf 4362346525)) (node (lf 98531217821735768226848834) (lf 9298140883638609985564) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13282160193960349040712) (lf 1044940126306500620) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 5033271307) (lf 3547567) (lf 1062947375842558002) (lf 5033271307)) (node (lf 11142328850567594852390) (lf 7895909104260166680592) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 59928551710789) (lf 119860458373196) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175194319) (lf 1098983324787834936) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731940489) (lf 3309929) (lf 15838576700) (lf 9731940489)) (node (lf 93091568025198314593337380) (lf 15033171992) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804116164807) (lf 8043699249423435006004) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986667575) (lf 666607515668217864) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269787) (lf 117660831105048) (lf 1269787) (lf 1269787)) (node (lf 138001260044443) (lf 138546787581976) (lf 138001260044443) (lf 138001260044443)) (node (lf 843877) (lf 7896134317226884448332) (lf 843877) (lf 843877)) (node (lf 974911) (lf 115458116829196) (lf 974911) (lf 974911)))) (node (node (node (lf 4630814725) (lf 3227941) (lf 16375513124) (lf 4630814725)) (node (lf 319523) (lf 1008913531397734458) (lf 319523) (lf 319523)) (node (lf 8486466157489704943750) (lf 11677925422) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040960235) (lf 1098983322371915796) (lf 16040960235) (lf 16040960235))) (node (node (lf 15944059559947) (lf 3293515) (lf 101160975827000) (lf 15944059559947)) (node (lf 1581201) (lf 9664659472) (lf 1581201) (lf 1581201)) (node (lf 112713499443340) (lf 14630715482) (lf 112713499443340) (lf 112713499443340)) (node (lf 132507192107241) (lf 1044942878508122180) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161207443) (lf 3195253) (lf 127556503011396) (lf 14161207443)) (node (lf 93694038668630720082395158) (lf 1080962874132037656) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 66526963769369) (lf 864791192066850870) (lf 66526963769369) (lf 66526963769369)) (node (lf 113643749955258445145505848) (lf 828737104401334280) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 8043618171440365453450) (lf 927831143905607708) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11658630518499585720348) (lf 6862999529118679597084) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1892547) (lf 9298122896727891165262) (lf 1892547) (lf 1892547)) (node (lf 8658067569) (lf 97866467393556) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 9597689991) (lf 3440943) (lf 107763280150566) (lf 9597689991)) (node (lf 10847144912192639614982) (lf 918844286085726280) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 127556839325892) (lf 112162400469046) (lf 127556839325892) (lf 127556839325892)) (node (lf 68727060930637) (lf 129755190755364) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10537279629) (lf 3424599) (lf 111063023042616) (lf 10537279629)) (node (lf 133602945179827) (lf 7896125277042280857616) (lf 133602945179827) (lf 133602945179827)) (node (lf 8781650092016033906830) (lf 8265042160611307880494) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662547) (lf 1564764) (lf 16443662547) (lf 16443662547))) (node (node (lf 12147925139) (lf 3506557) (lf 1062958370959065158) (lf 12147925139)) (node (lf 9076653868811560468630) (lf 1135012667535654936) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555817037) (lf 900825486644019264) (lf 53332555817037) (lf 53332555817037)) (node (lf 16846250203) (lf 129751499767816) (lf 16846250203) (lf 16846250203))) (node (node (lf 86322065875085) (lf 12886237248) (lf 86322065875085) (lf 86322065875085)) (node (lf 11806492703664705601592) (lf 8264979100320919928860) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852564517) (lf 1135039055815180400) (lf 7852564517) (lf 7852564517)) (node (lf 3162371) (lf 9932865556) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 155655) (lf 3326221) (lf 882806686598234148) (lf 155655)) (node (lf 1564833) (lf 983075) (lf 1564833) (lf 1564833)) (node (lf 11953940559313576148996) (lf 8265060165114212745244) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638257831) (lf 1044940126038065160) (lf 15638257831) (lf 15638257831))) (node (node (lf 9740205143287027277828) (lf 3506491) (lf 11409260586) (lf 9740205143287027277828)) (node (lf 15771984011) (lf 819734300642705424) (lf 15771984011) (lf 15771984011)) (node (lf 129207314784459) (lf 12885884992) (lf 129207314784459) (lf 129207314784459)) (node (lf 16980484301) (lf 1044940128856637490) (lf 16980484301) (lf 16980484301))) (node (node (lf 13892706439) (lf 3490145) (lf 13153894460) (lf 13892706439)) (node (lf 64324987412517) (lf 85769960259608) (lf 64324987412517) (lf 64324987412517)) (node (lf 16376283332) (lf 7379562419573154644020) (lf 16376283332) (lf 16376283332)) (node (lf 16980549861) (lf 1099005865245966440) (lf 16980549861) (lf 16980549861))) (node (node (lf 48929945346057) (lf 1080953530431176720) (lf 134156257230956) (lf 48929945346057)) (node (lf 1531963) (lf 981902372551442456) (lf 1531963) (lf 1531963)) (node (lf 1827035) (lf 8855355999663247949896) (lf 1827035) (lf 1827035)) (node (lf 1153060609606975724) (lf 101164465455116) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1597587) (lf 3391773) (lf 134148203708452) (lf 1597587)) (node (lf 6509830169) (lf 864791194952532022) (lf 6509830169) (lf 6509830169)) (node (lf 98531217821735768159698950) (lf 1134992876326813724) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1080992019110461640) (lf 860280997248581652) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5033517067) (lf 3260741) (lf 909824987169898546) (lf 5033517067)) (node (lf 11745452175) (lf 95667175669776) (lf 11745452175) (lf 11745452175)) (node (lf 59928551710733) (lf 138552156323916) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040911023) (lf 778300) (lf 16040911023) (lf 16040911023))) (node (node (lf 1204243) (lf 3244397) (lf 127550328864828) (lf 1204243)) (node (lf 134702591025331) (lf 864786790262095896) (lf 134702591025331) (lf 134702591025331)) (node (lf 999917328870719638) (lf 7896134304032744914996) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577781943) (lf 828737101985251336) (lf 16577781943) (lf 16577781943))) (node (node (lf 6107144219) (lf 131952334995480) (lf 6107144219) (lf 6107144219)) (node (lf 1126004372998013082) (lf 102265050841116) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 876647) (lf 963882478497087564) (lf 876647) (lf 876647)) (node (lf 2105583) (lf 129751768203276) (lf 2105583) (lf 2105583)))) (node (node (node (lf 10000375941) (lf 3162407) (lf 134148203937828) (lf 10000375941)) (node (lf 1400995) (lf 918839888039215168) (lf 1400995) (lf 1400995)) (node (lf 40136939708425) (lf 105565196386356) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943819) (lf 12818284580) (lf 16040943819) (lf 16040943819))) (node (node (lf 42333143965709) (lf 3408207) (lf 1098979471933276216) (lf 42333143965709)) (node (lf 1466419) (lf 7527082309176361648144) (lf 1466419) (lf 1466419)) (node (lf 129756131000460) (lf 138553498501216) (lf 129756131000460) (lf 129756131000460)) (node (lf 17248952557) (lf 13289119814) (lf 17248952557) (lf 17248952557))) (node (node (lf 7748434236364146507923) (lf 3342709) (lf 107758314258500) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 900819985864507416) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 7527136375461634375738) (lf 1794139) (lf 1794139)) (node (lf 8389615707) (lf 1062924286098374664) (lf 8389615707) (lf 8389615707))) (node (node (lf 51129237069837) (lf 1008895937198424092) (lf 51129237069837) (lf 51129237069837)) (node (lf 11658900736126696718364) (lf 7600869292068403839004) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1925283) (lf 981902374564741206) (lf 1925283) (lf 1925283)) (node (lf 8658034785) (lf 101165002326036) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 11208351879) (lf 3162419) (lf 11140792358) (lf 11208351879)) (node (lf 127005875298439) (lf 1080976073842098252) (lf 127005875298439) (lf 127005875298439)) (node (lf 127556839325832) (lf 12214796342) (lf 127556839325832) (lf 127556839325832)) (node (lf 13429734148749317144652) (lf 1044926379995160614) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 112710479093893) (lf 3211609) (lf 12348751928) (lf 112710479093893)) (node (lf 133603213631667) (lf 963849493148254224) (lf 133603213631667) (lf 133603213631667)) (node (lf 63228026183699) (lf 963865985822670894) (lf 63228026183699) (lf 63228026183699)) (node (lf 16846315731) (lf 15570108511) (lf 16846315731) (lf 16846315731))) (node (node (lf 12147925125) (lf 3408255) (lf 129755928952906) (lf 12147925125)) (node (lf 66524279136309) (lf 1008916274136809496) (lf 66524279136309) (lf 66524279136309)) (node (lf 51133398229021) (lf 8043699256020504772672) (lf 51133398229021) (lf 51133398229021)) (node (lf 2072701) (lf 6789068428839538032652) (lf 2072701) (lf 2072701))) (node (node (lf 87971467575444) (lf 13422362691) (lf 87971467575444) (lf 87971467575444)) (node (lf 12953526433) (lf 7527136358968959959068) (lf 12953526433) (lf 12953526433)) (node (lf 15638241477) (lf 666607518017028104) (lf 15638241477) (lf 15638241477)) (node (lf 3227907) (lf 945837291514511380) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1106053) (lf 3490065) (lf 101160975794212) (lf 1106053)) (node (lf 1826971) (lf 16912769148) (lf 1826971) (lf 1826971)) (node (lf 15369576645) (lf 8043708243428550230044) (lf 15369576645) (lf 15369576645)) (node (lf 16577781927) (lf 860268902083624972) (lf 16577781927) (lf 16577781927))) (node (node (lf 900799099506311300) (lf 3277117) (lf 7231952437086679138354) (lf 900799099506311300)) (node (lf 1941675) (lf 981863889643962384) (lf 1941675) (lf 1941675)) (node (lf 129207314768011) (lf 117661166649416) (lf 129207314768011) (lf 129207314768011)) (node (lf 7584211047) (lf 909832140437930040) (lf 7584211047) (lf 7584211047))) (node (node (lf 9346855575561) (lf 3195235) (lf 1098986069003108412) (lf 9346855575561)) (node (lf 64325524332597) (lf 12214255640) (lf 64325524332597) (lf 64325524332597)) (node (lf 134154513055892) (lf 8855301945472603127860) (lf 134154513055892) (lf 134154513055892)) (node (lf 1135041812513980596) (lf 6789032397843495747592) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 48932092846101) (lf 107214061027352) (lf 48932092846101) (lf 48932092846101)) (node (lf 32439015923739) (lf 1135024762163740696) (lf 32439015923739) (lf 32439015923739)) (node (lf 12987084341976450695256) (lf 963880279473832008) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 139105000128748) (lf 8707691942095406694412) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 1409359877) (lf 3522845) (lf 13288128548) (lf 1409359877)) (node (lf 10805813393) (lf 107214598504502) (lf 10805813393) (lf 10805813393)) (node (lf 127008023060679) (lf 105564793733166) (lf 127008023060679) (lf 127008023060679)) (node (lf 131957033582792) (lf 12819005460) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 13624254603) (lf 3211591) (lf 127555295051826) (lf 13624254603)) (node (lf 16040452239) (lf 105562780467216) (lf 16040452239) (lf 16040452239)) (node (lf 59929625468941) (lf 138552290541646) (lf 59929625468941) (lf 59929625468941)) (node (lf 62129856946281) (lf 909834889686761540) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5570207763) (lf 3285391) (lf 1099005860212703292) (lf 5570207763)) (node (lf 134152768102578) (lf 819754091852234776) (lf 134152768102578) (lf 134152768102578)) (node (lf 53332287348809) (lf 8855419039062914973748) (lf 53332287348809) (lf 53332287348809)) (node (lf 66528306077785) (lf 9127100424) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10537361547) (lf 10469531676) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311931) (lf 113260167282716) (lf 68723839311931) (lf 68723839311931)) (node (lf 106994141370981130044981282) (lf 9298140910026889052236) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056383) (lf 8707908114877520871436) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1105927) (lf 3309863) (lf 97867675353126) (lf 1105927)) (node (lf 1315106069256880132) (lf 981891934036115520) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 57730333745221) (lf 117659824472116) (lf 57730333745221) (lf 57730333745221)) (node (lf 15772246187) (lf 1564708) (lf 15772246187) (lf 15772246187))) (node (node (lf 9887797112474236461066) (lf 3539279) (lf 7748515317645549535288) (lf 9887797112474236461066)) (node (lf 63225610002451) (lf 819734305072136208) (lf 63225610002451) (lf 63225610002451)) (node (lf 100949364644899552838074382) (lf 7084360467899201519662) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7986913395) (lf 13557555274) (lf 7986913395) (lf 7986913395))) (node (node (lf 83417800140907063963435012) (lf 3449251) (lf 9003056050843736145988) (lf 83417800140907063963435012)) (node (lf 135802102669479) (lf 981886979388424216) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003407855819) (lf 9298059835337991585850) (lf 138003407855819) (lf 138003407855819)) (node (lf 8255266907) (lf 8707745983091911983112) (lf 8255266907) (lf 8255266907))) (node (node (lf 51129237020685) (lf 11677319203) (lf 51129237020685) (lf 51129237020685)) (node (lf 516151) (lf 8855247889082935050268) (lf 516151) (lf 516151)) (node (lf 7315726437) (lf 1080981566367072342) (lf 7315726437) (lf 7315726437)) (node (lf 8657838145) (lf 81369766526996) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 13356032135) (lf 3391797) (lf 134151559610406) (lf 13356032135)) (node (lf 1035927981061849222) (lf 1008923977362178134) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 58829979623499) (lf 112162668904506) (lf 58829979623499) (lf 58829979623499)) (node (lf 139104396091627) (lf 12819185706) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1171471) (lf 3490139) (lf 134152767569976) (lf 1171471)) (node (lf 8929043885775664726162) (lf 1134986279257047056) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12470512453668770955282) (lf 7527091336166825705524) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2007157) (lf 16375513183) (lf 2007157) (lf 2007157))) (node (node (lf 1677910023) (lf 3539327) (lf 14093615186) (lf 1677910023)) (node (lf 35737953542169) (lf 927853678659469336) (lf 35737953542169) (lf 35737953542169)) (node (lf 68725987057693) (lf 7896134310629814681664) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889361469) (lf 76969840771084) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 270363) (lf 13690830915) (lf 270363) (lf 270363)) (node (lf 565315) (lf 864776898415689756) (lf 565315) (lf 565315)) (node (lf 1099008067021611204) (lf 860288693024784392) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3350935) (lf 1062930883168403476) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3277077) (lf 1098979471933243428) (lf 1597573)) (node (lf 8191210140627507527822) (lf 107214061633582) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1630279) (lf 8265105201110486532124) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 12818939916) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 109960827576452) (lf 3440961) (lf 8560118010396182773810) (lf 109960827576452)) (node (lf 1433647) (lf 85771570872336) (lf 1433647) (lf 1433647)) (node (lf 8634058123378647646346) (lf 13422755912) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7449927727) (lf 105015709204536) (lf 7449927727) (lf 7449927727))) (node (node (lf 1224996691971784712) (lf 3178857) (lf 14093533244) (lf 1224996691971784712)) (node (lf 33538661720085) (lf 13690830872) (lf 33538661720085) (lf 33538661720085)) (node (lf 48934106587159) (lf 8855337974269622157364) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121147479) (lf 630578720528236552) (lf 8121147479) (lf 8121147479))) (node (node (lf 84628054252200188107210772) (lf 107215269134360) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 94905178124558541550600218) (lf 1080987063388209176) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12987084341976450662432) (lf 8855446071655795523656) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1056879) (lf 76971720015884) (lf 1056879) (lf 1056879)))) (node (node (node (lf 2483134469) (lf 3490079) (lf 720932) (lf 2483134469)) (node (lf 15101075617) (lf 918841538850160698) (lf 15101075617) (lf 15101075617)) (node (lf 8486466157489772093634) (lf 117659421818926) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8255283307) (lf 81370236518420) (lf 8255283307) (lf 8255283307))) (node (node (lf 13624369291) (lf 3342663) (lf 882806686598266936) (lf 13624369291)) (node (lf 1433745) (lf 117657408552976) (lf 1433745) (lf 1433745)) (node (lf 112713566560397) (lf 14362280022) (lf 112713566560397) (lf 112713566560397)) (node (lf 1657386792662171752) (lf 945863686705791044) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10403094675) (lf 3482023) (lf 909834882774548548) (lf 10403094675)) (node (lf 31339772796967) (lf 927840484519739416) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106505241) (lf 9298239976024551850036) (lf 48934106505241) (lf 48934106505241)) (node (lf 113643749955258445950943320) (lf 97865662087176) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14698111123) (lf 864780749122306076) (lf 14698111123) (lf 14698111123)) (node (lf 35738221977629) (lf 131951865233436) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876163) (lf 1135019264605880396) (lf 1876163) (lf 1876163)) (node (lf 1958079) (lf 81370034765844) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4764803079) (lf 3244331) (lf 8707691956389057855526) (lf 4764803079)) (node (lf 56628540203047) (lf 1080971125838446656) (lf 56628540203047) (lf 56628540203047)) (node (lf 128106595147973) (lf 12080578612) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129722712141) (lf 12818513956) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 112709673787531) (lf 3277139) (lf 8707746009480191049784) (lf 112709673787531)) (node (lf 92487031301390908245950482) (lf 864770301345923088) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1071978770998051014) (lf 7379562416274619760686) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8255332403) (lf 14093639762) (lf 8255332403) (lf 8255332403))) (node (node (lf 10182836931262867980292) (lf 3219847) (lf 129755660517446) (lf 10182836931262867980292)) (node (lf 7010591510958326464662) (lf 927847081589604376) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 999919527894007962) (lf 9298167921729048674362) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 16980599003) (lf 115457848393736) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127537679366701088780) (lf 12080144436) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564855) (lf 819740902141902876) (lf 1564855) (lf 1564855)) (node (lf 7852630117) (lf 1135026961187274842) (lf 7852630117) (lf 7852630117)) (node (lf 17248952545) (lf 111060607123476) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 40133315338247) (lf 3424567) (lf 101166478721066) (lf 40133315338247)) (node (lf 10994736881380318601250) (lf 119859854639194) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 99740291233317385855918146) (lf 138550948364346) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 15906726093) (lf 860288695843356722) (lf 15906726093) (lf 15906726093))) (node (node (lf 5301739535) (lf 3277149) (lf 1044936275599753272) (lf 5301739535)) (node (lf 33538930286643) (lf 837755296490422296) (lf 33538930286643) (lf 33538930286643)) (node (lf 16309248211) (lf 819754096281436212) (lf 16309248211) (lf 16309248211)) (node (lf 112434676557187077582389300) (lf 1044950569250971730) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 5838921751) (lf 9663963152) (lf 15570108504) (lf 5838921751)) (node (lf 11511308765289750364184) (lf 1080976068271767576) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 12839492374438441861148) (lf 981890279936835648) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 68726792364093) (lf 1062926485121433612) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 221199) (lf 14362001475) (lf 221199) (lf 221199)) (node (lf 1614019) (lf 7896107269240841109532) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 891817738707189768) (lf 7047274567) (lf 7047274567)) (node (lf 3211529) (lf 93462515236900) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 90117) (lf 3244301) (lf 11945787428) (lf 90117)) (node (lf 1319067) (lf 16107044899) (lf 1319067) (lf 1319067)) (node (lf 11953940561512800755778) (lf 9298059818845317169180) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16040927463) (lf 105012487979016) (lf 16040927463) (lf 16040927463))) (node (node (lf 9740205138888510980100) (lf 3359035) (lf 107763548586026) (lf 9740205138888510980100)) (node (lf 15772016811) (lf 702640708586242064) (lf 15772016811) (lf 15772016811)) (node (lf 120410416455883) (lf 119859653066816) (lf 120410416455883) (lf 120410416455883)) (node (lf 139104127590605) (lf 11946156082) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11745222795) (lf 3408225) (lf 8707908139066776682552) (lf 11745222795)) (node (lf 33538661834773) (lf 963856087935844376) (lf 33538661834773) (lf 33538661834773)) (node (lf 14161584277) (lf 8264979113515059462196) (lf 14161584277) (lf 14161584277)) (node (lf 16980549875) (lf 134153237332056) (lf 16980549875) (lf 16980549875))) (node (node (lf 14429905047) (lf 918823943845543952) (lf 16375513180) (lf 14429905047)) (node (lf 12416630964) (lf 1008919572671741976) (lf 12416630964) (lf 12416630964)) (node (lf 778327) (lf 1135012667536113728) (lf 778327) (lf 778327)) (node (lf 114852675792886373586534460) (lf 97865930522636) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1204363) (lf 3490073) (lf 6174507044) (lf 1204363)) (node (lf 6509830173) (lf 1008905283517022260) (lf 6509830173) (lf 6509830173)) (node (lf 98530627489893313900199942) (lf 8855446047466539712540) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282196222757368004680) (lf 1098983321835044876) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 2885804043) (lf 3178821) (lf 1098976173398392882) (lf 2885804043)) (node (lf 11142328850567594852366) (lf 8264843985735028801552) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 42336231399437) (lf 123158993305676) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943823) (lf 107764957872188) (lf 16040943823) (lf 16040943823))) (node (node (lf 10805715085) (lf 3342697) (lf 16375513148) (lf 10805715085)) (node (lf 93091568025198314593337364) (lf 16107044888) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 118211661586583) (lf 8265060178308352278580) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880279) (lf 7231790284410349322248) (lf 16577880279) (lf 16577880279))) (node (node (lf 1946378259) (lf 119859854393368) (lf 1946378259) (lf 1946378259)) (node (lf 855786745484361882) (lf 95667980976156) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 876645) (lf 927853681478058060) (lf 876645) (lf 876645)) (node (lf 115457138689183988937637950) (lf 9395961868) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 9463472261) (lf 3260709) (lf 6174736420) (lf 9463472261)) (node (lf 352291) (lf 1080966176089964602) (lf 352291) (lf 352291)) (node (lf 1646665) (lf 138550143057966) (lf 1646665) (lf 1646665)) (node (lf 16846266603) (lf 105014769303588) (lf 16846266603) (lf 16846266603))) (node (node (lf 42332338626571) (lf 3375437) (lf 101161244262456) (lf 42332338626571)) (node (lf 1974465) (lf 138548129792016) (lf 1974465) (lf 1974465)) (node (lf 1062962225558880396) (lf 138553095848026) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175194349) (lf 1062957277017636932) (lf 16175194349) (lf 16175194349))) (node (node (lf 12013756563) (lf 3228021) (lf 129755526299716) (lf 12013756563)) (node (lf 93696104730989123407855654) (lf 98964099989528) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526426767385) (lf 7896107283534492270646) (lf 66526426767385) (lf 66526426767385)) (node (lf 113643749955257345633878072) (lf 882780298319200264) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1286173) (lf 963877533110681628) (lf 1286173) (lf 1286173)) (node (lf 11658900736126696767540) (lf 7084360458003596869660) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1892515) (lf 981897976518230094) (lf 1892515) (lf 1892515)) (node (lf 8658067553) (lf 9002812830075578630164) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 10134560903) (lf 3457327) (lf 108862791794726) (lf 10134560903)) (node (lf 100617059360903) (lf 109964249989192) (lf 100617059360903) (lf 100617059360903)) (node (lf 110514207752328) (lf 119858981978166) (lf 110514207752328) (lf 110514207752328)) (node (lf 68726792429645) (lf 129749620613156) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 112710479126669) (lf 3490135) (lf 909828285704781880) (lf 112710479126669)) (node (lf 102816485367955) (lf 918813496874467344) (lf 102816485367955) (lf 102816485367955)) (node (lf 1728595) (lf 8265069182209072152622) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 778332) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516339626117) (lf 3539325) (lf 13556711498) (lf 99516339626117)) (node (lf 1515577) (lf 918844280247222296) (lf 1515577) (lf 1515577)) (node (lf 68725987057755) (lf 9298059838636526469184) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846250171) (lf 134149546344456) (lf 16846250171) (lf 16846250171))) (node (node (lf 88521223348365) (lf 12885450816) (lf 88521223348365) (lf 88521223348365)) (node (lf 96718788228421268288241696) (lf 837755300651417628) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6778560549) (lf 12818571300) (lf 6778560549) (lf 6778560549)) (node (lf 3187075) (lf 127553281785876) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 155659) (lf 3375377) (lf 891813885987192868) (lf 155659)) (node (lf 1269911) (lf 1335416) (lf 1269911) (lf 1269911)) (node (lf 11953940561512599404548) (lf 918820093944234012) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040911047) (lf 1044909887320743944) (lf 16040911047) (lf 16040911047))) (node (node (lf 110510650499207) (lf 3522875) (lf 127554758180906) (lf 110510650499207)) (node (lf 129205167055019) (lf 864770297587499024) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410282221707) (lf 138551351017536) (lf 120410282221707) (lf 120410282221707)) (node (lf 9298240007368016167116) (lf 1062954527366152242) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13892968591) (lf 3514795) (lf 107758045659196) (lf 13892968591)) (node (lf 64324987412501) (lf 1134992876326060056) (lf 64324987412501) (lf 64324987412501)) (node (lf 14094467220) (lf 7527136372163099492404) (lf 14094467220) (lf 14094467220)) (node (lf 139104664461493) (lf 1099008064269221996) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 18143619751945) (lf 286744) (lf 115454895652946) (lf 18143619751945)) (node (lf 33539064487979) (lf 1008923970718318616) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827031) (lf 918844283200045128) (lf 1827031) (lf 1827031)) (node (lf 1153060609606975724) (lf 828739303156154380) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 7158066364012550996100) (lf 3440925) (lf 13153894436) (lf 7158066364012550996100)) (node (lf 4362346513) (lf 878307492667850806) (lf 4362346513) (lf 4362346513)) (node (lf 118211393167559) (lf 98967723868206) (lf 118211393167559) (lf 118211393167559)) (node (lf 131957033582820) (lf 860285395295158292) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 9597722763) (lf 3293509) (lf 115460666966066) (lf 9597722763)) (node (lf 16040452267) (lf 98965710602256) (lf 16040452267) (lf 16040452267)) (node (lf 59929625468997) (lf 123159127523406) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040714415) (lf 12818513980) (lf 16040714415) (lf 16040714415))) (node (node (lf 1543675923) (lf 3260781) (lf 129749620555836) (lf 1543675923)) (node (lf 134702322573461) (lf 963865983540641816) (lf 134702322573461) (lf 134702322573461)) (node (lf 1108007568553951382) (lf 8265105214304626065460) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577650871) (lf 74770817515528) (lf 16577650871) (lf 16577650871))) (node (node (lf 3959644179) (lf 13087211544) (lf 3959644179) (lf 3959644179)) (node (lf 9224227823600260169882) (lf 105563585773596) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942183) (lf 9298122895628379537484) (lf 942183) (lf 942183)) (node (lf 2105535) (lf 134149814779916) (lf 2105535) (lf 2105535)))) (node (node (node (lf 13221601413) (lf 3211559) (lf 1062977062656868388) (lf 13221601413)) (node (lf 1466531) (lf 918841539252813888) (lf 1466531) (lf 1466531)) (node (lf 57730333745223) (lf 109963242962996) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040943787) (lf 107764957872164) (lf 16040943787) (lf 16040943787))) (node (node (lf 9887580933094851559428) (lf 3440975) (lf 7305793459875714990136) (lf 9887580933094851559428)) (node (lf 32439284441139) (lf 8264952072126085890064) (lf 32439284441139) (lf 32439284441139)) (node (lf 1695823) (lf 16107110512) (lf 1695823) (lf 1695823)) (node (lf 17248952553) (lf 13288333382) (lf 17248952553) (lf 17248952553))) (node (node (lf 1220629) (lf 3252619) (lf 1044942872669519940) (lf 1220629)) (node (lf 101717107957911) (lf 918834384642424856) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398278219) (lf 7896071256936496496698) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615675) (lf 7305793433487435923464) (lf 8389615675) (lf 8389615675))) (node (node (lf 51131384569883) (lf 1008913529384468508) (lf 51131384569883) (lf 51131384569883)) (node (lf 1564735) (lf 7896017197248293535772) (lf 1564735) (lf 1564735)) (node (lf 1990851) (lf 8855446079352376918102) (lf 1990851) (lf 1990851)) (node (lf 8658034753) (lf 828743701471100948) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13355835527) (lf 3227955) (lf 11140825126) (lf 13355835527)) (node (lf 819750800901554310) (lf 1135019269370642508) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 127556839309448) (lf 138550679928886) (lf 127556839309448) (lf 127556839309448)) (node (lf 13429788193594314408012) (lf 860288695306485802) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 13758472325) (lf 3277145) (lf 12348784696) (lf 13758472325)) (node (lf 133603213598867) (lf 9298122862643030704144) (lf 133603213598867) (lf 133603213598867)) (node (lf 12470512453668972421186) (lf 1008901982096457774) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16846315699) (lf 15839256684) (lf 16846315699) (lf 16846315699))) (node (node (lf 810733704834072708) (lf 3441023) (lf 134153975529546) (lf 810733704834072708)) (node (lf 35737953558553) (lf 1080973869248479256) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718605853) (lf 8265060184905422045248) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732084845) (lf 81373255860236) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 87971467575436) (lf 13423370312) (lf 87971467575436) (lf 87971467575436)) (node (lf 17248559289) (lf 7896071240443822080028) (lf 17248559289) (lf 17248559289)) (node (lf 16443613413) (lf 105012487553032) (lf 16443613413) (lf 16443613413)) (node (lf 3285391) (lf 81370035191828) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 3522833) (lf 101161244229668) (lf 1138821)) (node (lf 1237135) (lf 16912449603) (lf 1237135) (lf 1237135)) (node (lf 13490495621) (lf 8265069172313467502620) (lf 13490495621) (lf 13490495621)) (node (lf 15503777959) (lf 860288693293219852) (lf 15503777959) (lf 15503777959))) (node (node (lf 900799099506311300) (lf 3350935) (lf 101167015591986) (lf 900799099506311300)) (node (lf 15906201741) (lf 1008885487810838544) (lf 15906201741) (lf 15906201741)) (node (lf 8634058124478226456770) (lf 119860189937736) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7584211023) (lf 12819300408) (lf 7584211023) (lf 7584211023))) (node (node (lf 10035172900632860393480) (lf 3228003) (lf 13288128572) (lf 10035172900632860393480)) (node (lf 31339638464533) (lf 12482723864) (lf 31339638464533) (lf 31339638464533)) (node (lf 16376168596) (lf 864790092555223092) (lf 16376168596) (lf 16376168596)) (node (lf 2023543) (lf 630578718649188360) (lf 2023543) (lf 2023543))) (node (node (lf 48932092846089) (lf 107214463729688) (lf 48932092846089) (lf 48932092846089)) (node (lf 67623924949035) (lf 1008926169741606936) (lf 67623924949035) (lf 67623924949035)) (node (lf 12986944728738600517664) (lf 8265123239698251857992) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 140754468897004) (lf 9002839847275296391180) (lf 140754468897004) (lf 140754468897004)))) (node (node (node (lf 2483101701) (lf 3359007) (lf 108857557303332) (lf 2483101701)) (node (lf 12953329821) (lf 864793393975787578) (lf 12953329821) (lf 12953329821)) (node (lf 118210990497927) (lf 109962840309806) (lf 118210990497927) (lf 118210990497927)) (node (lf 131957033566408) (lf 9932890132) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 11476787339) (lf 3227975) (lf 134152364916786) (lf 11476787339)) (node (lf 131403384971431) (lf 109960827043856) (lf 131403384971431) (lf 131403384971431)) (node (lf 12249052438445024641036) (lf 119861129461846) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 70926084186217) (lf 13153894463) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5570224147) (lf 3375473) (lf 108864805060676) (lf 5570224147)) (node (lf 134152566751380) (lf 864790088797028376) (lf 134152566751380) (lf 134152566751380)) (node (lf 66526963769431) (lf 9298140896832749518900) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528306077753) (lf 74772696563720) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12550643867) (lf 810737553593761820) (lf 12550643867) (lf 12550643867)) (node (lf 33539064504349) (lf 117658213859356) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892581) (lf 1008918474770874444) (lf 1892581) (lf 1892581)) (node (lf 2023663) (lf 81367887282196) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1006706695) (lf 3326247) (lf 7231952430489609371686) (lf 1006706695)) (node (lf 10773348927598900822020) (lf 1008911880586788928) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 48933166948361) (lf 119858847760436) (lf 48933166948361) (lf 48933166948361)) (node (lf 9224444023324234301610) (lf 778276) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9887797112474035109892) (lf 3162451) (lf 882806687940509752) (lf 9887797112474035109892)) (node (lf 63225878437907) (lf 7527136352371890192400) (lf 63225878437907) (lf 63225878437907)) (node (lf 131405532717255) (lf 7527082325669036064814) (lf 131405532717255) (lf 131405532717255)) (node (lf 7852679251) (lf 13556768842) (lf 7852679251) (lf 7852679251))) (node (node (lf 10182728842672787832836) (lf 3506553) (lf 13288276038) (lf 10182728842672787832836)) (node (lf 135802102669463) (lf 1135009369000722456) (lf 135802102669463) (lf 135802102669463)) (node (lf 120410684874907) (lf 8265060181606887161914) (lf 120410684874907) (lf 120410684874907)) (node (lf 8255135803) (lf 108860778528776) (lf 8255135803) (lf 8255135803))) (node (node (lf 51131384569877) (lf 11678277678) (lf 51131384569877) (lf 51131384569877)) (node (lf 516143) (lf 9297969746852769595420) (lf 516143) (lf 516143)) (node (lf 7852597349) (lf 1135024762164019286) (lf 7852597349) (lf 7852597349)) (node (lf 17249050865) (lf 1098959680723976212) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 7305658333200028598407) (lf 3424565) (lf 801734196187250730) (lf 7305658333200028598407)) (node (lf 8486322024707295297670) (lf 117660831383638) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 50032947060747) (lf 123157785346106) (lf 50032947060747) (lf 50032947060747)) (node (lf 16175177963) (lf 11409285162) (lf 16175177963) (lf 16175177963))) (node (node (lf 1140973579) (lf 3539291) (lf 945857082723811384) (lf 1140973579)) (node (lf 8929061900174174208146) (lf 10469212184) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14698602707) (lf 8043600170231632674868) (lf 14698602707) (lf 14698602707)) (node (lf 68727597867123) (lf 115461539430482) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3691192343) (lf 89620667195420) (lf 127557442535506) (lf 3691192343)) (node (lf 66524816023605) (lf 963882476215304216) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725718491165) (lf 927847084408291392) (lf 68725718491165) (lf 68725718491165)) (node (lf 68727329366109) (lf 9395535884) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 270359) (lf 13825761358) (lf 270359) (lf 270359)) (node (lf 581699) (lf 9298023790048298139676) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 105012487749640) (lf 1892455) (lf 1892455)) (node (lf 3482023) (lf 828753594659684388) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138823) (lf 3293461) (lf 107756703416356) (lf 1138823)) (node (lf 1318945) (lf 837768497676632116) (lf 1318945) (lf 1318945)) (node (lf 47834058006599) (lf 963856090218020892) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642341) (lf 9396019212) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1138699) (lf 3473729) (lf 9002839868166017318962) (lf 1138699)) (node (lf 25841409253391) (lf 6641530507245635469328) (lf 25841409253391) (lf 25841409253391)) (node (lf 8634058124478159274122) (lf 138551887888456) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449731119) (lf 105015709237304) (lf 7449731119) (lf 7449731119))) (node (node (lf 1224996691971768328) (lf 3211625) (lf 720956) (lf 1224996691971768328)) (node (lf 64325524299813) (lf 13825064984) (lf 64325524299813) (lf 64325524299813)) (node (lf 47834326425623) (lf 9298059832039456702516) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147447) (lf 630578720796672008) (lf 8121147447) (lf 8121147447))) (node (node (lf 84628054252196339615170568) (lf 109964249595928) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 102816351084699) (lf 123153356161048) (lf 102816351084699) (lf 102816351084699)) (node (lf 17181712606) (lf 1008916275747618888) (lf 17181712606) (lf 17181712606)) (node (lf 1007735) (lf 107761535320076) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4630618117) (lf 3522847) (lf 753700) (lf 4630618117)) (node (lf 1008911880453062800) (lf 927843788759089210) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 7896134315035445444742) (lf 119858445107246) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315742795) (lf 1044940126843371540) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624500363) (lf 3162443) (lf 909828284765143096) (lf 13624500363)) (node (lf 1974447) (lf 119856431841296) (lf 1974447) (lf 1974447)) (node (lf 130305886871693) (lf 138552827412566) (lf 130305886871693) (lf 130305886871693)) (node (lf 1657395039200723052) (lf 107764958036036) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 12013707411) (lf 3506545) (lf 115461874925636) (lf 12013707411)) (node (lf 65424767508531) (lf 963869282075574296) (lf 65424767508531) (lf 65424767508531)) (node (lf 66526426882073) (lf 7527109351664846848054) (lf 66526426882073) (lf 66526426882073)) (node (lf 113643749955258445950943288) (lf 7231952413996934955016) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12550627467) (lf 878307490923020316) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311925) (lf 10469965852) (lf 68723839311925) (lf 68723839311925)) (node (lf 1876131) (lf 8043744299713359953998) (lf 1876131) (lf 1876131)) (node (lf 9445859000902036996286) (lf 91269397528596) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 2617368583) (lf 3260715) (lf 891803990382575654) (lf 2617368583)) (node (lf 10846928735012479320070) (lf 107215269593152) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 110514274869385) (lf 138550545711156) (lf 110514274869385) (lf 110514274869385)) (node (lf 68726792478797) (lf 12818546724) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10537246859) (lf 3293523) (lf 9002893914660080746552) (lf 10537246859)) (node (lf 92487031319405306755432466) (lf 9298023783451228373008) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 999912930287337614) (lf 7896071250339426730030) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7718199347) (lf 1564760) (lf 7718199347) (lf 7718199347))) (node (node (lf 10182836931263069331460) (lf 3375485) (lf 134153707094086) (lf 10182836931263069331460)) (node (lf 9076653869361651925158) (lf 981890277923356696) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126021967331868826) (lf 1135009369001230394) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16980598971) (lf 9127526408) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127663781805736280084) (lf 12215148598) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564847) (lf 7084387479601361141788) (lf 1564847) (lf 1564847)) (node (lf 7315693637) (lf 1080987063925211232) (lf 7315693637) (lf 7315693637)) (node (lf 17248952513) (lf 909808494495481876) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13745036271621) (lf 3473719) (lf 828755795830571050) (lf 13745036271621)) (node (lf 10994736874783047434250) (lf 1135026965952036954) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 99739700883462732043010058) (lf 109964048269376) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175177957) (lf 105015306321970) (lf 16175177957) (lf 16175177957))) (node (node (lf 5301985295) (lf 3293533) (lf 1062950674377670712) (lf 5301985295)) (node (lf 31339638579237) (lf 864776894657298456) (lf 31339638579237) (lf 31339638579237)) (node (lf 14698569875) (lf 7379535397975390371892) (lf 14698569875) (lf 14698569875)) (node (lf 13724936103172250681396) (lf 1098993770618060882) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 12282159251) (lf 10939924496) (lf 15838576728) (lf 12282159251)) (node (lf 106115288719541) (lf 112158239719448) (lf 106115288719541) (lf 106115288719541)) (node (lf 12839492372788972978204) (lf 9298140903429819285568) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 114852675792889672658419804) (lf 91268860657676) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 778267) (lf 14631067738) (lf 778267) (lf 778267)) (node (lf 1630403) (lf 8043681221830785957916) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 909832137216704520) (lf 7047274535) (lf 7047274535)) (node (lf 3227913) (lf 909820588183601188) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 155653) (lf 3260685) (lf 1098976173398310948) (lf 155653)) (node (lf 1319063) (lf 16107462768) (lf 1319063) (lf 1319063)) (node (lf 11953832472922519257092) (lf 7896125283639350624284) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16577798375) (lf 74773166751752) (lf 16577798375) (lf 16577798375))) (node (node (lf 9740205143286557491204) (lf 3391803) (lf 111062083518506) (lf 9740205143286557491204)) (node (lf 12550758539) (lf 9663873040) (lf 12550758539) (lf 12550758539)) (node (lf 129206509478091) (lf 123158187999296) (lf 129206509478091) (lf 129206509478091)) (node (lf 16980484325) (lf 105015306551346) (lf 16980484325) (lf 16980484325))) (node (node (lf 13892706443) (lf 3440993) (lf 9003074058645175894072) (lf 13892706443)) (node (lf 64325524299827) (lf 981870486713761816) (lf 64325524299827) (lf 64325524299827)) (node (lf 16443400341) (lf 8855274923874838855732) (lf 16443400341) (lf 16443400341)) (node (lf 139104664576181) (lf 134153237332060) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 963870385950048390) (lf 918841536031588368) (lf 129757942218856) (lf 963870385950048390)) (node (lf 12886417590) (lf 113257751363608) (lf 12886417590) (lf 12886417590)) (node (lf 778319) (lf 8043699260418551283784) (lf 778319) (lf 778319)) (node (lf 139105067245805) (lf 828739301277106188) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1335435) (lf 3522841) (lf 127550328635428) (lf 1335435)) (node (lf 2214797329) (lf 1080962877555081268) (lf 2214797329) (lf 2214797329)) (node (lf 98531217785703672605851654) (lf 1008892086491807772) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789404873) (lf 105013292859412) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5033287691) (lf 3195205) (lf 107764085456946) (lf 5033287691)) (node (lf 11142328850567594819598) (lf 702640714760290320) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59929625469003) (lf 131955086458956) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040943791) (lf 108864469516348) (lf 16040943791) (lf 16040943791))) (node (node (lf 10805715081) (lf 3178861) (lf 115454627168316) (lf 10805715081)) (node (lf 93091568007182266614972436) (lf 983064) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 135804116066455) (lf 8855355988668131672116) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880247) (lf 81372987424776) (lf 16577880247) (lf 16577880247))) (node (node (lf 1946378251) (lf 123156241842200) (lf 1946378251) (lf 1946378251)) (node (lf 1126004372998078634) (lf 98966515908636) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 942181) (lf 8265105227498765598796) (lf 942181) (lf 942181)) (node (lf 2105595) (lf 9395994636) (lf 2105595) (lf 2105595)))) (node (node (node (lf 10000343173) (lf 3309861) (lf 127550328864804) (lf 10000343173)) (node (lf 417827) (lf 107214866939962) (lf 417827) (lf 417827)) (node (lf 48933166964805) (lf 100067638165556) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906726091) (lf 105015306240036) (lf 15906726091) (lf 15906726091))) (node (node (lf 15944059559941) (lf 3391821) (lf 1044936275599523896) (lf 15944059559941)) (node (lf 1974417) (lf 7084360451406527102992) (lf 1974417) (lf 1974417)) (node (lf 129756131049612) (lf 131956428636256) (lf 129756131049612) (lf 129756131049612)) (node (lf 16175194345) (lf 1098986074036666436) (lf 16175194345) (lf 16175194345))) (node (node (lf 14161240211) (lf 3277173) (lf 134153572876356) (lf 14161240211)) (node (lf 93696104730989123407855638) (lf 1135006070465789976) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691900407449987498056) (lf 918834387595395126) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2056315) (lf 9127297032) (lf 2056315) (lf 2056315))) (node (node (lf 15944730714125) (lf 981874339434151964) (lf 15944730714125) (lf 15944730714125)) (node (lf 11658900736126696767516) (lf 7379508363183486566428) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1990891) (lf 1008919574282502222) (lf 1990891) (lf 1990891)) (node (lf 8658067521) (lf 828743699323617300) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 11208302727) (lf 3506479) (lf 111061815083046) (lf 11208302727)) (node (lf 127005875364007) (lf 981896882039767116) (lf 127005875364007) (lf 127005875364007)) (node (lf 1044945627757707400) (lf 123157516910646) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 110016824881924623630630988) (lf 134153237332004) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 13758505101) (lf 3539287) (lf 909828285973217336) (lf 13758505101)) (node (lf 133603213615283) (lf 8043744265628499492880) (lf 133603213615283) (lf 133603213615283)) (node (lf 63228026216531) (lf 927837188803641390) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880275) (lf 15570108479) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537312389) (lf 3359103) (lf 13556744266) (lf 10537312389)) (node (lf 35737953558581) (lf 963880277192015896) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332555816989) (lf 7600977398250670227520) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846119099) (lf 1044909887320686600) (lf 16846119099) (lf 16846119099))) (node (node (lf 720662262378037388) (lf 13087801408) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11806492703664705601568) (lf 9297996768450533867548) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15906709733) (lf 127556167467103) (lf 15906709733) (lf 15906709733)) (node (lf 3195139) (lf 129752305074196) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 548875) (lf 3408145) (lf 12348489764) (lf 548875)) (node (lf 1269903) (lf 983107) (lf 1269903) (lf 1269903)) (node (lf 13758963909) (lf 9298077833243826683932) (lf 13758963909) (lf 13758963909)) (node (lf 16040911015) (lf 1062954524547579912) (lf 16040911015) (lf 16040911015))) (node (node (lf 110510650499205) (lf 3178813) (lf 93464663097386) (lf 110510650499205)) (node (lf 8633913991695749628042) (lf 918813493921251344) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129207314800843) (lf 112163608428616) (lf 129207314800843) (lf 129207314800843)) (node (lf 1957999) (lf 105015708975160) (lf 1957999) (lf 1957999))) (node (node (lf 7600842263877932630150) (lf 3539297) (lf 107758314094652) (lf 7600842263877932630150)) (node (lf 33538930286629) (lf 11677319192) (lf 33538930286629) (lf 33538930286629)) (node (lf 16376283284) (lf 8043645206227906461748) (lf 16376283284) (lf 16376283284)) (node (lf 16980549813) (lf 5460866824533992112136) (lf 16980549813) (lf 16980549813))) (node (node (lf 31337759285257) (lf 1335320) (lf 129749620588632) (lf 31337759285257)) (node (lf 33539064422427) (lf 1080981565829988376) (lf 33539064422427) (lf 33539064422427)) (node (lf 1827023) (lf 9298077857433082495048) (lf 1827023) (lf 1827023)) (node (lf 140754468946164) (lf 828739303424589836) (lf 140754468946164) (lf 140754468946164)))) (node (node (node (lf 1089541) (lf 3473693) (lf 1044942872669356068) (lf 1089541)) (node (lf 6509830161) (lf 1008906383028650038) (lf 6509830161) (lf 6509830161)) (node (lf 127007486189767) (lf 100067235512366) (lf 127007486189767) (lf 127007486189767)) (node (lf 1080992019110461640) (lf 105013293056020) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10403029131) (lf 3342661) (lf 11946098738) (lf 10403029131)) (node (lf 11745419407) (lf 100065222246416) (lf 11745419407) (lf 11745419407)) (node (lf 51132458639373) (lf 131955220676686) (lf 51132458639373) (lf 51132458639373)) (node (lf 8855513644349823500462) (lf 127556167467068) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1812111379) (lf 3309933) (lf 134148203937852) (lf 1812111379)) (node (lf 134702591025301) (lf 1008901980485435416) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108007568553853078) (lf 8855401024664405458996) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1112522164304265398) (lf 882780298319003656) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 6107389979) (lf 10469269532) (lf 6107389979) (lf 6107389979)) (node (lf 35738222026805) (lf 109961632350236) (lf 35738222026805) (lf 35738222026805)) (node (lf 942187) (lf 8265123241897275113548) (lf 942187) (lf 942187)) (node (lf 2056439) (lf 76971988680716) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13221666949) (lf 3227943) (lf 1099005860212703268) (lf 13221666949)) (node (lf 1315079680977813508) (lf 927848738507571264) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 48933166964745) (lf 112162266251316) (lf 48933166964745) (lf 48933166964745)) (node (lf 16846250187) (lf 108864469516324) (lf 16846250187) (lf 16846250187))) (node (node (lf 81000833945388945089052676) (lf 3457359) (lf 7453367412465659838520) (lf 81000833945388945089052676)) (node (lf 63225610018867) (lf 9297969740255699828752) (lf 63225610018867) (lf 63225610018867)) (node (lf 12322920488879339945998) (lf 138554572243056) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1153054011731837160) (lf 1044943978019749958) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 15944596496403) (lf 3375481) (lf 1062957271447437380) (lf 15944596496403)) (node (lf 135802102669491) (lf 100063611633688) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608357357961242) (lf 8265006138411358617658) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255332443) (lf 107761266884616) (lf 8255332443) (lf 8255332443))) (node (node (lf 33537319477269) (lf 1134996726765027356) (lf 33537319477269) (lf 33537319477269)) (node (lf 532543) (lf 8043591149838238384156) (lf 532543) (lf 532543)) (node (lf 8929278100447367282850) (lf 1008923972329013334) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8657969249) (lf 882786895388966932) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 11208417415) (lf 3277107) (lf 127554489745446) (lf 11208417415)) (node (lf 1035927981531652258) (lf 1008919579315667022) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1663051) (lf 105565599039546) (lf 1663051) (lf 1663051)) (node (lf 13429788191944845590604) (lf 882810541734133802) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 13758603405) (lf 3359067) (lf 127555697705016) (lf 13758603405)) (node (lf 6863008549520194945170) (lf 981863891657768976) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12470404365078690807826) (lf 7084369478396991160372) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16309182643) (lf 15838576735) (lf 16309182643) (lf 16309182643))) (node (node (lf 1237015) (lf 3473791) (lf 1062960569982320714) (lf 1237015)) (node (lf 66524816023607) (lf 109959216431128) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725987057741) (lf 918839885153534016) (lf 68725987057741) (lf 68725987057741)) (node (lf 68727732084797) (lf 666609716570521612) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 86321998758028) (lf 13690830883) (lf 86321998758028) (lf 86321998758028)) (node (lf 1153027620231119008) (lf 8043645193033766928412) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15906676933) (lf 74773166325768) (lf 15906676933) (lf 15906676933)) (node (lf 3293443) (lf 1062930883168370708) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204357) (lf 3178773) (lf 1044936275599491108) (lf 1204357)) (node (lf 1564823) (lf 878307492130979886) (lf 1564823) (lf 1564823)) (node (lf 13758931077) (lf 927827293198991388) (lf 13758931077) (lf 13758931077)) (node (lf 9076870068535266164902) (lf 882810539720867852) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 109960357789828) (lf 3375425) (lf 828760193877082162) (lf 109960357789828)) (node (lf 1941645) (lf 79172890460176) (lf 1941645) (lf 1941645)) (node (lf 8043708269824413548682) (lf 123158724870216) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584210991) (lf 12348809272) (lf 7584210991) (lf 7584210991))) (node (node (lf 1224988445433233416) (lf 3309923) (lf 13556596796) (lf 1224988445433233416)) (node (lf 64325255864357) (lf 12885426200) (lf 64325255864357) (lf 64325255864357)) (node (lf 1761367) (lf 7600959377255090946100) (lf 1761367) (lf 1761367)) (node (lf 8121147507) (lf 7231754255613330292744) (lf 8121147507) (lf 8121147507))) (node (node (lf 84626873552489231146975240) (lf 107214597963800) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 67623924883483) (lf 119854821228568) (lf 67623924883483) (lf 67623924883483)) (node (lf 106390194929471084095537184) (lf 981894677983346760) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1056891) (lf 882782497342455820) (lf 1056891) (lf 1056891)))) (node (node (node (lf 4630585349) (lf 3440927) (lf 13556596772) (lf 4630585349)) (node (lf 15100813469) (lf 878307492936286266) (lf 15100813469) (lf 15100813469)) (node (lf 127008023109831) (lf 112161863598126) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925227) (lf 945860935041040404) (lf 1925227) (lf 1925227))) (node (node (lf 13624270987) (lf 3260743) (lf 945853784188928050) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 112159850332176) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12249124504285601153036) (lf 123159664394326) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 13577380161132323242088) (lf 13154902084) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5570453523) (lf 3441009) (lf 891820484265033796) (lf 5570453523)) (node (lf 134152768102548) (lf 900818886352863256) (lf 134152768102548) (lf 134152768102548)) (node (lf 53332287348761) (lf 8855446060660679245876) (lf 53332287348761) (lf 53332287348761)) (node (lf 66528305946681) (lf 91268592222216) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14698127515) (lf 878300893853155356) (lf 14698127515) (lf 14698127515)) (node (lf 68723570860085) (lf 119857237147676) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925349) (lf 9298167931624653324364) (lf 1925349) (lf 1925349)) (node (lf 2023615) (lf 882786895388770324) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1543577607) (lf 3162411) (lf 101166210285606) (lf 1543577607)) (node (lf 10773348927598900822020) (lf 1008913531800387648) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729259970569) (lf 123157382692916) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 115461539381284) (lf 1941613) (lf 1941613))) (node (node (lf 9887797112474236461060) (lf 3195219) (lf 882806688208945208) (lf 9887797112474236461060)) (node (lf 92484965266054652776169490) (lf 7896071233846752313360) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 113813078204559) (lf 8043591159733843034158) (lf 113813078204559) (lf 113813078204559)) (node (lf 7852679219) (lf 1044946177043005514) (lf 7852679219) (lf 7852679219))) (node (node (lf 10182836931263069331474) (lf 3539321) (lf 13288308806) (lf 10182836931263069331474)) (node (lf 100617327796375) (lf 900825483422728216) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003407790235) (lf 9298077849736501100602) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980599027) (lf 891787498916200456) (lf 16980599027) (lf 16980599027))) (node (node (lf 51131384569869) (lf 11677491246) (lf 51131384569869) (lf 51131384569869)) (node (lf 1581247) (lf 7084369465202851627036) (lf 1581247) (lf 1581247)) (node (lf 7047258181) (lf 1008926171352268890) (lf 7047258181) (lf 7047258181)) (node (lf 17249050849) (lf 107762072190996) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1122313) (lf 3359031) (lf 828755793951522858) (lf 1122313)) (node (lf 1400875) (lf 1135024766928781398) (lf 1400875) (lf 1400875)) (node (lf 58829979639883) (lf 131953878499386) (lf 58829979639883) (lf 58829979639883)) (node (lf 139104127639757) (lf 1044940128319766570) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1140973575) (lf 3178845) (lf 8707809059874974351416) (lf 1140973575)) (node (lf 8929061901273685835922) (lf 810733698323546136) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16309215443) (lf 8264961099116549947444) (lf 16309215443) (lf 16309215443)) (node (lf 68727597867061) (lf 115455096979538) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5838675991) (lf 1335363) (lf 134154512400466) (lf 5838675991)) (node (lf 66524279119897) (lf 981896874993221656) (lf 66524279119897) (lf 66524279119897)) (node (lf 12839492374438441861196) (lf 8043744292016778559552) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 68727329366077) (lf 76971719819276) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 270351) (lf 14362001443) (lf 270351) (lf 270351)) (node (lf 614467) (lf 7527172387765978988572) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 882810539452432392) (lf 7449944167) (lf 7449944167)) (node (lf 3383707) (lf 11140382756) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204359) (lf 3326229) (lf 111055640952868) (lf 1204359)) (node (lf 2214830105) (lf 878304193998700596) (lf 2214830105) (lf 2214830105)) (node (lf 56630687948871) (lf 8265123215508996046876) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642313) (lf 945860934504169484) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1812045835) (lf 3506497) (lf 11945869362) (lf 1812045835)) (node (lf 61026049810471) (lf 7084252365015470014480) (lf 61026049810471) (lf 61026049810471)) (node (lf 1679437) (lf 113263388508236) (lf 1679437) (lf 1679437)) (node (lf 16175194347) (lf 1044940129259290680) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731956877) (lf 3228009) (lf 753724) (lf 9731956877)) (node (lf 64325524299797) (lf 14362001432) (lf 64325524299797) (lf 64325524299797)) (node (lf 103367511432038939215151126) (lf 7600977391653600460852) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986896951) (lf 8707493781512778776584) (lf 7986896951) (lf 7986896951))) (node (node (lf 84628054252200188107210760) (lf 113262784528408) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 138001260109995) (lf 1135030259721961496) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101313184) (lf 9298167929425630068808) (lf 15101313184) (lf 15101313184)) (node (lf 1007727) (lf 108861046964236) (lf 1007727) (lf 1007727)))) (node (node (node (lf 2483200005) (lf 3178789) (lf 15570108452) (lf 2483200005)) (node (lf 1335331) (lf 981886984287633466) (lf 1335331) (lf 1335331)) (node (lf 8486430125394151096454) (lf 123156980039726) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742763) (lf 1044916484390510612) (lf 7315742763) (lf 7315742763))) (node (node (lf 7453250302387237781643) (lf 3195211) (lf 12348522552) (lf 7453250302387237781643)) (node (lf 12953444497) (lf 123154966773776) (lf 12953444497) (lf 12953444497)) (node (lf 130305886822541) (lf 123159932829786) (lf 130305886822541) (lf 130305886822541)) (node (lf 1657395039200723048) (lf 107758515585092) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 14161191059) (lf 3539313) (lf 13154058308) (lf 14161191059)) (node (lf 30239992635415) (lf 981883680853491736) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769417) (lf 7379562420672666271798) (lf 66526963769417) (lf 66526963769417)) (node (lf 113643749955258445950812216) (lf 101164197019656) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14698111115) (lf 918823944650850332) (lf 14698111115) (lf 14698111115)) (node (lf 68723839311901) (lf 138548935098396) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925351) (lf 8265105228598277226574) (lf 1925351) (lf 1925351)) (node (lf 2105473) (lf 93468420816916) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4764917767) (lf 3309867) (lf 11140562982) (lf 4764917767)) (node (lf 10847144912193109418018) (lf 1135012670153392192) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 128106595147913) (lf 105565330604086) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727060930661) (lf 127556167467044) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13758472331) (lf 3342675) (lf 108863999754296) (lf 13758472331)) (node (lf 102816619602099) (lf 7527172381168909221904) (lf 102816619602099) (lf 102816619602099)) (node (lf 1071978770998050958) (lf 864786794020339758) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577896691) (lf 778328) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516339626131) (lf 3391869) (lf 108857825886278) (lf 99516339626131)) (node (lf 9076653869361651925142) (lf 1008911876090232856) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126021967331803290) (lf 8265042170506912530496) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 16846315739) (lf 9127559176) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127663781805736280076) (lf 12483584058) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1581121) (lf 7379535384781250838556) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 9298240000213807661152) (lf 7315693605) (lf 7315693605)) (node (lf 17248821441) (lf 115458653700116) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 40133852274697) (lf 3506487) (lf 882798990016872490) (lf 40133852274697)) (node (lf 10994736881380117200906) (lf 123158389522528) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 99740291179273090748661770) (lf 112163071557696) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 139104396091597) (lf 882810542271004722) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9731956875) (lf 3342685) (lf 1098979471933505592) (lf 9731956875)) (node (lf 31339638579221) (lf 900805692213133336) (lf 31339638579221) (lf 31339638579221)) (node (lf 133605361344659) (lf 7527109350565335220276) (lf 133605361344659) (lf 133605361344659)) (node (lf 13724918087124272316468) (lf 12818546776) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 14429642899) (lf 9664225296) (lf 16375513176) (lf 14429642899)) (node (lf 105565532897460) (lf 1135019264605519896) (lf 105565532897460) (lf 105565532897460)) (node (lf 12839492374438441746460) (lf 8855446067257749012544) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 114852675792889672658419772) (lf 6789167508031340363788) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 188431) (lf 15033172003) (lf 188431) (lf 188431)) (node (lf 1663171) (lf 8265042150715703230492) (lf 1663171) (lf 1663171)) (node (lf 7449927719) (lf 12818907144) (lf 7449927719) (lf 7449927719)) (node (lf 3293449) (lf 11408850980) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 90119) (lf 3293453) (lf 101159096746020) (lf 90119)) (node (lf 1319055) (lf 16107044931) (lf 1319055) (lf 1319055)) (node (lf 97926681079912863791333380) (lf 8043699236229295472668) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257863) (lf 105012488011784) (lf 15638257863) (lf 15638257863))) (node (node (lf 9740205143287027277830) (lf 3440955) (lf 11409227818) (lf 9740205143287027277830)) (node (lf 15772115115) (lf 810727101253746704) (lf 15772115115) (lf 15772115115)) (node (lf 113813212455051) (lf 131954281152576) (lf 113813212455051) (lf 113813212455051)) (node (lf 15906676941) (lf 105015306584114) (lf 15906676941) (lf 15906676941))) (node (node (lf 11745222791) (lf 3473761) (lf 909834881834975292) (lf 11745222791)) (node (lf 29140480991253) (lf 1008892084880637976) (lf 29140480991253) (lf 29140480991253)) (node (lf 16443285653) (lf 9297996781644673400884) (lf 16443285653) (lf 16443285653)) (node (lf 16443662517) (lf 1062977068226936936) (lf 16443662517) (lf 16443662517))) (node (node (lf 13745439023113) (lf 1008895936393117712) (lf 134155988795496) (lf 13745439023113)) (node (lf 12886417588) (lf 1135020364117164056) (lf 12886417588) (lf 12886417588)) (node (lf 1843423) (lf 8265060189303468556360) (lf 1843423) (lf 1843423)) (node (lf 141304224719085) (lf 7231952416195958210572) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1597579) (lf 3375389) (lf 129749620326436) (lf 1597579)) (node (lf 4362346521) (lf 1135014320561684532) (lf 4362346521) (lf 4362346521)) (node (lf 98531217821732469624815622) (lf 9298167905236374257692) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789388489) (lf 81370236092436) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 2885902347) (lf 3227973) (lf 108863597101106) (lf 2885902347)) (node (lf 11745452199) (lf 9297861653864642740240) (lf 11745452199) (lf 11745452199)) (node (lf 51132458688525) (lf 13691191372) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040911055) (lf 1564732) (lf 16040911055) (lf 16040911055))) (node (node (lf 720655664502898824) (lf 3195245) (lf 6174736444) (lf 720655664502898824)) (node (lf 101716973740181) (lf 16912449560) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108007568553951430) (lf 9298077846437966217268) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577781975) (lf 666607517815701512) (lf 16577781975) (lf 16577781975))) (node (node (lf 3959660571) (lf 123158389325848) (lf 3959660571) (lf 3959660571)) (node (lf 1126004372998078618) (lf 100066027552796) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 827459) (lf 8855401037858544992332) (lf 827459) (lf 827459)) (node (lf 2105591) (lf 127552744914956) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13221568645) (lf 3326245) (lf 129749620555812) (lf 13221568645)) (node (lf 1368227) (lf 1135009371618508858) (lf 1368227) (lf 1368227)) (node (lf 57729259987013) (lf 102266661453876) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726059) (lf 105015708942372) (lf 15906726059) (lf 15906726059))) (node (node (lf 42332338626565) (lf 3359055) (lf 1062950674377441336) (lf 42332338626565)) (node (lf 131954281660560) (lf 7379508356586416799760) (lf 131954281660560) (lf 131954281660560)) (node (lf 1062962225558880396) (lf 15033368672) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175177961) (lf 909835989198389318) (lf 16175177961) (lf 16175177961))) (node (node (lf 14161436819) (lf 3309941) (lf 945863679793578052) (lf 14161436819)) (node (lf 93696104730989123407757334) (lf 864791188308672536) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12691792317210438467608) (lf 7379562422871689527354) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8389615731) (lf 74772965195784) (lf 8389615731) (lf 8389615731))) (node (node (lf 33537051025421) (lf 981891931620196380) (lf 33537051025421) (lf 33537051025421)) (node (lf 11658900734477227950108) (lf 7527082315773431414812) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1925315) (lf 1135020364117508174) (lf 1925315) (lf 1925315)) (node (lf 8658034801) (lf 7231952420594004721684) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13355786375) (lf 3522863) (lf 115459861659686) (lf 13355786375)) (node (lf 127005338427527) (lf 1008918479804039244) (lf 127005338427527) (lf 127005338427527)) (node (lf 1044945627757707400) (lf 131953610063926) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13429788193594314408036) (lf 12819152934) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10537246853) (lf 3178841) (lf 115461069619256) (lf 10537246853)) (node (lf 102816619585683) (lf 8265105194513416765456) (lf 102816619585683) (lf 102816619585683)) (node (lf 50033618214931) (lf 8265105211006091182126) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880243) (lf 15570821224) (lf 16577880243) (lf 16577880243))) (node (node (lf 12147990677) (lf 3383707) (lf 127556905664586) (lf 12147990677)) (node (lf 31339772813337) (lf 981894675969933336) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725718605901) (lf 7896125303430559924288) (lf 68725718605901) (lf 68725718605901)) (node (lf 9298289549712696230074) (lf 666609713080860684) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 720662262378037388) (lf 13422362659) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11806492703664705568800) (lf 7379562406379015110684) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16443580645) (lf 860264503768612872) (lf 16443580645) (lf 16443580645)) (node (lf 3219847) (lf 134150351650836) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457297) (lf 945857082320945188) (lf 77978150488493595035746308)) (node (lf 1564827) (lf 16912449571) (lf 1564827) (lf 1564827)) (node (lf 112713432342661) (lf 7896134290838605381660) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577781959) (lf 1098983321566609416) (lf 16577781959) (lf 16577781959))) (node (node (lf 79174032212100) (lf 3244349) (lf 828760191998033970) (lf 79174032212100)) (node (lf 1400973) (lf 963849490866044944) (lf 1400973) (lf 1400973)) (node (lf 120410416439435) (lf 113263120072776) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584211051) (lf 882810542673657912) (lf 7584211051) (lf 7584211051))) (node (node (lf 1187857) (lf 3162467) (lf 1062957271447273532) (lf 1187857)) (node (lf 33538930286613) (lf 12080021528) (lf 33538930286613) (lf 33538930286613)) (node (lf 134154513055892) (lf 8265006135112823734324) (lf 134154513055892) (lf 134154513055892)) (node (lf 16443547829) (lf 630578717038575624) (lf 16443547829) (lf 16443547829))) (node (node (lf 48929945329673) (lf 548888) (lf 48929945329673) (lf 48929945329673)) (node (lf 67624059232299) (lf 117655797940248) (lf 67624059232299) (lf 67624059232299)) (node (lf 1843297) (lf 8265105225299742343240) (lf 1843297) (lf 1843297)) (node (lf 140754468946156) (lf 8560117989505461846028) (lf 140754468946156) (lf 140754468946156)))) (node (node (node (lf 872488965) (lf 3490077) (lf 1062957271447273508) (lf 872488965)) (node (lf 6510092321) (lf 1080963977066709046) (lf 6510092321) (lf 6510092321)) (node (lf 113812943986823) (lf 102266258800686) (lf 113812943986823) (lf 113812943986823)) (node (lf 128108541542600) (lf 882810540257738772) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 11476770955) (lf 3162439) (lf 11946131506) (lf 11476770955)) (node (lf 16040452263) (lf 102264245534736) (lf 16040452263) (lf 16040452263)) (node (lf 59928551661581) (lf 13825409102) (lf 59928551661581) (lf 59928551661581)) (node (lf 1974385) (lf 891820491177246788) (lf 1974385) (lf 1974385))) (node (node (lf 3422724115) (lf 3342701) (lf 129749620588604) (lf 3422724115)) (node (lf 101167217918100) (lf 95665565057048) (lf 101167217918100) (lf 101167217918100)) (node (lf 9076798001593970114710) (lf 8265123228703135580212) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440393833) (lf 891787497707962376) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10537361555) (lf 10940022812) (lf 10537361555) (lf 10537361555)) (node (lf 35738222026781) (lf 112160655638556) (lf 35738222026781) (lf 35738222026781)) (node (lf 876611) (lf 981896877006602316) (lf 876611) (lf 876611)) (node (lf 2056431) (lf 1062926485121859596) (lf 2056431) (lf 2056431)))) (node (node (node (lf 882786900221427845) (lf 3260711) (lf 1099008059235991588) (lf 882786900221427845)) (node (lf 1315106070263537698) (lf 963877535526600768) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 57729259986953) (lf 113261777895476) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846250155) (lf 111063492804644) (lf 16846250155) (lf 16846250155))) (node (node (lf 9887797105876965343236) (lf 3490127) (lf 107764488110136) (lf 9887797105876965343236)) (node (lf 63225878454323) (lf 7084369458605781860368) (lf 63225878454323) (lf 63225878454323)) (node (lf 12322920488879339913230) (lf 16912449656) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1990771) (lf 1098987173548294214) (lf 1990771) (lf 1990771))) (node (node (lf 29139004497941) (lf 3424633) (lf 8707908145663846449220) (lf 29139004497941)) (node (lf 101717107859607) (lf 864793387331960856) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357895706) (lf 864793391090106426) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255332411) (lf 882780299661443080) (lf 8255332411) (lf 8255332411))) (node (node (lf 33537050976269) (lf 1135014318951071772) (lf 33537050976269) (lf 33537050976269)) (node (lf 516155) (lf 8264952078723155656732) (lf 516155) (lf 516155)) (node (lf 1876069) (lf 9298167937122211463254) (lf 1876069) (lf 1876069)) (node (lf 8657969217) (lf 9932603412) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13355901063) (lf 3375413) (lf 129753513033766) (lf 13355901063)) (node (lf 1035923583015338118) (lf 113262784872526) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 50033081294923) (lf 109963645616186) (lf 50033081294923) (lf 50033081294923)) (node (lf 13429788193594314358860) (lf 891817740988891178) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 7526974222789667537028) (lf 3391835) (lf 129754720993336) (lf 7526974222789667537028)) (node (lf 8929061901273753084066) (lf 1008885489422041104) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 12470512451469747699730) (lf 7379517383576880857140) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 9224480056519836713138) (lf 16376127604) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1677910035) (lf 3506559) (lf 14093582418) (lf 1677910035)) (node (lf 66524279136281) (lf 1135017065582231576) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332555702301) (lf 9298077853035035983936) (lf 53332555702301) (lf 53332555702301)) (node (lf 68727732019261) (lf 828739301008506892) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 87971467526284) (lf 13691543628) (lf 87971467526284) (lf 87971467526284)) (node (lf 1597507) (lf 8265006121918684200988) (lf 1597507) (lf 1597507)) (node (lf 16443547845) (lf 860285394489851912) (lf 16443547845) (lf 16443547845)) (node (lf 3318163) (lf 1098959680724205588) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3195157) (lf 1062950674377408548) (lf 1335429)) (node (lf 1564815) (lf 918841538044854318) (lf 1564815) (lf 1564815)) (node (lf 8412634141899923931268) (lf 8043744272225569259548) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1908841) (lf 891817738975625228) (lf 1908841) (lf 1908841))) (node (node (lf 109960827576454) (lf 3408193) (lf 828760194145517618) (lf 109960827576454)) (node (lf 15839084684) (lf 1134986279256260624) (lf 15839084684) (lf 15839084684)) (node (lf 8634004080183119200394) (lf 131954818023496) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449960495) (lf 945860937456959544) (lf 7449960495) (lf 7449960495))) (node (node (lf 1224996691971784716) (lf 3342691) (lf 111056580591676) (lf 1224996691971784716)) (node (lf 64325255864341) (lf 13422362648) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106587207) (lf 7896107282434980642868) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147495) (lf 76974940848136) (lf 8121147495) (lf 8121147495))) (node (node (lf 84628054144109948558278664) (lf 107214866432024) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 94905178124558541550665754) (lf 1135026961187029016) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12987084341976450695200) (lf 9298140907827865796680) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056887) (lf 9395732492) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1409392645) (lf 3473695) (lf 14093533220) (lf 1409392645)) (node (lf 15100813457) (lf 918836589504331834) (lf 15100813457) (lf 15100813457)) (node (lf 118211393151111) (lf 113261375242286) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449976939) (lf 105013293285396) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476885643) (lf 3293511) (lf 97862709608498) (lf 11476885643)) (node (lf 1581231) (lf 113259361976336) (lf 1581231) (lf 1581231)) (node (lf 130305886871749) (lf 131955757547606) (lf 130305886871749) (lf 130305886871749)) (node (lf 13577380161132323242088) (lf 13154115652) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10134659219) (lf 3457393) (lf 111063828348996) (lf 10134659219)) (node (lf 1499191) (lf 918833285130780696) (lf 1499191) (lf 1499191)) (node (lf 66526426882121) (lf 9298167918430513791028) (lf 66526426882121) (lf 66526426882121)) (node (lf 66527500640313) (lf 93467615510536) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12550627475) (lf 837759151358033948) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860061) (lf 123155772080156) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990885) (lf 1080976068808933452) (lf 1990885) (lf 1990885)) (node (lf 1958111) (lf 9932406804) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2617319431) (lf 3195179) (lf 828753597075750950) (lf 2617319431)) (node (lf 1368103) (lf 1080969474624847936) (lf 1368103) (lf 1368103)) (node (lf 57730333745161) (lf 131953475846196) (lf 57730333745161) (lf 57730333745161)) (node (lf 68727060930667) (lf 115455096930340) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9731940491) (lf 3227987) (lf 8560172056890246201400) (lf 9731940491)) (node (lf 92487031319406406334308386) (lf 8265006115321614434320) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 131405532684431) (lf 8264952088618760306734) (lf 131405532684431) (lf 131405532684431)) (node (lf 7986896947) (lf 1098989372571549770) (lf 7986896947) (lf 7986896947))) (node (node (lf 10182836929063844724740) (lf 3187075) (lf 127556637229126) (lf 10182836929063844724740)) (node (lf 135801968418983) (lf 918839882200645656) (lf 135801968418983) (lf 135801968418983)) (node (lf 1126021967331868874) (lf 8265123232001670463546) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16980599019) (lf 111059801817096) (lf 16980599019) (lf 16980599019))) (node (node (lf 85835946946058649289785356) (lf 12080021539) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564859) (lf 8264961085922410414108) (lf 1564859) (lf 1564859)) (node (lf 7047258149) (lf 9298167939321234718810) (lf 7047258149) (lf 7047258149)) (node (lf 17249050817) (lf 108861583835156) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13745036271623) (lf 3408183) (lf 7231952432688632627242) (lf 13745036271623)) (node (lf 58827831894059) (lf 1008926176385433690) (lf 58827831894059) (lf 58827831894059)) (node (lf 50033081278475) (lf 12483231802) (lf 50033081278475) (lf 50033081278475)) (node (lf 16980484331) (lf 1098983323848310826) (lf 16980484331) (lf 16980484331))) (node (node (lf 3154255887) (lf 3244381) (lf 101161244491832) (lf 3154255887)) (node (lf 1482805) (lf 819740897712504856) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 8855256909476329340980) (lf 14430134419) (lf 14430134419)) (node (lf 13724936103172250681444) (lf 1044950575089516626) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3691175955) (lf 734172510832263184) (lf 753752) (lf 3691175955)) (node (lf 66524816023577) (lf 1008918473160097816) (lf 66524816023577) (lf 66524816023577)) (node (lf 12839366271999406604316) (lf 8265123235300205346880) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 68727329235005) (lf 1044912086343516172) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 221207) (lf 14362632278) (lf 221207) (lf 221207)) (node (lf 680003) (lf 7600959364060951412764) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 882780300131205128) (lf 7986815079) (lf 7986815079)) (node (lf 3178761) (lf 828755793682972708) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335431) (lf 3375385) (lf 491556) (lf 1335431)) (node (lf 2214830097) (lf 918841538447507508) (lf 2214830097) (lf 2214830097)) (node (lf 47834057990151) (lf 981870488727535644) (lf 47834057990151) (lf 47834057990151)) (node (lf 13282196226605860044900) (lf 105012756414476) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 2885787659) (lf 3522881) (lf 97862440943666) (lf 2885787659)) (node (lf 11142112669538808283150) (lf 7379400270195359711248) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 51132458688581) (lf 117661435084876) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175194343) (lf 1062954527768805432) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956873) (lf 3260777) (lf 15570108476) (lf 9731956873)) (node (lf 64324987297813) (lf 14630469656) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215052822) (lf 7896125296833490157620) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986798647) (lf 666607514057605128) (lf 7986798647) (lf 7986798647))) (node (node (lf 84628054252200188107194376) (lf 117658683621400) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 138001260109979) (lf 131949449314328) (lf 138001260109979) (lf 138001260109979)) (node (lf 140752589668512) (lf 1135017065582624840) (lf 140752589668512) (lf 140752589668512)) (node (lf 974959) (lf 111060070252556) (lf 974959) (lf 974959)))) (node (node (node (lf 4630683653) (lf 3195173) (lf 15838576676) (lf 4630683653)) (node (lf 303139) (lf 1008908582051905594) (lf 303139) (lf 303139)) (node (lf 8486466154191170060422) (lf 131953073193006) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7181262891) (lf 1062954525352886292) (lf 7181262891) (lf 7181262891))) (node (node (lf 1155085) (lf 3244363) (lf 945857082320977976) (lf 1155085)) (node (lf 16174817455) (lf 131951059927056) (lf 16174817455) (lf 16174817455)) (node (lf 129756131049668) (lf 131956025983066) (lf 129756131049668) (lf 129756131049668)) (node (lf 1657395039200706664) (lf 107764958068804) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 12013723795) (lf 3178869) (lf 13154091076) (lf 12013723795)) (node (lf 65424633258023) (lf 1008905279020367896) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332287234073) (lf 7527136373262611120182) (lf 53332287234073) (lf 53332287234073)) (node (lf 113643491687329514818043960) (lf 828737104132898824) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14698373275) (lf 918841536836894748) (lf 14698373275) (lf 14698373275)) (node (lf 68723570810909) (lf 7600842270470639566876) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990887) (lf 963883578008715342) (lf 1990887) (lf 1990887)) (node (lf 8658067577) (lf 801722101559345172) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4765048839) (lf 3359023) (lf 1062940778772791334) (lf 4765048839)) (node (lf 10847144907794593103878) (lf 1135014321366990912) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 128106595131529) (lf 109963377180726) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129722662989) (lf 127550328922148) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 9731940485) (lf 3359063) (lf 8707755016679445807160) (lf 9731940485)) (node (lf 100617462112403) (lf 900799098364952592) (lf 100617462112403) (lf 100617462112403)) (node (lf 1071978770998018190) (lf 7527172397661583638574) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846332147) (lf 1826904) (lf 16846332147) (lf 16846332147))) (node (node (lf 10537312403) (lf 3416479) (lf 1044943972181147718) (lf 10537312403)) (node (lf 9076653869361651826838) (lf 105561169854488) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956382669815962) (lf 8855337980866691924032) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315707) (lf 127552476479496) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127663781805736230924) (lf 12885426211) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11806208975238779568160) (lf 7527109337371195686940) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7852564549) (lf 1135030259722158176) (lf 7852564549) (lf 7852564549)) (node (lf 1157563658807279808) (lf 9932832788) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 9739988966106397196292) (lf 3522871) (lf 11408998442) (lf 9739988966106397196292)) (node (lf 12550791339) (lf 1135030264486920288) (lf 12550791339) (lf 12550791339)) (node (lf 99740291233316286277107722) (lf 113262583201856) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16980517101) (lf 891817741525762098) (lf 16980517101) (lf 16980517101))) (node (node (lf 9731956871) (lf 3318163) (lf 1062950674377703480) (lf 9731956871)) (node (lf 64325255864371) (lf 918820090991050776) (lf 64325255864371) (lf 64325255864371)) (node (lf 8929206034056095482002) (lf 7600896326860307644468) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724936101522781798452) (lf 127556167467096) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 12282159239) (lf 837759150552727568) (lf 15570108508) (lf 12282159239)) (node (lf 105565532897460) (lf 963883575726948376) (lf 105565532897460) (lf 105565532897460)) (node (lf 794719) (lf 1008911877701107776) (lf 794719) (lf 794719)) (node (lf 114852675792889672658288700) (lf 93467883945996) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 778263) (lf 15033720928) (lf 778263) (lf 778263)) (node (lf 1728707) (lf 8855337961075482624028) (lf 1728707) (lf 1728707)) (node (lf 7986798631) (lf 9127583752) (lf 7986798631) (lf 7986798631)) (node (lf 3326217) (lf 828760191729549348) (lf 3326217) (lf 3326217)))))))
set_option maxRecDepth 524288 in
private def p39494 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4aae3e9867f0f154aa62c58727086214b2953c57f0fa2165491483e4a54b0ff432885cc874f0f5c1d352a380ca023a950cc8906d631a294fc0190042023a94ec01d011d4a6e0dd83a8a533019413852978c2218343dd529584fe0e9216cc24505b14a4e3ad83a6a4431f4c91043ed8fae0fb2948c085251f24843fec8ff0ff946ee123860904d9217e8dd885e8fe303dc15245ff8bfe1b5c19f85b104c21fc448b43a987ae0ea2946c3d70eb60ea28afc1b303d544d63df86f50efd3db62ea86229b371aa435285cc9b1f090c04f827c8b3f1f642cf4d139a26452c22791349a271154224915e99f3150c6c74ced8a7614d429c8d9a968f2d1c0c9818f1ed12d1e7c5818d1ed92d0e22a85d508112cc65a38b31168633b41bb8cf896870dac1b78d1296632d1c5a18b3106da2cca945c7c10efd4a2601d840aa50f0f5c36f86e307494a1612180a904f94a0e370850a8817176c20548ab91fe22aa40dc8ff10354a0636586c50f7549fe456881d9126207278ec4ab095a3c7293ec5bd0b7e1d9a93dc5b50b6e1d9a3fac6130fe9244e3d887af0f5a09941b08213056913762c3810109b921661ea87dd04720fb2426c7d70f1d203e11687cd0afe1a541e980f7071224044838967127220cc42f8965101e24dc93c82a5022e046435d86bd04ea17ec02b809f005e18f42e8827d10ba216447f894b0fda244c426800f0b6209840bb871d04021e8c0d08745075149e634a83d301ee0a8a93bc7c507c549d62bf87cd0b2d49ce2ec803323fd48262ec9208a4e346e441e52698fba49a2937c18f02ad49b615a80b50216125a935c0a904f521a64ab8868a4d3161c11c859ea4cf04040935265a4ca450c2ef9188a4cb17642ed9144a4c7051c27f434587a20d12930c7f91149489e1e69226a4bf00d4203525d87f601ac085844084df091c03882af04dd496e89e84ab22ed46468c8913ca4b302c424a5257836a06c424a525592ce217a929c209042e049a928c57f0b2e0764927c903249b257c414524b8f9a15fc34984cf0d7a49268dd88c6a48f1d5c3aa85cca48b091c13752438162125a3fac2470fe948de9219143246e44da921d243094612847d45243a2d212bc7cf524187aa0fb291fc5e70c5548f60fc8116a4771d643c752398352153a91bc4a909423e6a8e0c58d0216470291ac0b1093148ce3ae84f90ab548c67a68f61095e3c5a917d22f228612b47d4522f895612c47cd522d9f4a4604257913ea45715fc11792270b2e48a644e890992162422913c22f07cd48963a981ad072d488e1eb876324431a743dd521f809a105a0f7c6ed028e0bc20f6c1ed040607ba903c5b1240e19b2129c5d704a54876300805f084d486e05b85c30b8216f414681b70055486612892178106485641f87f992b21fe2909c8a3081148463ad87baa41f24a4420481f91be259c40f520d8ee612c4336520b8fc6228a201c3f1080548263ba866ca40f24944ab890ea40b1dcc37f424f847e093a901c23f00720952900c63b0cd147fe11f91fd863609528fdc3f1081547e631e8668a3ef1dd433551f5880e47ce33691f1914e24a64a58928a3df0c6c8f5c7750dfd21568f588548fd71fac4a286fea3db1cac0c1835ca3d7255c45148bb9176255c41e51e98bbe00fc20551e7826205628f2c5e1063e09528f1c72b030614aa8f0c3f70da604c427851df82b247764218819926220628edc8bb12ae20028ecc04b082d475e0e884b101a947560ba8719033a474e3a091d19046242c4a951cf90ea259c4a640998eb2156a04bc0990022025a8e4c5870b3d19be1fe91c88cd719bc2d1866aa39b470c0b551cb8c76129433651c98ca202ec24b51c78ec60e928e2c5a90c41470e09c81370431470635584dc8f27163435584e08f231e443d28792a37f01bc015519984960cac8cc48538b1a13723f8c7f110a522de47f88b6a37b1e8c35e89652377259c49948af92ae22ea3f1c7e3115d3fee31e863b1ff546e64ab8854a36f22c445e51b18c7a46c246cc7eb11b1246e2fc84248fcf1f9c48d51b58c4616ac37b486d8fd621b2458c7e7116146ce45f894b11ad46c6492866ca35f1f0435e484b92b2212a460c033005e3dca3f7c7ef118146b6425895910ad46ae3e3873c9093255c424486b90d646a64a58858a34f046c8d2c907234724e440751a182fa0604015519f82fe05ec015519d8eb206d42ad4d4181ee04623fac07104e10f961e683e48fe71a543e6858101ee08b42cb8901120e1fd43f988ed101e24dc2a7811709521aea5a6c32702760bc25a3cb4d1a820dd41b48b469a832d346a0836716bd2d361b9836506e22d328cdc4ab1eb9466609d86e305e14396102820b03d5433686690d509464392866c4a7095a43328cbcb7b1b6614d46d45193836206d424c509b836606c484d4fff840e08340f54f55888e11542288f5484a308fc12842ff9ffe0bfc8c94f679ece465c17c830d2005465e84e82fb203d0bfe17f902905f6428a802c7ab0f4a0a141d44fff9ffe0c4417c830d20090bfe17f8315200146562a58a64a3273ffc8c9509b827600ac2e582f29fff426c182831b1ffd426e80c83012135464e803908f061243227b3d093201a0c0485e440587e21012787cf0f232600bc0198f66a3273c3c78f80391e193c3e0188037007a3c3a8c8c4af09563eb28c7c22f07c5) (ReplayFast.packedGroup 6 0x208e411889ca623165c987c90912754c3694a8118a617231c40553098582025a983c69b05494c168d1882ca60723644545301894640aa97fc1590016034a97ec78125f7251448152f9a5d24bde8d28118a5e74bcc1f152f587ca4bce44e89090b2d4bc64888900a5df1fb448052ed80c2018c10c52eb801e20e296dc60725a7179431551a7a34e4ba295dc201122d4a8608b86bb252b204c49e52898d42137a93bc01b011d49be2f28f20a4db1a84366526b885614b292fc7491235494607c8118a4731f0c916c5710b2948ae445890ca443051c37682f2a43325143c152138efe17643c0480f87ae203a906c5df242547d61f891f4a36b174c8da47f38ac21fca902c24725b517fe12085fea3ff088c92851ef87fa49b28f2c0332431475629d91d4a3af00c4937518f806e475a84dc5d924093c9e2f091ee9a8317649064b43879a48aa4b8d22f245925be125909a92db0f5c969496b8b124aea4b3c4af2511257e01a8b4292bb1d5c91047f187a61fc24acc3db2529255e79392a092a30f3493b440b87e2102a4a5c3f124bd24e631f926a9237160491c490b87e6246a47fc03d23c912062f091fe84a708fc12942d5848a0b52126c23f04990f9e1e683e685470f4c1514279848609e213ec24304f909ee121827a87eb0fd424048f1845635022cbc57f0b2d10861f98420884f0fcc213434787a20d1a130c24104c10976120825c84bf090412f425b8482096a152c3d305490a7e1e9829e88fb0fd423e434387a20d0a1a0c3d106810a861e982a084ab08fc12a42db848a0b6a16bc24505ad22861e6918e87c70f341f143e1879a0f821efc3cd07bd101e1f8840689df0fdc277442387e6108a212c3f3084910a61f9842889d70fdc27544ed87ee13b22a7c5810a9d13362c284cc906b228441a489f9142227a445c8a1111521fe450887e90cf2284433482591422092409c8a1102508064858200905f242c41748cf9216233a449c90b11e1204648588109047242c41148479126211a404c89310111ffe44987fe801f23fc00748fb91fe23ea403c8ff100d236e47f88da926f24e449b48cd92722332431c93910c521ce4a8887291c32544470494592be2572477c95f11dd23164af88c4910b257c442487192be21c2488c96712211fb64b387ec91db259c47648df92ce237a463c967118d220e4b3888290eb259c43a49319262251247cc93111f123ae49888ea912324c444848819262220247bc94b11ed22fe4a588be911f252c44748039296200a474c95911d1243e4ab890e8fc3255c3f048d392ae234a3d1c96d0f4525a64b887a292cb25a43d1491792de1e8a48ac96b0f4524464b287a28b6324442d8490f921e16c241dc9170b6120e648a85b0840320e41004837906e080241ac83b040120ce41a82008fdb20cc100400f8fda003a3f4c7e9001d1f963f2800e8fc31f840074829844615fc2cb890312be20a40d381db12ba1d2c3bf890112ce220c1858396a3fb08fc2ec91fc872f0f3c1cb4399879e0e622a6c5810a9914762c1851c8a3f160c28f44d18b0a1342267c585099d11ee1fa847a88ff0fd423f447987ea11e2278c3f709e116562bf85948b2315fc2c845938afe164a965c58925954b0e11792c2a56b0f5c95a40998b1202622cfc5870b3d0fb61ea83eca533091c94c52a584924a92949c3d725254ba61169274a44f1f4491352858c7e4a1292bc3fd24ad49661fe9258a4c71bb4931523587fa48d28f4c3f123d14b9e2ee9202a5cb08d48e45225879e4892921c3fd248548761f9921ca43f0fe490f51d987f24762919c5892465471e1eb91c6856b0f6c15a44e18b1a138220bc3f9082d155e2c4855689370ff424d449587fa1252249c3fd09252d361258b4c89b7163426d44d98b1a136226fc58d09bd0d6e1ec835a86bf0f641af436187b20d821d5c3d707550e961eb83a487470f5c1d14271848e09c2136c24704d909ce123827285db092c17642f184960bc227fc3ff09fd09ae123826a887f0fec21f452f8b1614ba296c58b0a5914ae2c5852a86b30f641ac435d87b20d7217ac24b05e90bbe12582ee85e7092c179428d84920a32220c3fb088110f61fd843c88730fec21c443b87f610ea24bc3fd092d12661fe84988a4f162c29345298b1614a22afc5890abd156e2c4855a8ab316242ac455d8b1215728c9c3fd232516762c3859c8b37161c2cd52c987f64b228f1c58b23c507be12581eea3db0f648f652e3808a4a740b552e18bce1c4296fc19925bb2414410c95110414b6e3fa82710c12119a137c61304dd4b6601f8408a5af179c31592d58b7e1c42471c90b11c521e64a88878a5a709fc1d152d183660792967c4091156251a966c81b128d4b2e0de8098a59301c430984408eab092c3ad875505e94b1e0838103005510261f88408a58b17040109244a58715fc3e88594a00b06ec80252c198f62c5c1b58c5ea57f08841d792bd834e076a95dc1bd01fa086295cc5e50c5d4ade111890d03b620c64508830a54f08bc95352b58eb60e922ccc57f0b311a7e304862e8d3b1a7c34e85cca56724144a7c951129d3c9e7938b1506da2c42793c37706de317278dc0e103d93c4e7898f1b03a607547864f1b9e4e073c78d4f218c1218aa789cf211e2607447a352b180ca4abe022808ea55b0fc401f815724fe1022950d2a11649)) (q (ReplayFast.packedGroup 6 0x4b72a5dc0fd01fe00aaa5cd32f07cd52de0d3874b072d52d63ea94b38d121e3aa58c72906c152be3e185630b2d52b62b0846f22c952ae3e894a6a95308b4a0254a7845a1662a52c57103b9528e0ba87190a394db62b9936ca9430b243788332a93f178c2045491a5f61e0a9b6c3b726d937364828907129e24dc6c8c7410f3e1ad267cc87f121933b68cf802b05be0d725c5c36f29210d1e1b781730e360d1a5b4cced17362da429b8b8a99db33b467c8dcc971f2e3c6c8549d8a7e14f45844b8f8a7e2e3aa4dc1830a5d52662b18b0aa92f1d249ad5495845206726c8d4951b2215045b254958a6614d45b64b8f8a7a14c45c754938e321cf2a48c1732725523e2a09196828305140a08218a91b14cc5814c218ada15bc2b08c20a91713cc2934affa91615b42b88afea9172df42b78b0aa913059c0f253938f9208a42a09392a90f089c1dd87c506e20f8aa42c3d703660862a08c1090d425042a41c1b307514fb603e93eca7234e44a2b802aa9031aac08584dea67b041499e544982f25122a3fc2f728aa0bfaa3ec39928f7221444b532b845e4caa9b1c75326c54d7e0d992928ceb10343ac848326821a0c2ab84bf041a13e433a935f09b518ce10f87c101924ff2318c6310b6618ca91ec21f102220bc91e5477819251daa3cc0f928ef087c9d59475a34a045a9f8c1b327e151ce13f83a88e4305e4390820110fa0d129f4d3e9022d51c6279852aa5df15fc29a817525de1662a37c821032951b62f58710a8d7015c130546980fa0672a33c14f043a076aa32c2232755518e3a48780a8c3518461285731b6551862b8856d1815517e0228090a8bb1334a2dc8cd120d5166076915ea8af06bc0af81e6a8ab04ec1765453830614b2a28c595289f4bec3bf4ce581f203dc672535b8f864d6aa23d44709e61eb42ad544d87fe0ff42ac4dc98a6a3722a25c1b303d151263908344a88f13cc2ac852b09164682a22c01d02d550fe241943ea88720d4468544180ea0462a1fc7a50f5250f62ae820d10a54c1608c930503b550ee41881dca6db069c3a5936d03b920a62b88828a8731f9c2d853bb899e13342fc93bb08fd50de27991e2a86b06ac1cb54338076101ca18c0cf285f2024456542d84fa015c007885ca8571f9c452542783da3ffc0f59427024d50a63d8878ea84f011404593eea84b1d8c14383a8a8470114976802aa8430114a0fd2ed011d507697d8594a83708dc2cf53418eb24d02a0cc4830b3a166c10187a50ab9146644981a90e92080428c854ca82f141c3c854158faa4c52a09c8e112094c2e98584cca82310bc26f540f8a0a0262a06c8ef1205502e11a859ea8130f940ee9407905e2272a02c0f9022d500e13f8296a8031f542cd53ffa71610229fec66125414fee3ea92e4a7f311b48e053f781923e5a9fac8df120216629f9c26305ce00aa9f8c27f25194e960d393a4a7df06bc0d8802aa74b0edc9d253ed82e606729f5c1b503d54fa68d18836a7cf095c1af53e591de23229f1c1b325194f8620c861700ea119a9efc1af02be07a296ec59925ba067a9eec0bf25411fce0d687530fe54f6e3d387ad0f1d4f66076868922be07ac3c781b127af1d5c9eac28d052d4f4e3e283b126e14f4633f923aa79f1c8c3dd53cd88de4f2e34d84cca7931b9c3dd53c78d360a8a9e2c23322bd4f0e31193c18fce20fa9dfc89d277b24242cc53bb8fde20e29dcc64f05194ede3b183a8a76b13cc2ad87ad0a554ece41e8254a7631f548e452a181ee1a549505355877a4d52985d30b022d1a661db8698a75f03dc08b53ad8f660ad29d5c57127531f0c2cb5365877a4d929d3c27524f14e963a58398a7471f149d0c3e50f024e7e4a28896a73b1034235539b80fa04629ccc1b526814e5e11792f4a6274c4c35d5395845a01f429f93938b324b740ce539181d205940f352fd8f9a4bf4974538f88da13329c6c1f926e14e2e42388aca71301f429f811b270f46942cc53858ea611bc2a7538387c6208c0ce5381a33e0d7a9b2c22126c94dfe3b2855ea6fb19ec2e6537b81be035c015471f8e4205e428f46998e96069c1e785710f86088c2bf89011206220c926894507320e5c0ed81dd0f021dfc909809f0c7a1b5409780c90cd224948dc8869121e09ec16c871f0d3224429bcc46d264b1a4c992537781f2133c22786bca6eb03dc9b85373809203ba9b8c3e5265e045a9b7c695266a4c5c35d53438cc21f042b981a90e9211bc3c093430a9d4db63c088319062258a9b5c1dd26d34c1408b53678e061e229b2c57125e94d8e0d6854ea6c31034261535f885a17329aec06524894d6e97e8596a47b48f40ee53598c1249129abc17503394d563e283e4a6a71f642cd5351836a15729a7c69309994d36309843ea69708340935349846e16729a3c1a90ad61d242a75345846a16729a1c89312c14d06241855ca67f483c336532984464ca299ec48701794cee24191c0a673120c99bc1bf0eca1572479c7b30a591afe41288f28d731afc3cc86b8a66b0884999c7cf07c94cc620684c8a65f204444e532d8b1613cc8ce532b8fa20f92341c6830e121e22994d2e9249e0772993c90910c94bd63e892f4a64b03e42665323a3460462990c5e70c5d4c7e49b86bca63b103434480e509914c6e0ee924f0b2d4c663ac855ca62f227c49e5315846e4722989d30f0b31) (q (ReplayFast.packedGroup 6 0x37be12a88451156257a167cf05059d378e6f18447089239826f1c6f11bc6385c6f78e609c2f04bcaaf92ad031e3bfa68bc03d031a485267dc24505f23c147228e5500ea33ec224955f1c7608543da852d08ce3bfc68b85170a0a3bda67dc0750de2378c02082f91e0a3b3422a8255108a22ac2038e171cde3c1475283d70716119c67d4e178526557470b84a31d8d39567828e611caa0b3a730d4e51c1139566f78e4587b20f5459883811d1d381e2e2871085f30bdc71082f91c9639f41808ea285f30bdc7108e071c8a0be4a738e469c9339647828e4d29ca37ac02c80351cba111c2fc8e79114614143f18e550a2e109a17cc2f91c91381e17b8e611bc60c047034e799e0a10242298d129c0f01047828ead1d4a111c20495611be753946f94de39c423c147038e890082378a730c2f71c420c2418a94e71cf1396e020952a9c9f0f5c1ec83db1cb609aa6f7c041088e54aa122c3d707b20f6c1228ee71bde393c72dc01d05ea16fc1364e4f87b20f6c1354def9e0a0f641ed8e7d1cfe3914745826b008201946f7930b04a138861eb83d907b60bbc17685bf003a09ca706c3d707b23b14a838e7c9c0f0f5c1ec8e7f2a0e3b3a168c2d11d5e1b5e2278dfa85a33c14166c44708aa0b3a122cf0507ae0f641ed82450dae3b047668e5d1e0e0fc4a728e0908920b4471084af1296228c456884725ce0b34135826d003616f42f9828d121e18f473a42d19e0a3b34224805900820f641ed8e071daa09b41eb83db0b7a17cc1688e75015e0a32703cf051d9a112402c80411e0a3b341ec83db04da381c45c884704aa0c047564e078b7a17cc92184cb084934ee04f80ce8daf1b5c7278d3b1bf753946fa4d3b9a7653947064d3b9a76010478294e51bf637e43f184471146101c2558e069bc7111c6f14dfb9e0a0f641ed826b04da5394028801b0b7a37e46fd8497088e132c4854d3b80820fc472d8245094218ec69d82cd1076211c1284e5b9e0a0f641ed85f30bf209cc0328df89a7712840208f0504aa21144558407088e0b3ea728df8859b0f5c1ec82cf059a34ea727c6d729ca37aa168c63d07e209141eb83d9094202a420388a3121e1f8416982d11a751b5e78286d71d5e393422a8e438082378e9ff82508daf0f2cab28e4b1bc6398472186d71c9d390e01a85f9089e01641f98245094218ec20388a3115a22943f1890f0ffe556236bc0351bc617e4227805907e609141e5955d1c8618f4ab389211072188431186db0db21b5c3e386b1122e238c72d8407114622b43f187ff084e528c0424e5b8956396aab3c035089e22ac204530b806a113c42288ab129612bc250930aaacb17e422780590066557cab1c251107a211441f87e30ffa1f9c21380850c4614ec75d55618066534aaafc03307e6534c4af530b8bf2113c02c883d108a20fc3f187fd0fce242c04280830c42089407c86b1261555761eb83db2ab7194405d828caab31f9c48584270db61b6436b80850c42188c34994a30f8e238c48b553baa7613baa47c0330612094a966ce67259a0f6c1ec85b304d950e6a1c8622a32f18f44874b73a32e3694a478b72aaaf3bf4733555596f654fea9f8d44a32f14548cb85330a762ddaaa9c5bd092d4ef69de887caa9f3b840e88e30aa7f0dac1b78d6ca59b399ca9f841729ca553a8ebd2cd23ad554621385ab09dd4f0e46c88b49737175c9e18252972b2e542b08b9aaa9f3c141ec83db237611a2aa6c53b0a822b9a574cae9152a14d4577554b87b20f541c255498b0a03ec100554791621f92544ca8906da2a2aaa2c0852a871fe441f8250aa83211412854fd825e0c1ca7e553f87b20f6c008826aaa7b20f43f1890aaa77236c4224f0587b20f6c781c61300e209ca74cce991e0a3c0c3998efe9e0b1cdc39a8f089d333a6474e87311d413bf61ec83db23753a6e77e8f050e6a3a6aa9cc6452469472e2ee8255241e472aa9bc0912a6b006c07754e9a3f653a4456553383260212a98c0a12a5f211440380d2aa5b175c02084512a574ffc12a55298bf21082a93c067087d5496054863f08fd548e05080d2aa431cc437e46f9908624c437c551f87ae0f64a8ec1470dda0bd2a8dc6450d15546622f9517808e105aa8ac9290ccd544e1269511aa02033aa87c4bd082d5436001800504fa21ac16d550b92661af2a84c86712d1541e37182ee9a0f0ebc6835505813e034aa81c63d1b1d54064018840a9ff114c2044bc197862f041d88bd2a9fb055c8ee8252a9f7113c2fc8059084d53e601e815723ba09527b6c4470bf23db2a7bc041293d53d636d813509dd33be6778b3506d63422a79c6fd29e324c442154ef8bc21b54a76c6fd29d72524a74c84704a9539e1ec83d506f953961ec83db29c7019413554e18d2a1aeaa51c53b2945537e1dd8950a9bb0f3c3a58910a9b7536c68483b119f5536e1da83bb1a8d536643a8894a9af1f3c9b8c22b26e15356020840329a74e2c12853c98dd64f22a68c74b0f01533e7e490f1063e4032a66c03d0499532e064821f03b953262f791d8a98f1c0c3848d9aa98b1e9c296544f840e214aa20c6172882119a9e5c0fb27954eae2b187490f86088c9d583bf289d517611680f928ba1662a61c0e3298308c40f554bf8066178418a9215810a485412a51bf843205048df54bd837e1d942ad54518f86514296ec22900fa) (ReplayFast.packedGroup 6 0xcd41764e2180820f5c1ec8df91c060954422881b115605648fd8409038612742218e1705ea387e2df85b70c5d386602195369c2f005401180ee9c070f5c1ec82f706260bbc3718ea09beb110c04b407f88e238c46fa83cb08e2385c2888df9048a0104087831304aa21143fe807f1036380c0ab4df9825237e2701c1210322380a288c6f12a3e144270bc04106260954422881b2a3e387409881570322387a6fac4711be937f62c184ee9beb3a4ca8f89530a1d029618f80a492a70f5c1ec86e306520bba1e5c471059238bc6fe8df4814b0954369813107ee091412083cb107a211442188d3103624c427784f123ce055c37e86ff0a761c640ba87490ad606a410e87bf0e8247544a98057112608043f080a50a9d01fe02b818d00fd37f617b831f1c1937d6751803d2a3e3ae412a88451036479c0e98ebe9bdf1b4c8f546bf8a3e106426f447184a60f5c1ec91991bde515436782f708e23854127884312623a8c76282951e4e3b0a32cc2c50c5911c61ec83d728aa0bdc02094eb07b20f5ca2a832705ee37bc367919908e2388c70986fd0e6a387a238c3d907ae515419382f71bde16dc2df91990cb211c435f8e8d0e6a3aaa35fc6cf0082120479388451156102422185b70b7e0a543178f0688e301047848255108a22ac23884088cb30f648cc83d728aa0bdc6f786cf0dfa3bba238c4430c5d094e122824107ae0f642fd8eb507e2010423891991bde515436782f7064e094c41e8845108620fc48788ab12621f9c32c8e230d7e384a32cc617052a3a6412285fb0c3e47ec37e86591e151afe39986fc88e33ad42388e1100820f5c1ec86bf1c821b8c17782f71be91afea8f8e3500820fc412285fb04820f5c1ec83db0da637f417b82ed05de008c2e2828d1c521afc906890f0c7a0a5471f4dfd808237d612988451156102435fc4511c6d11c675a804107e209142fd951f04823884129883d108a210c40d88ab126237d48f4895f0812114477988d302621b4c8f38157121e13bc27886fd0dfe08740ba84710e9215a448d87330d7e06726face191bea0a3c7384df58082094c42288ab1036385c6fa812907e205648fd895f038612746fe4e17908a22ac40d83f1048a17ec1eb83d9026205648fd895f0386127470b82f51bfb005401180ef024237f270bc6cf0dc6385a710ceb5008209142fd951f07ae0f641ed82f7063e0bb4177812900461b3c2e286e3051a388c73b8efb04a2385e1f88245048220f442288d3121e22ac278863d0c7e47ec2a48f0b1dae1274a9c42cd897654e2139c54b08fd091672482cd1ca239842eb8245093a399c78283d907b6392c7648eeb1d02388417b824f108a201c4558e751c2e37f403282730b7e37bc73f8eb5088e101a73fc49d097a3864aa795049c2f39247758e511cc2175c73382cd1d02388417b824f107a1f8c73a883f0fce211445587fd23723c1476485f91c9608fc122844f00b2385c3108623084a020c75a87c70d2612dc59a89391da1392e7248eeb052239c2724c6550f721eacaab86cd048a399ca728e4b1c9139e61278e6fa41e19a26f9c44f1bc50b3612282cd1be612f43dc87ab2aae1b34725c3db07aa39926f9cdf31c9537ee1ed83d5058d37ce1228e6729ca494c1ed83d50d020b1a166ce6f1cce0b346fd8e611cce3c1475785f91ca2175c22780592ac50b367378e511cc2175c16694d31c2d0b367378e511cc2175c73382cd04aa0c046f942cd9ca239842eb8245093a399c782884511560b342034e6f9cde399a73ace5100823ad47288039048a12f470c4e6fa9ca39440198dfc9ccb03941634e61aaae3b9a72ec0a108f9385e7288033048a127470b84069cb70e2ca864e599232188272ac5f90c41393640088af08f9392e733955729ca39263dc87ab07b60f5492986cd058d391642e88072a0938ee1ed8e2587aa494c1634e17aaae399c782845508923b32707c779239509167338efd048937e60988df587ae0f64a8f82f50dc63bea419c7e3114610221c0c7eb11690be61ec83d512ad0916966824505a30b442eb85d51c950b4676085e31cb909169668e6705f20e0412294e505a11b5e43c883285a33c147668ec11c12112402c804107b20f6c135826d1c9e006c2de85f31d120f5c1ed828d1cea0954756883d071646e43f19285084a3b542658496859f16f434542459cce4b341c082f9048a0b3c1f8804104aa2114455895f05f20e04a72804104aa21144558f051bf2111c20442cf9cce4b341678e0f04a90b3e41f87e71cce3c149668eaf0bf20b3c36b8622859f0f641ea8733070a3a3a122ce67259a3c141688e67259a0e04167824505f2396c9668ec50bd61c347338f05259a3abc2fc823f0caa0f641ed824f107a211441f91b90ffa1f9c31186210d5e1f1c34585bd0c8a191c1398eb11cda014403289391bea1a540198b350105383e0198dfa9bdf0f5c1ec8deb82760bd267dc175292647440cc4b35a9c2217c3f8438187b20f544ab83851c8d0b3e16782f91c960e047828e4d1cba111ca728e491bd6389472c8467031e2cd21c0ce5d1cca31643988e58859f0be478282cf07023b3475783f1008253946f78df88703391467d83d907aa2cc41c08e9c99f7539c67d4de380b2021267dc04107e63164a728def1c1e1ccc6f842cf9c8a33ec01e82f91e0a0fc46f18ecd059e)))) (q (q (ReplayFast.packedGroup 6 0x1042034a478bf217ec83149cd94ba56b452383af139956b61d883bd136d29765198a5d076e26e2a74c5e329d153fe2ef94fea84f08c4a1355ab890e041426d54538e56514aad4c6030c0a1eea74bc6091d2d54662f49518ab4f17a48ec52fd8ae24bf2ad2c71b0689568e13f8ec6ab43165ca2d84ceab3f13ccacec1b50ab5566e32085e50b9901ae0358218ab3308c407f82189e973d2cacc9593089e4502accd5911e993d2eacc95911e955666ac99132ab2f111c8185595ab2a0c1c18f90b2ab2b3f9c1848fc0ab2711542249156ab233d7c2238f52ab1f0844107958da7920bca2c6c58d02020862ac5c2270331562612383fb0c26491a4d0c5650b29267e4cf89a10b99561e110822b044e2a0aab6c5332ad9561647b88d6ab070eb41d78bce86470b2c19153778d2603e444e889b1022233c49b9377023156067f0903b063e460aabfc6a30b9955f607b947525d12d0e3e88b42aaf703e434984cea9d30104a7455798f521ebc3c455778eb60b741d3820b06b155d61199240aae71a4c779556f835255baab8c22303b555be11181dcaadb1f24a4942d98daa0b629fac7c904524fd4a51556b888e4b62ab4c54b094e301a5bec56316f9559e37084feaacb1b8c3884e81807a3a0246fd49311be2532ab1c31304a9558602180652abf048404744f18a9613c4139555980021022938c23f11fe49c449c555780665022742c03d1d09553e2838460aa9b1fe440b4157807a055aaa1c0430129550602b9544a59f1bfc02092cea42b015c90a4d2b967634ac59f4b3b8a66150459d553b86920bbaa87c5ed0096543aa9cc8ab080554de3f1921ca34f08b48d35197848617448cb552b86e254860cc882307c537662b08dd8aa1b1dcc37b46fd8da61bf2a83c02302d5534e02b91e4a93702fc14b5499900e5502a47c13b02d55156a158408a4c7498c8fd5305843e4c12a21c5fb00ae097aa04c5d704a14f4e2518451080d4f1e11787d107ce48a496144e98fc213a44874c0b981615946d953a18fca22c4736538da88613329a6c0f9045a4d2e9c38118a63f0114985c06501294c0e09d82f2a5cf4c3c35d52038bae480a701c54b1c054b36371813b06560bca956c1d501a5498e456880901a548964a789149b7f15046df5211a5661d02906c63b094a152c23c47eb8fd622a28f5cd23178e159469051e98b8a13fa8efc0bb0ca2126a8eac6e305e547469cf877c9e170104a6991fa973b12b48fd4b938e1a1e32582cb05173a2e4c2b88b96973b15942b58b9c9e1303ec9e34f0784463c167778596914b151c47488a49dff04c436992ea9dfb1f3c349822b1df73bac1f34ef78d122132779c7cd25d23bbe98786bc87c31f3c1f04eeba63e226a773c22f0fa21d242b183bb29be4e7c3bf4ee1aa86022276ac34906f934ae29d8d2a9da30ffc9314ecf85820e1a766c64509251e0e3e187829d9315cc064821f0f820ef49c694089d8f1d940df83a89d8b0ef41db8b4e9d871f143a493a09d830eb418592249d7f15042b6873d2566165275dc07126993ae6959873c960b2c14a4c8b069d631f4c9084eafa8561882756c4510baa3aae39b86229d4b080c9a54ae9aa9a2ba246dc5d32a4113be40d88db02ae14ec2774ea380be097a74bc2a7248909ce05084a704e52066442839689e316b4278480590322012747d1e709e2234c40a4e8b8f5e155a744c7b30d993a1e3ac85569d0b0c640e78e81a3be095273fc645092d39f632884989cf74f041284e75814212a40674e718da604d4a9d948e9c93028431d8e489cdb17e42278059084911f631d847c9ccf17eca354e618bf2113c3114e4b90961f92724c4a908f9390625784069c7f1eb43d38e378e161e2a71ac72b293538c621c844100ce11aa447c255078e223c4204e2f807200cc78a4e2d850a06ec1d14e0d826a0c0416d8e0d04a9216e01e838b025e09f442d91b910da20f416d85a504a938ae98191fa9c47212c41f4e119ca201fc7088e231c560c041838e2c9c573a9c02085e304aa211440d8e231c6204bc0ac81d31dc1388e2f180411c5639ec18c8255108a206c45584091c4638ac3d58209041e056c0f48e8523925274714c5431849388e0e98e869c431f442cb4e1d8bc6010412a4e158f960f8c4aa873c9c23394403f8e151cfa09147178e110672552c7474e11825e0c1c01e82951d860a3c2ee8ea31cda09541c5883d10d20b52706c8691079382611094089c0704d436d84f09bf3128431d866c9bcf063c0424de580160b6a4aac89f12a9254e3e5873d12aa227c1f345118f960f9a238c4ab08150f2e07b822b27a501fe03f8e5084a71f8440a40a59092097a03fc2c900fe178c2f08e0d1d8a0bdc194832b1d1e38bc01e8df9299a211440d815703223aea03fd51f07ae0f6412984710796010403f80a51c3a384409885111c461b8c4a982f51c26380c00a801d04aa211440d88ab02ae10240c684430122379a288c4710a210296a8f8e311c423bdc714831f026237940208255014a211440d88ab02ae05648f48409031a070c24e84431c323822714d51f1dee04c402083d707b23c24371895305ea3a747018015003a0954422881b1156055c204818d088602447044e218082547c1ec83d52a963884378831f04aa211440d88ab23d238a40e191e71d2e0cd45984e29893a1bc41eb83d91c2e) (q (ReplayFast.packedGroup 6 0x2e4a5cfc3cf25e10d060b9834097330ec45ee4b8d973e372c5c68b989b97150429d8dca971b14cc5c656ab8c161102a4bc661292d5aa608084da9afb1f243e58d7cabb31f2caec55db8f96576ab53c033242e0932b52cf5b22a6113c8bc56a3845e088c1148afaad432f345e7856317a5192e325828cad3f3d6c89e844922a55a767ad913d08aa45e2b4dc18d1fbd5a66a298b68ad2f17a4b2956958c1610e2b49c0ff02fe01cab48cfd91fca12847ea5641ac822dda5b4cb8f16d1350e0ba81731a851d0eb26874297cb0eb41dc83bb17c95a363e5968cad1f2d7410e8beeaa4305d4a9056718bba3b820efc3b92ce2501c0ef568d8f8a377ab45c5730ad636b2abcc7092af15a263248496ad0f02b40558218ab8b5714472529385ba4a4cb42c20b06b95a0e28585130dc21c42af0c3ff2bc15a060c1964b06c159fe3df85410ada1652b3ec3770a8215bc96152f18afe4bc44d04d218ada158c690567b91c62272b3cc56b1ad159de29b8b1caceb26641b78a2a9c6338c42305673919e2272b38c22107720f8ab37c5bf0b8a1ab2b36c37118b159ae1ae835b02fe4912af6c7c3029e15c4af656698dea55b2b33c4f50a5559961058098acc71034289566189c6528ab2fc04902d559760d9965b85ba0e9ab2cc24704960d6ab2bd2b30e7d57b610e8595120a240c410924d2bda0662b2ac6030c55594e3018628aca300cc90b9556aaff1a9cabf441b8a76089420d564f86e2548227cc4f92b395486113814f07725482b26c3ff07f6149ab25c24b07fe1bb42e656498ea606b42a647978bba09423a1d1a10a591cfe3a187970e7d591e27a8526ac8b13d48f152f3845e0ee49795643a2f244f42239152ac83361c2a18db2ac7f4e14b1ed3e52799164e11481730b2520c63a481a90efe20c40ed563b82ea4e0aa0ed41d29a157061bb95c0a4331efca4383bb0dea4862b1cd0ed21ba111c8674e8182623a02b1bc7bf0ada150411494510f363afa20dc07d083557ae0a795eaa5bf1f242cc4593a5be164a8ffc14f06ea15043e491ff2b8558d616e91ecac67422c22a9082ac63060c1b055eb877e57aab17c7c90dea52462b89465077e524295bd2b70b2d58b61148225157958ae3e48ccaab2b56548208fb70616400ab14c5351971589e7d387331f55589678b8fa708aa3e6ab11c14f0331588603384daac3f02b40e0561d916e3a8ab0dc2dd0665207e101855a883705d420d881f033958662b883bd25851ad63e386b48837150c0ba841aa3ff07dc8ff561785ba4a4c1058360ac2b05ccad247e58ff21f92b01c61d045e580a979c56f25e5584e3e892f29e9f1f247a7441b8836584638c851e9e9f08a47a7560f8f9a1662b06c17303314ef63e685909e9f0d1c2a093bc9a27344c7a7560b9e6240ac22a903cac0714f4b0156098bf22e6ab03c04123f5358629f85411ac1581638d836f0e81580e3e695b30b315806208870f0be13b860198ee0abff10ac3565219a432225a880c7790eea44023b5c76b122110a63008428abfb00ccaab844f00b2485aafdc18306bd0296052883cabf314fca535515aa2a2102089c22d0a7a16648d281129d47180475155f7840a14b2afac205239157ce2269156abe323bc44b4d3b8072526469d55ef80725264068543b835250eca31458d836e163245dc8bb08fd38de01e8250833f1ebc3d48e368337067c0f9819aabdb07dc0ed55eb8ae2519492781de90531f0c4144dd18002101a5cfcddb173e14d46e855e980da09c2af3cb23190e0dac6335383844e4e0aaf2d22106c1578e5918ccb0a7632daaf0c4f70055577e81c902b08a63cc29f6c0712489474e38d91d327d9577602b95b8abb7089caecc3e312aa1d0275cc6f51d7216627aac6f529253d3e7b28f551e9d575e11485410e3605cc3e48599120a208443c894f2b4a0664185873cabab1efc37a873caba7004c00d8094aba31c6c0b992baab9f01940318360ab9b1f2411485410b31572e8f8840aa35b46b412f48b790a222dc90e55c9888a40c2ae3c4a909994d5e29d9356ab7b08bcade4f2d80623cb2ae0c2272b81571644f83e2ab874b7c2cc55c18a8256f2adfc13b05e14b0e9619229114156f63e893bf11414bc63a992f0ab77050427f5211a422166206ac71b0e81034606a800301a156e601a808324c2252aadbd2b30b31489691287408d6b1ad43a095b5929e24d2ad9c907126e1ad2ad8c23103c956be36a812f05b53abe7578406ab5b04bc16c559b929a1cf273cc5dd1cf1383636d8e0c90b70c0c42d4cfb8a7633ea390c5830e414bbe11492eea7e7092c9f95389844a4e228fac5db23e94ab604f92acaa1b1764a8653d380764f4a6f7c31d1bdd525e2b19496a9fb00f4a7e52dd8a7e4b7259ac6951669345e1898d16a94b088ca5253ed844a4fb29b7c7cf26dd4dd6115937490530ed441451ef87b647baac9c6032b355646ac99590ab1f050cac749a184462682abec22d2af955be2b2956ea7eb14cc9fa556b80720942ab1c03d2ac555262ea956a9d630f5c7584ead8bf63ab25cec03b173937e62ed8df8a96f0f4caa453cd81f64f329c2c1ad270952d611593aea5eb08b497a4a5d8bc62972717c0411c5d4d561db94b6a33b1d6ca5a496784424d521f8c3f112cd257e1f8895e9273090c49c48ff847e23fa450c7d1114116262c4919c94bb) (ReplayFast.packedGroup 6 0xf4c34d950905495e56a5c8116a3bb00f412a91dd02a15e4e349973caf23024c030806709bd5e3e033809290331a243c841f183e607c440c41f79132225443c888303ee0d12bc6c6250c4e491ab87c7c72e1d57960c1945323c64fb4af2578b8e1a1e42bc4c38723d95e1e1ee82c6a77f1f2c11792270a7a4efabc2cf092796056e467886482ab056c0028154af07181c22e862caf0317942de862a9e0f1f34783577f87622ea2bb9c3fb2ee55df66378bad075e31ea978cbab19160edc6364d599ab24bc2159c2b32ea55dee664856b176d5de6867845121d94f4e2ea93d29bdf17646f7529b850a4a6ab98c5e32e615ace3e496b2ada30894b6856678e46599a6bec7c71af958561b79614ac8f1c8cb2354ff806a53fa27cc75d09f15dde3ac9350abf71cacafd53ed8c264fb2274c3f709d146fe1fd91be8a33160428c538d8b0a4e3275fc7bf1d7d13be09884eea88f5134a235713ae26583abbacfa320723f7c88d81cf2bdd5dce30585ccaee343bc7c484af219d5dbe3e485948ccb1994bb6d1f10805544e01c95129b5f12b47c44c0b981636babb5c015003a0252bb4cbaf18e20ebc63e57678e1a0ccab40d68123c55d86bb0913308964502bb2d13d095a3e8ab58d6b11b35007e00b801f01295d8e885938b20415d86222845122ad5d7e6638cb50a762c82baecfa322c6128c89e575ba0723e8c843970b22f15d6630186acaeaf10aca294dc58a763712baac24f29e21c02ba9c0650c195d46105855aae9f15d447b88a6ae9b127c7cf574b8172154c0e05537aa6e228ab91c03f00823eda9ded7212e45499e11b9266a5cf1f3497393bcadfb5bf4b8453118f9a4c4435d574998f632641bb8b16ac5358a45928533163958a62a09628ae775cecb8457478f521ebc3c6574585ba4ad2ad9c7cd2b66165ab93d727190d5d0e63d8b4319295d061948360ae7f31f45a18ca2adfb4c5cb7e573da6665cee98b9706a7ff38742f1804127fd5cceb998384ae73177c82657379632329c1bb8c7ca71738749c58a5cae6b0cd4b99c34906655cc62ed85d52095453e2eb85dd0bc6453a306c60d24895cbe81f84a120695cb630682af24895cae2fd8b9a833f1a140cf57298da61bfab93cc75075e2ee25ecc3af17b15c966428bb7075e31ca782c7cd1e09362e8678f3d08aa43b25b1cb631b155c8e64c8c950a822c5ab90d7210a7a14fc59257219642150c6635633ac663cdab8fcf45223e1154884521780ae485ab8dc0572e355c762ee85d120895c6e2ee92178066485c12a5513813e544ab8cd50104993c8e01e8f22ae2f177412a57158bc634ea831c05900ae418ab78c70b0be15a3eb78968eae271f347774eeb8f9e3bac99a4bd9834e382257bcaf717b15c4611383772e115a3eb51968e95ef0ddc57b570fac1e1874777570d8c3a1af24d2c227134959d630e91789ab759d46ad570b8bae34eab84c7cf07cd5ad62f194d496970db41bb8b4aaceb5ad41bb9674ae0f1f3c35d530fa61e1ae20cbc227032d5c169df9226a6271f3498957038a82150c6ae5701841602f2b7fc22f0fa21664914932aadfb1f3c35b56fb8f9e1adcb7cd31726655bde1028213024d2d8e2a08b62adeb2ff42a08afcade70fec1fc8462ade35a8c1138221160d35666ac83b1077a2f826accd59075e309ab77c0e509855bb60a3850eadd709fca4156b184fe0b9495a53a58e9206a42b5854c97b32f641b58b08a457519491593a49ab75ac44d54be39ab60ec41de8be29ab730a41d78d5aabff17acab255b78c1657fa75cc7c91d7155b62b68596a90f1f2429995b72ad9206640c95a491170f3c38d8369059625a443f888b263756940fbc1f7072d4bee116931a8e7f1bd439f9486a26b4bec89a531b819215bc98d473f92aa1cfab74c9552ba95b862a196e0adcf11bc7cf4adb95b60efc56256e5a44238d2b71c05f04c15b8603e819aa9671ebc3d494b2adbf059c0f6522d8f7e150491655218a765482af6c3750a8257b240cc81910ed5b7633094d0adb71c14199492387660ed45f9481d903a248ab59c7cb2d65338e07c80f719c55b6602180ee83bf053c0ef5679acf235bab6bc6f50f7e08ac1b994df2dab2554a4956d386323f9ab68c227043a2a72b67d0ed0e6243c2b66d0e922fa1ccc8bc56cb8c821a2ab64cfc5211e0c1c80356c7845e1662b42c6850b9957de4a2877aa5e71f4497952118f921c64299921096a32d44afb8ad906ea2a2aafbc37106e62a525a8cc59158a0ddc5434ad186ea044a567c2dd2d0a0e9a566d5f7239110a602f842895132b34544837706de2b3a566cad9152a0dac5684aa78e921d2c5a84a9b954e0eec1de8a9a954f2a9c1dc8acca72b080c8e441138f9201f49ca81fd02255b1689e917b0942458a674c53519d1339e2a0853b19cd5b0e09e8508ad834884966850aad7f005c01280eeaa6b0044a9a56bd840a0d7ab4dcf5b2d3643a29b3c7af0f524d9ab5dc15d03c95ae61de943aad6f4f041274af795f60db457b56b5acea0db44ca56b38f7e36023cbc0390f2d5ac652d836b146150762b8941cad5f0b7471656ad8e0a0b841984ddf850a02f26eccdd91bbd51863e583e2a5e32fbc6a683b71b0135a62b28d689aab355460683b117bd3556b0c83af1aa9377ea308dde9bb351846dc94611bb1372e80f909d0612448a5eec7af0f52))) (q (ReplayFast.packedGroup 6 0x15942cb52df845a4b7ab18c72b2c6139167229502afab10acbfd4eab8bf63aaaa99c0572a6553aea7592c8a1470e9caad48b5afaa22d2314c5bf0b6e18a27e9c6d329d93efe184831b063e3efa7e1cfc3060e0c648514fc39fa60c047e1532fa65e045236bc1730dae5852c2fc21f01924a82c2ec3af26695b961b5973aa877069c1db81dca81b15aca1d44378d4210dc26f5283adca47b25edc2230aca49d4a06854c97834a0c388492397822f944918bdab0b703b40f558598142075425380d2a71f2274467869301f24e3c07c889d1136204449b8117297202fc32a84c4a79f162c9e756b1a7920bd2747c5b70d15067e0cf96b089bb0ab492241f589ba1ea498a411b82623a1418c85a51d1d045608a81f5023513f63e388991136253c49b84fd0e81615e1e881731069615610583a6b0a71f140d4856b1c11614607c94d6b09f1c941af836105c20e1ac26c597281a153aa3ec3af266a069ca3e542ba856257ab6ec75b109924f63e096dc90ff21fc49e530fa61e4ba20a9c3b502a5612e0da923b052a07aac24c37b2bf51ede3d787b70f5256a491f58478a7e1662c22c6951ddf1f3477797a6b07b60f47d55843864e0e1ac20ca4b149200aac1fc5d7049d4c069809034b07b45142579188b07745042579184b0731eccba9835ea85f191424c50cda19a3e22066d42f019960de1248296b06b1304b4a84c8ae731754b9c5833895e40faa80c03904aa540406558318bca60b4345582fa2f6458c2548fa2b05b16f42da862ab05717042dc862ab053170c2dd862ab04f17242dd868aaf3b171c2dc868aabab0924bce54eba3c61fd2a6ad45327da57ea9e0c2df06b14c6e2f4860708b218ba8d6d3ef03c9392e725825e9cc300dc0e780d2929b17747378796910f17ec310487587ae0f6419382ec90df089c1158a92903b18f433645f5a862252a1a1c5e129d65ca2190c5ed2a3507fe25c804b01dd07ee2f1845329a907de0fb85a30b4246b413d41f784a2029441e85a9237209ea0bbc5d72aae4f0473040a5814a09420a9c36905961c6c3a587bf0dea21d4437894d12b60c8c19095d50e761df42e88177110e4d541cb81fb0356222c35885f502a507c611981e882a700f41288845107e206c3f381530a8618820bbc6f50e961efc165836910ea256c3be86550efe1c6c4a6873b0ba2185c43783232baa0c8401e81f703e2254443c83432c2a56942fd81ff02ee222c34686b1103a4c6c9348b14903b15c429e8153103a188298dccc5190a1f6c36641f186d20b2c0f8487590ea220c98d5825a7da042cbdd5229af4e48a4b84582381ee4fa2354c3db0d521eeac10c23101c207aac0fc59d040614042ad87a50b35157e0de855eafc7010cbf1581daffe5fc42ae581b8fc61082c0cc77f273e5182297c52f09bd605e1478ec6b02b17ac3455813affe1734246855cb0230dec42c580f890612fac06c1bf0eca0e9a4b1c963113e0f920efc37103bd602e2f585e70d996026353843509bd5fc61fe85eb2fe11b86bd886e10dba08542954e758f521e9c73a455f837200aa248c4f32c8e522c29487ad0e4e082c8d085cd0922157ac03c4890aad474e1b791d2b00b011404a5407a80e0f8ac01c42d0d4e137a297c2130a5d4dfe0df937ea39f58148e79614b0031f549ca9318afff1d743b085ccaffb1a844294dad89e636b25cec5df17395fee08084deaff3181439185ccafef0a9c9f657f585724fb2bf4c5850b025fa2bf9c6430c8a155abf8c6450b995fbe01c8480815316142c080a90c7e0fd2be5d7d72f965f82bf6c06708b60252bf5c04708b65e3abf4c8b30fc622fc451847b0006101abf3c06708c15f9636985810b0613aaac2c5810b061b4cbf0958509d55f862c0857f2fc1237646e884711fd5f8e058802aafc31dcc2ba57df8a8e016447387e308455f762c1857f031e151cbe788d311cd5f6e47588b4afb316142c18c8d193a10ac64f57d78b0a160431d8478aa5316142c19528afab23ac2a351b3a3665f3abe9c1d12f9e56142bb57d183a215dabe7c5810b0604c427657cd88f65f2e45788f4af931f8ca7d57c78fb249b2be2c05908455f0e17b93fe814f46e4053827d03561f8223fc63b08fd5f06b0794130a3d5efe3ba85d90ccd056e07d815aac2708bcb09537d8ce64df28e9c54323a539f605d8e7caf7701c4bdd57bd955601f458757bb8c2610f2bdcc7270a595ede2de85b50c5d53b62f094ec8dd31ba437287baaf6b1c8c3dd86e90a5d5ece2f68416af631b7c36e87baadab08ac3e596d507cd5ebe3b1865107515eb60af8165258d058e0ae8163258d4c1e07d9306af571f441179704a8d30f9c0fe8899104251a2b42c6772d095ea620c9480a9731a4c35d526b845652e28edc7190a761d0273ac42b24d6084c26f4e499cea476c72454b9a9720462b08c1750a765842a34c22528d1208e4119708af4f1f34a5357a58856520239cc7c7294e2414483894f126e1ce427ec79f0d7902261bb9226810f13f42af40018112000404340e982c603a40f656958c8a126a21cc4392d2a5e8e30787baaf4356a43145797a9b65e5abcfc61d18ad5e7612382b4a75b4eb41b055678a26559c285579b8d2a5c32bccc22b07c95e5e6b183ad1aa14dde11587cf26ee0f9242fc6950d76217c152570d8f8e5c320adc69b2796056c15255098b0a) (q (ReplayFast.packedGroup 6 0x1da46fc8689225525961fc83ff0a1115361fc83ff0a12172c2dc871107fe44941fe9117224e4f948ca43ef92ca40e44f583f907fa0ffc1f78a1f136a153451383b7077a2874013937f24d2271c9c591488a9b0fe41fe8689097d0fbe4b29039047e0fbc1fc83fd0a9a25be94f88ee87df0fbc4df83bf07660ee45358a3913ca009c3ad93e5142e0b04426926914ca261433f8a6714d21f3440789a092cb40e44f588ef00420fe400c83fd146a259489c8a5d115a211c70e8301063242a44b78fda946b23bc01083f900320ffc8a38a5d115a211c70e8301063242d44b78fe892cb40e44f583f907fa513451a854b12ca299251ac8ef00420fe400c914914ba22b44238e1d06020c6485b8feb12df25bcc10929e93d727ac17b8a15a7fe40e24f5c3f92279273e01985dd1cde09424ddc63b094219a2477c3f907f65a7c477491b85ba0d6c1ac87ad30a923beb7989ea919300a400c816a8cfb178c12846018c025b8a28dc5612c7d009e4e78a550cfa146c52f80290042009c1fc801907fa23bc52688c93082285451a89bb0446246a51ad3e5004e0fe40719834942b146c52f8021003200a4013867d11de2324c2093e514a2273c52a83f90aca60d407189ba923762cc25f48ef87f60ff4b5448c98a36297c46493e514a123264e78a4d14aa146c52f89e5142a158423793cd2c7e23244638a3511de240448d89bb27c609d4bc2491b92361e54c3049cf8cfa146ca0a8a5e8cfb2794163851b14be008400c8029004e273cc20867d07f20ff425f49cf893a146c52f93e514a262dc52c8a4d2dce29524c0c0f7110b08b408b451b9302221452a851b1376158cc4d4981939e19544428a550f86279450a98b1017e296c527898094b7146c07089ba939f221452a851b13764da44f28a1507a6497ca268a510ac6273c3e1857f07f20ffc488895b0ef61bc42844a5987fa62dca568a4c949f03dc525c22d145751d42cb49998d2a4c424b2c0ed0981221628d93451375146e1fc83fd1496146c10f89810a9b0394260451b94f6296c3df93691496497c4f28a1507a662744cc8a552f3a25944429355059225a40d38a5907fa0ffc41a816d2c7a293c0bc8a2b0a3629442ab87ad258a0d8228dc9e5142a0f4c52d989d0f7e4da4525925f13322954bce896914f6069c52c88352c7a293c48b889307f615ac2a685190a364572bcec5810b0a2944a0c8a4c94f729ec10d89990b3a295253dd36907fe0ff451a937f14a206a452d87bf313a279450a83d324be16044b48a59106a58f453d8a4eac7b05b4c55536987fa0ffc3a598949333497c52d87bf313a279450a83d307fa0ffc2bf82230ae226642ca89011212245ca6e9894a4bf279450a83fb07fa1a3434d84d9149926662a0899894f705d44cc4a5993ca28541fd83fd01ee03ecc5a898094971da452c979d14f6292ca0d898094970ffc1fe876914b25e74c5b8a4d24be4dfc51a89e5142a03ec5258573043e03249b44a7b8ed22964bce83fb07fa586452a82230f86292c2b989e5142a0ff41ff8a4d0b2e240448188c7249a25149e693cb14a24dfc51a943b0952625a52cca4b13ca28541fd83fd07fe29ec1db8a3526fe497c52698b714b218ccb548980a4bf2944525857313ca2854237963d24bd29ee52581c3004e0fe400c83fd14f6296491b82c501dd62de1fd83fd2c3129ee4f28a1507f60ff4319898114f662d6b548a4c94f7279450a86950f8215cc1fe83ff0b0a4d0c528937f146a24f44ad94dd139f627452d49c7938e29ec4e758b38caa19f452c8693262162c61fc83fd098e48dc52558af86a209c2c56c22d262129be2a08a6eb1570fec1ff8528b153080c92058018b9616e41fc83ff0a16600428458a7845a4c4ac52c23307d9628e7ff82b4b14312848b249e5856e279253dca7f0aca29ea9f2c3fd07fe3a1a53bc6932625290653b8a41076e20c24e3c9c70ad615c453b49c79396158c4e3534fa69e4f9448d5369a6d2627e064943ab13b0fec1ff871b0e3228ac71a8a4eb1375134528580182ce1c42b73ca4b1302009c00c83fd27f660044dd80ef14a20324b73589981f2128c257934f249252e2b87c53d2e1d625e1db94d0a34f03248d3582b87f20fecc158460b12b28d43a4937f14a1624e105820503d1586635084d8a89b06d4a26479382161e4a0aec1af02ba07a2916c661262133e6114922d19f25852683d6191945248e1de892297cb248c5f28d06b12343c4820830d224558665d796191951623e16e8386b11b183c39595269bbf06ec6ef588b8446159495b588987625342c43c6410c861eeaa4ac54102e60dbca4a5885ac322a62c41c90511c25842c40c375189157b61df95ec9c87178c721587f88625a063959680b0fb0c54186912cb0f71a1c33c85ccb0f3322463b83b1199d4e166418c6d270a31fac3bc32d070d61d68be8fdf22c640e49389086b0e7447488484ad1f2d53ae8e094ea9c0f16d4703573182ba0cca8a7d631028e478a817c4a121c140b68a79731205e1744816587199960dd462b410387b6040c05c8218aebf2edc5dd854115e558a6b14975eb0df328c58c8541194d61b60be852ab0d71f9c443583bb0763e9aa18c3f1007650c2c34c0a1019d59161fd84312c8a1732c33c5db0805619680a8731203137961c58de504f9618e35096aa97b706a45ed58618446) (ReplayFast.packedGroup 6 0x271c0e189cd26a60e4c4ba89e113ba28143e2822112ce1d2c0d3869528fa382444e8895112e09dc2b9856b119e4954441894513de27ec9aa94191cca27cc32a858501f652dc26893072df61df4a6e805d0ba617fa732c3930532092473282969c13259c44b89450f8a069c124988914c238224e3ca11049609241d181b313a63fa44e350b58db6396c7064fe993c20ef44d749c793a6092c12483a303660e943a289c713c227ec4d782210ad6614c53093a293a70b044e94fd381da367611993ea93a70b0c93489ff072609244bd8a05142208b434a89d313ba36744d782331c4655f453093109c47158c2b689fb13de06d4c2d4d9d8e9609241db8571034e4bf49948a618caa526a4e9c9750726092c11e824907de203ca3289ae91a309dc2ff4813881a119a1c9c9d307260ae44bd433f87a2092c1238249213a41fc19f905c87270e4c4e982b713c10e4e1c9822d13a6388c3e890b510264e5c9958a6113e5204e4e98fe901f23f4c4e98393216a0ebc1d88693142226bc85f84cd11a2231c40989011266451ca5492e91b3a12c44f75147848e0924a5980ed314542fe236977713f611bc4f780ed0d12131285ac2bb14093f4e7e989d29fd3388c4f94a61913624dc44e88cf10221a4cc2893772f264e3c928957b0d7a12c403a84190c2e11a45304fd39fa627721c9cfe913fd0cfe1c8833d87260cf419f92baa15303e4935508fa0060c148205029881a118217ed003201a0bf47db4fef89fe14327f5c22b2e113fa62cd8249048e274c3d48fdb856a081c2ce4fd3849609241d183a5041a1ebcaea4fc384260ad2785c22b2f253bee1d897989c57195414b4e2382161aacaea4e0388de4d3a6cec6932e0d364e0da98349ab70c1c0eb4be58fa64f4253fc0ed0d0260da539c14b061629ca53ec56b137d29ee2b7939694f31f749724a75840a4902539c24b1f8640a24e3c1bf138d29c61258249256929be241943c8d4b1a9415a4a6d846a079a535c37b2ae929a611185712edd299e3d687a731520e9a0cfc019033d26564ca94aa85cf0b9c1d540d58f920352531c71b02e6208443c894f03325854526c73d148b052ca504a418d565a2216bc2610b560b5a51ccd9d17fa15ac6c94a358bf6175c3114a1793de28143308a108127011c04949e5ad3e285c4f284451ea528c63e8926a944f0e8c3b34a218776303250cc9b7147e159451e49b39366288c2b28a20942f3d344f2c44d08a644ca4e5cf97223a07447e749c7849609243b283aa938715c43c0411b839e046a4d5c7cf1df5269e2f2868a934701f49354823844e208cac5499f8bbe10224cec22d2541266e07c934a932f18047118e1c932b469447849938f8616520a8c00902a126463ad92aa930b1eb43c647e58fca02124b7c7c70c3a474a43ec2272e1121de30d920689cf107427392ea90e308a4ae143818ba60e0448545cb8a9615ea2e3c2292cfd170611692f68b7315c495343ff85ba0cba1fec6952e1d0fee1db92bc87f3080c1d4432387460e9410187a5248100a60d0984c804f03b40f64021abee240a00cc02100520fe400c83fb07fa0ffc0138e352c9a14a43d387ad040a47242ab8a4d0a12142c0a5832302d60bdc386832d138e26141a2d0d527fe404a191c3ff07f2142c0b39801004e0fec1ff8e350b9600a41fc82f10a124d7c378832306c6629459843238b720fec1ff80270a520814b2687a723921ecc1fe821309c226743d6855702da1c4c71a85c1135628c453c8c59148a08a40d682cb068a21f443b94b710e2286419183ad13c917062dc83fb07fe009c29482052c9a1e9c8e487b307fa084c270899d0b0a1eb42ab816d0e2638d42a087c9132a268c4c9899707a21d4c16595a510ee21e4438891506461a6c1d689e5132116e61fd83ff004e14a4102964d0f4e47243d6802907f20064284850b0b7229fc386816b0f1e0a5487245b987fe0fe401383fb0a520814b2687a72392269c53e85091c6a142c8cc814b0de20ff43d6855704161da43df9801138e272c10e83a71481009e513899b14e228e4513899b14e249a401385c70b8216e42e5899f00520fe400c83fd07fe270c284850b02d629cc386832d06560ddc53a83bd217242ec84790c3200e25bc85f499b946a266c29d8539142e298a4cdc9ab0a6e266c50bca17305528e69fd9800944f289c2998a38933b29b4537899c94cb08843e796b894bf0ef4c29486b8db621aa52ec3bd272d28d651a8a7c94b71f149354a5984ea0a5a52ac7cf0d7929461118a50942f0fe41fd941b142d294634995b2949f08141059488949b293429f854314f929364d3853d1355289e2e585b90b8e17045138a72947314d44d54a358a6614ec4d34a278a82267a50fd4d9068927ae18d93fe8a330f3428c89ea943b0324abe4a17a53e118a4f5c89d12cd26161b18984937f1d243e2877e936b00e47e949a1a8f64d52108c2110f7525be02085e3093e38ac70148ef90921802435c13507160b6c435928487df06cc1d1402187de0fe41fd964307de110c47780210b72170400c896e930b49046ad496f8cb2024a464c5e31e150fbe46483ef01c225ba1f7c3ef07f20ff4bae496586360c647f748c993d60fe41ff88c90a15248e1c390e88a9b248c5f243efa07227ac2e585b907f20fbc8858a5d114e24a42a689650e220ff488b83f92216))))) (q (q (q (ReplayFast.packedGroup 6 0x1a724f7c019248d278600c919e93bb00648d0402b803200aa2e6c0190b99276e6958c5893a71dcc33549cd8b5a35024e3c5010a4d234601e88d0938b15c477949c380761012108c20f042125ee111897a93831f049fe49bd84560f9a4dcc3bd14f926de34a8a548a9b0f742a649b38452611a3dbc7b90f6d1b862c586e08f131d643c449a9845e48a23ccc7cb0f310b9e0db82e68cfb010433e499d8fa25b1a21bc109086d26362f197389313175cab1486f845e21ba0ffc0b103fd0c860bd93c0837312dc19040878372021a43ac13b10e90e4e00c829907264b1a4c1c3d12ba125fe11192b692f71f0ca0e48318ad620c24bbc22923fd25d61148ebe92e70f7457b479986ee54820efc22703bd1e061bb95da8e430874af545ff8f8652422e4c3d10e4116ee0d796ba87970dd4aeb4277893a07b40f59193282e48da11ec10110a5017611e805d01c2092414b8655058a0b041c98a0513c21a5413b973b044e263213bc23d0496091c1b1895721ca0d6202ec05d07260f4c12482770b7625ec07b83cb045617242c081ad0cfe0a5c05f93e9131a092c123817302ea276cb1889f68b93017413b87d327a227ea1e5c3cb13c11346115880b2346495444d87f10f320f9a1e5c2c304ed0e56161838484ef16ec502897b072608f414c805d04ee08cc3eb984b27b20e4c02e823d13f627bc3f993fb13fd0e463e6899c871b0e2c84a433f8a8257341b78a6312090cf62b4963e847b0174a00823c84ef0e4c14c82c684b31f5491d423d93fe09644bb857f067a0b0413b833f047a1724125824900ba4ad41c983d3148626241c6838b01ee2a0436b89a884b30cf416082490726096414b80bf072255f44bd4391867a0b0412482972d7e08f4125805d256a3bdc3c8875914321c344d983b3135d09663e683930d2a25dc19e83dd047a017432a868926220e4412c89bd03aa4a821c8c97707261a5432a93110ade26ba19ec33d13c109de11e824b0492017495a897f04ee26ba19fc05d067a0e4419f82c30cfe270c5144391867a08f4125824900ba4ad451f89c9145a294c1d9839114450cfe19e823d0496092402e92b5135e0cfc5218a2f14ae0ecc512839186f60f2a19fc33d13c208f42e4824b0492017495a82c113b6092c123963112f61f341c983d301ee27744fb898d071a4bba19ec9af0492017411e824b256a09de1d789dc847b13444ed824b0492017495a823d13b9096652482c1130508f6123905d0b920e4c13b89ff12ee15fc02e876907a6092c11e829d0536096419e9001067e27843e8932b112a0e444e381a7072a127434489731222428438e85dd240d0e46995889511060e4c12c805d072e1d3c1c886890f010e463e8824b200201743b4823d04920a5c85080bf0bba26bc4ba8bd90ade481a19fc9770afe0b0c50287cd067d0cf61c9829b053a15fc1e98391067a1f442ff897f858627824bbc22f045a088c4dc82c112ed17fe3e487cd150113464ff85ff0496092402e92b509a206844e689c70d120a5c05f80e526562274408897f136e25dc0d694a9138a4d044e0497f8342092c124805d256a069c0d4897f147a52a49a08a3a938f092c124805d256a271c51b81a71379273651981a71371271e4e381a7135d271e125824900ba4ad44db8a7b1465134612383930b92134414d905c89a317fc26849c380ba0e4c14c824b0b864f6c3c8966b130f1c341c344d180ba27844c382c509a21e024c3c9e12d4615fc02e839307a60a641258247058e4cac33f889d040205b49ed83608bff092c12396310492017495a839307a60b0416189dd135e27fc50289f7131a25ec0d387cd01ee4bba1e5c05d04960f2a2e4c5c90586172402e8393135e27fc50282c10d2a1f344bd927910ca4954484893330c21aec4fd86550eb221322e4c9e10b7617241d789ae8b9316ec4ff822f2656227441785c90bfe1e02468c30929dd1e064d78a7b13dd17fe268805c8b9309247fc824b20e601743b486af058a19fc14b9081017e5afc2ee849d0cd624bc42389af049e069c6ad45bb8496092402e92b513b913463448e6487971c341984399872e23441cc405d938e274c1c9805d0796278450889dd130e0b14732874b140a19549b78a1113a627842ff89ff0f0208bc9d143cb80ba271c4e9839305320b1c53f89d3139a278450889dd135e38249a984d080bb274c4f089c713a60e4c14c85bb0b92092402e82c70d160a5c07089cd142e448202ec9c700ba0b141248a1113ba261c4f7897b0f8a3bec44b894507960a5c32a9889094e3e5a1e5c97b072602fc9ba405d80ba17fc1e549a5a8160b1a2ffd345135d0f2e4e383cb0bfe261e50883b113b90f2e1e585ff93a627821e5ca1113a601743e285ff112e25143c083ca8f07059c1c3478187260a644d789ff0ada388c4f7823114fe0b1a2ffc3e5265626921e5c7c500ba271c1c982490bfe1e0432a8297017e4e5c51f89c901c20f2a2ffc74b272e28fa02ec9c700ba069c4ee405d93a6271c0e189cd142201742ff889d12c2259c5298783249a240ca324783849228cc529874b0f86529453089c28bff24244e989c703862734508805d0bfe519452945ff905e092c1248967112e25142ff8a3f0ae25294ab880bf02960a5c32a87830de20ccc50d8fbf14e640022ffce0909a315c44ff43cb8796261a02eca1113a6) (q (ReplayFast.packedGroup 6 0x5a12ba0c0b904315ce61438652ae1b290c2ab52ff806e206c40392fe862f0c4c18b9040aa5f54bc12657078ef21ddc8c456fb8c5e0e1c1c286052e815bce0e885dd2bdd5ba67e496e78a0e43c223fc5170a9611fab63d20f13a511fe45788d308fe002c276549980725264b6356e393ba14a2b63c03930d15afebed8544ad77018c29448bb8c7622eab5cc2c50c615ac618f8fcead3f4f24178568188be5a0431856878aaa5a12b40c2c52d01594e3629652ad0b193424d568188be025ab3fc7790cd559968b790ad210e446c4359162acb740fc81d8779203d201605081d1006e034c40281548abb290c2ae43a187420a32b26c7590381205609881d1006e13c440a815881b3286401584ff01b2590e2af848b017958f6b1e831305f63f02b1ecfc9060e424ab1dc48b0ab1581e7ef9039060e42b2afbc5710ac62feaaf5c1bb2bb706dc01555d78b561bcc30f55d581721262a62c59d0b360814a624d4586d60ddc6a255d1a19e06447ea55c3aec2590aaddc53f2f5556b650c812681130224ae655a9aff65e42ad2ca3f0e85299e16e8a66ab334a9432384c2971314cc5c4559389e6601aac6c4f329791db63df879b0eda1cea92bc5e32c0d464e1c982b480db01b403482188d47083492b91930d46137a96cc5df25b155fe18595acaae301148e655638eb61e32aafc10b2511554605b8218aa8308cc9685537863e4ffa24ac497092a19342ad552b843228dc8e654418bba093a2c3c0f9045a468c49b9441234101ae2c3806aa83f161ca0f4dbd8b0e36f2305c5870c15040e2c38102aa43161cc4354f58b0e5ac2354c5870d5153be2c397b4a9db161cac654df8b0e5e82a6cc5872d0d1ba62c386e8a98f161cbd844398b0e10e2a5dc5872b3152162c395a8a503161c9404eb18b0e3ac29e4c587279146fe2c391bea843161ca4241418b0e05024fbc58713ed501e2c39420a5db161c976495d8b0e257294bc587252d488e2c39222a39b161c8e651c38b0e470a3ddc5870f7508662c38218a57f08841d79407257d52ae2c386e92b755296021955ea93f161c0f091cc980f308460341c5825a07140ac46e58b7e1b949ae8360a9370ddcbd5549180ca4d62a3ed20b08052e262a08b88a4075444901529f839e540276fc6d3253d161e2c38edea8eb20fca26c7e71ca951160d4988aa87f181c231543d88c6181c3155427854e0a5aa11c5b70c5548560199214a83b110c9ff541b8da6465a9fecf2106c110160978404a7e74d6415d8f20a7df0b0c31853eb80665502930c033293e49847fd53e9895e5ad29f2ce7b0c45162e2288e428b0f161c2c59628a7a3114c7214ffb8066015c0424a959ff61dd48fa4a8f95262a3c2998a94a79b0044a2253c388865ad2278c8af11a613c29e0c31529d14e7e3038440a723145c98693c329e94e06318937d858a025a477c8ef10794dee3638630a6df2c5c1b88c7aa6d301140b5535f8c1218b285ac38b216947a68f4849aa69f1b1c969534b8ac62ed293fc2b5058d101601f815924fe10129a0c40d08c54c3628b921ca5f3145ca9b52f7807253b2975ced10a114b3e0198342a58f0c6c1278843108224c449492c58dfe16b490452bd8c3a2eea567cacf180547ee2ea803f23f54ade02a87e4973700f45cd51b1844e46c293bc907234622126b4cd6917d13b160b381f09b8b32a42b18ca096fb05d44384b7596fa2dd2606c22906ea521a603cdb1181a158c6034db18aca15c46d84b999a42349a473ccc90dea331a461c05911cd13360d4846f0966230c46388ed099a1e742a74af98ada2d0a39fc3750e7d2b3e5cc8be694eb3b1457c83b115f5299e1bd8a67159e0d743d28a749b7f004c93b4dbd8086507a5c2d68117074fb4a294b7f970636f45c2853316fd36f629a8dbe970736f46e28b8291cf145c0c781310a8e239c3f188d32aa14a8636a85d90eea18f437f893f237221a46f2529f8bc64b3a92fcec705e91c8e391817d0a51491e2f39564a47b07bc9bf4d219a42348c2b38d2ea45b1f145ec52298d2a29fa903c56d272d47fe3e0866129c1474e4009504a36305d4a9551ad8a7658ea8d0c7cd0d79467e07b8d5aa32b424c80683071f91457610391c8a28f087c2b9989e943b15bc50e50bf89e614a2850d525115e46c284ac7a525c901be0b98175116d01ae037806aa103032491e43e18f821bd41b9877d273e0f82839c1bf0eca596a5c9c7d717250b3616684990c9a1e3a7f4c2f305fd0226486889f01113efe11987d730953bee084802a9d7f07f40ce4675a87e19d2732ca57050e38fc2e64e238ac6324a704c4f32cca51c26f3d3ed23825eea6cdc1a9044661326adc22d25f11c8e29394530e460bc26a0c2bb2ab533b62e186090c0e01cc0154af7861a093a540d1c9040a51c253fc56d245929f6112807d261a5c3245bc8b70c0129ce0188de68c17182cbd14a6386e65ba4a6f4019803261ea52bc0192d09295600c981c94a70064bf14a498032604a521c0192ffd124600c8490947f0064bfc455f8032157a51ec019235928ee00c97ac946f00649f741638032058a519c019270128be00c978c945b00649be4a29803255fa512c019284d288e00c959294370064a634a19803252ea50bc01919d9284600c9390940b00646cd4675803219d24fdc01927e527de00c942293e700649bd469d8032) (ReplayFast.packedGroup 6 0x2f3a908ccdb24223372c0ccd6f0ae22fa29c1d6b30f86360a961c35d2cb22782251d1651f4a128c89f4dab989a31f41b98ca69b530ddc5d54c05ae6e341a5bbc1cf17852bfe6428cc706ee2c82450d2c311422bfa534cdb31b4a35ac8d68b76914322849c1889d02ea24246d58da914d230129b7d36f1895360668783bf17dd2d6e6138d81077234da5a7c7bf30312ca61ac835f04962ba2519d6591465146e5ad8b4f16ba2ca428d8b58b08f43bc86784ab21d50d96677836506e22d22175c05d05d60ea2af0d6290e8614ac21995e0aeff050c10c56139fa23254b098c7a9aab35546ac42e585ca0e92ac1d0cf088a4372978cbad19360ef463d51d1989a0eec6544d559aaa647a6a6d2f123a1340ec238b2697c32f846818d0f07663532681d5830772340a5f0cbef2b062f82978d2f1077a0ebc63c51d1977a5dfc5d5415398ca332462a8cc702a631ca171c2e3074525463e291d112a15d96bb29176b247315466483bf176d38467088fe685d70a1c17583a6b24327742954d51875e35426b0c69d316d2d7e6b08b5f16a9647e6a48be9076e35bac8ecbb3077a32ea8a4c50b0282559a2a6c54d25e13eb625084a92292569c7d6591b8ada15bc5f959198f8600842cb59179eba44fc22a917ea79f4f3c3dd497b876e25eac8ad003206e40d47fe886b203d644e3e9878eb147189c2e6576d836a5db2a9fc75b2a7d61ee3ac87baaedb083c10881b330f557de11880e3024d3d0ea6180e31d493cae795938b1e8555e63d698a2a6cf3d1488d844d22254a5e2ed976d0cd14496a8a8254a13f55e484f5117848a4a5a84fd3670d39365e5c1963098071e943d786cc947328e4afb8c030aca365a7e8cc9b192a15c45d64237846e049a7ccc05d03d607b40228a36902b3f44893909f224a3e6488b9021060e2052c88c20b017a2782066c03b019a270ac85c20b32161bac1b0590f8ac215bc5da58f3ac223202a56c56d31e534061cf814305e933fe6808cfd1a0652b467f590d875206dcb4f83a4b21706f40dd8766b2130f644f0802b0432050c1b059079d8e3b32a84c55f2ba903ee07d9508a4a70ccc96882f49423038c11892532dee3a9409394bb1421641675295b0b2072c84642836b18c96406bce8c84b1ff32ec593853519915dbe976976eb1fb32146638c73176e63ee3e58bd8b1f315a42b28d86b1ef32f42b48bb6b1eb11a4b4c58f38ae62edac5acc4d188e313c62a8c2b0a36314aa77d4ef2f721732bf6c0472fd905f60be98b49f1f1c9c7c75301a6023dca6d7cdaf21d563c62f69516b1df32a463e8ca71632327c3df91ac9a0f341c63e4b8b994e2c646308b8b194563b65798b27162a297c58f58eb8fa61b34c74c7af0f1d639e6458ccf06ee2c9a744c7a71d11143e01591c30282143ac47c35f311e0d82c72c34f0709638e4f08384b1c3514cc6c58df8172157c24d58dda06240e42268f30b1b712e4ad358d9881a2dcac6bc9dd13c25e4ac6ac4330055634e1938360a0cb418425090648ccb176c3b98664b1a3131490f55c9ab9240aa82dc05900ae416ac67c05d005563361ec85cd15d24f24b3558cb9a464f1c68558c98daa41025c2c3d90e562e1432787bab18f31ecbd58c94b18b02dc01558c396d25a64bdd9630b1832c3c58a8373164962fe58c8ca3194e022463e57938c0a1cb2b81ca75161555560398a36aa7f1f4c3c54fe7a98e4f241994f118dd60cc26bfcb5d2e0635fa69fcb6f16aa2bf452f8b669697555469f8b4b16ad34fe69f953e96bf14f45af4317af260c5c18a8fe6968f2d1c78858bd953201f45d658bb95d20d82c5cc14f18b162de32985ccb16b13dc29458b3881a143a675d485247d2cb65968ce719d562c6639874b19911d063e387409bbb1f243df8ddcb15f127c8b64a1181fa2842c55c6072f7160761eb87bb2447488cc0e58a98f6a085429658a38ca628fac4fc161005562768bd8f6108a6450ac4dc453219d621e3d69886b12b433c3999144b1173f248738f8921c22054875588983521d244c158878ca62ba2c3dd5210ecd61a630a85cc875706dc10c813f0755616ea63946ca4f7006c93d5853890e214a036c06d04d561362eb91dcb0972ba43dd4f0d87b61eec3958f0cb08f0dac635567d977a322c5938ccf199259f465458418446087c55e583784760e141a782188e4707bc39144cd8ad21332c15c643303b1d7c2e653cfa79e1c9c2e658138ae22f1ac03c71b06d23ae27c7c4310c293c661148a8a9e1b0f6c305925c968f2d1c78681911e313c465a38f109a8b3e2c3988f8e9a7f35141b78d3eaff33cf4876844f21b92ba639487250b992a3e5748a8e8c9b19343dd527b80460612898d27b0f7544b69e48b4ca2535fe489691310e6a44a2896c7330e6e44b2c00d8011f2d5ffe7a297ff223d600688e91151f9e205488c57ff889e444ab13d6271f115fe686490c50e624302bf1c66f246d5f6e05c8e7eaf6b01743e98a2f0f155ec630898aeaf5b0c4462c57a384ae09149e483572a421732bd0c20d040e07a2bcecc890a663202bc9c3171f6d5e46171802aaf1b0c4ca7c576f830a0862175c2eb0b995ac6b589122ac431e1ca63542b8bae50ac72a4eaf8baa3aba781c3491e05288eb378a229f6304ec0154f7980c258827bbcfb11ef217447bb4fb18bae17747d84149841a084c0a457619486))) (q (ReplayFast.packedGroup 6 0x618a320d631331261fa158ca4f2f620e1c1c28067052a0a4402e82b1023e049404686410d0e1a2433c8ae930fe1f7cc8496af1e1a082cc88933d0916110493e860a9e1b0e14574984f06c25dcc78646418562043c148829508ba293cbd8838705ee0e14bf684430c8219dc342987f214654268989629227944c69ff8f73095a40ea851cb732eb51ab63c387853095190615882b9011a049408f805d05220a5422e8a4f2f620e1c1c297ed00ce1f7c16790a30f661904c8495b70d5a008c269991106c225ac1939566a1470b3c046805d1e1a365c718823d0c8a546cc0a9509066608641d191c313ee0d4c24791309e1b0d2cbbf834d043200aca90990b0f750ac61488a4f2f620e1403382c705621a1c33c987f318a01741c28ae900ce4abc1c397ed1e190ac603392af149e0b1c02e82912f620e1c1c297ed08860ac433b868515d261fc85198c5856a5aae35596aaa1470e1c1c28f0d842663141b042b1858e0a646df8291052a0bdcbf682b1056a1a945209815317e428c98042b18fbe0b1cbf682b11e1a1eb4ccf8512af630e1c1c280672ac25ec49f683492fee184c13782b9255e0a5c123973533421f7cccf8fe700316686b6d8a56b33f6054ccec7df2a415db605d976cb33739f48e058c58652144ac2ac34b2efe631410c4a4f949e019c162808f00860e1c1c2845d2fda0aec34093ed09863a24601829730aa3502c31cfa3227a40e49f4917ab0ab0b74c2a988e949f4d4c52750a3a7fe451489b908324e23f52527c067058a023c02192af253a36fc1c382f7070a1174bf6844306c60aec9f68a4f333a3a24601829733360ca46cb836130c6082c36683a721461f4cbb6d2372ed9666e19982dd3335667615d93ed00ba0bdc22186c30d9219fc339867b1fce61fc2e6842d1cfe559c839976d2c525d72527c2bb070e0e145278c03052e5974ccdd55b246e62fa527c387070a1b0c364867f0cf63f9c2898329149d47be8f7975cae9b12b4ba656e584165b92bb6cb733335293e527805d0d9219cc5168ae929625db4cce4a4f9d12293c1b0599d840a5222ccdcd552ec522865b988a0b333623c6a659978d125e2accac3191c3953aea7593ecb3271eccc4352d58b664b52622cc59188a0dbc587566f85e659bca765991a4fa1eeacc7c02b2eff04fcbbf598d9f1e27bacc5c04303c2078ca0f5989865217c2cc0d9811641661e0da95b0b3036604579598587b20504285598398960dd458b5981961e2c4c4148b26880b074420245ff996a17fc5d953e58bae4f92cbfcc492f563152bcfcc592f3e312a6dbcc8d194a18746534da786ce31a25bccb791b4e14ec6db50a98f9e42a2372c6e509fd60ce81598331ee565f61328018b0f71f5cc3d464dacde531a324c6490c9965ee2a8850a8337053c0cd59799c0e6052c60cf9b094e44dac40c23125a139ee51a85d71cf5313ec608c4f2cdb0ddcb364c4fb1023222528cba5189e315c5288c54addb04f49b454ef82765bb2167c5b3059d23ce47994eeb2ef3e8c8b184a722ed65d6cb189a6b287650c64353a38f3a4e8ac25c3d9309565ce88e8fa5039e3f82c32d86527fe435c39890dab2e32f74b65596f8f7a0f9acb6d3ed08c165ae3e3985e85675ec415987ba9a07340c645596998e231f41d88ca8b2cf36fc3a15949964665246435965991a329c2a18b18b2c716f42da862c890b1ca43958ae9090a1102bf3d7e7011d6576cae955ab2c339f4c06955ab2bf3f7c7d181cf2235126ec16849ab2bb60348ef54238b7e508acadccc932b30ec4639595796260ec459359558bae57ba6a3c3bd1a8d654e1d38d4cb2a309240a3951d050a00aa95ed2bd1771653e5dc8ccd198a25ec63a594da27a4e2c81c594b9452137aca4c3771995651e2f684b72a2d65162b28cc2b2871874644594185ba0e9c3d6988eb27f49f47255203806e480a8d6c7cb235964f69a48b72b273329c58c853b193d3a3e5748a3295c716742cd8707040a13043d399392fe12b862e28e8e951b2a34571853b15c14a7600a929cb277353488d59398c260d82c9bd64528a56386bf6969908b6638259dcb3b18b164d6958984293370d249e4899ab26741149ff914a848304bc120593185ba0e92c97c31b2715610e6df8045011e28ccc2195ceadcb08140f255d78ba6575a94fc319253d58ee18a92ce96fb14d45be4d9b8aca366a8d6c37723594a8618292a0ab27089cb724a3d80ba28f2511c6c11445071601b81c48dcb1bb43724db18ade36c23afc6e324bd067e538819e85cb1d7c1724ddd8f8e377291cc2232471558e3b09592837b06f4b1d52478fae558a680c329248d1d763758d00810f1d74043511780ba1732725c257222d14662b585188483090472545f5806a17d26e6c7c71b991b5e1e886d6adcb1a54b7240a78486029a532c56b14c961fec3f9452823700f408d56598ade3c1aa4dc53b2935579639595e4944b01745124a17acb2285a6dcd1c127d92e6e2fd8b9a933719ec02e8a2d0d3a1852450c8a12d6636e43e18db291435a3c53488a11aca266c569592d8ade15b45de592ba3da0994b2557e3893a5f8a8c8d19122f540be81790ee85d706dc1755929a0ea431c31e9296b24f3b1c7684d6180ba3582a67c4c916e50c5e18b94ceb24b53a489e55c9ab9240e2c8fd5cf321136060d3946696b72d6c6c083bb077a) (q (ReplayFast.packedGroup 6 0x52041c2838706522d5c6a9829105520a9c6b29681008e17bc7ca98e3309d35961c2838706520bdc23097e3247e52c4102859d28a6110c2648fee9aa701746df929d058e0e1c1948b57070a0a5c2f58d5308c2011c04798e3072601949d64d53a69e3c84b2a8fc329612d5e1c280432ac20a3cc718da0816f02dc1c34ad386365b4a534d6b1203d259681c8965223502de13d80b728a60e12325c0432ac2464a05bc0b71b7e01741c28da30c96117c36386250c4e1b145348043294a55844f09411309e173414785132ac2010c94e8dbf00ba610ccc5988701de12248f4850894d3368c32586cb0b3602dc6d1864b0d8e2d5ca4886270c4a117c2898443255e29a4a0897e3052d29a61c282f700ba610c14b872515d21944acc899b96e63fe2325cda3070a02dc6df805d04f60d8c4cd8e8918062d5c955864b017e010cab089e1311e613c534849d01de502c2308ad32c52446c8bd91770ef2322a569c05d00ea21bc5698a8f022a10448d1869d113665bc3664ad3a2365eaccad4a6998064aac23093530086023ca08828f180636fc03a98d91aca12e40ff8db324b21ef4ace8ad309c6354c5344d65aac2300c744805d2c021a7430a8d60914322846b54d53af5622866a983b11b69192e1c28e89326a36fc02e836308c2011c04789e100ca623c14b8d650c961b343ec8d6f1d12011c04780651b7e01744f0988f052e192c36687d9051a16d4c9a8d6500ea63649b088a09b671b3493696889acb0a5c19982dd1a81228660192ab00ba0a5c19982e105ba1a74aad84d903da35544504ad395a635ac9a68d6496af0aec6d1499b9b4602dc13d86c90d860e1402e86730cf62ba4c9a899b0665128e251974d318129a653496ff1ada359c9fa8b5694d336ccb598a689b470e1417b80b704f6110c1b182c71e1a185c22f982d1f9a40041478da2a0030b1ca408dbf0992125c91b8ff9151a293c5bc8efd10b93fe691b994c9fdf2dccca64fcd9e1a117c05b82c7070a0a446d1cda30a253c3613d80b7058e0e1494e8dbf00ba3c34023808f13c20e4c032984f1f9a58047ca4fdb876231c27e6c2910bda281415a4f95940a0ad41418ae930d13c3613d84609b474a746df805d008a4ac419389e11b430e4c9d64d7787261a925cdd01f17364172158cb99056133766ef802a977f35cc66e8d792c7e353a42ecd6716ae14ec6b640b7816e0e1a06cc20b06c20a9c90d935c816f2efc02e808d0116049408f812110ba00ac05b948901b1355ec64900281b3049408f8bbf011a022c02e885d005602dc10c80d906c60e140c18121023e02ec6ef879102424d849a48d571adf58a4c174d5796e6355488d4bbf81b22df60908296944316f494c86a4928723dc4a140d982422894148827b070a514c046808b00ba047c092838710ba00ac04d82f702420b1408784431442117ca1180d9177e2df48844bbfa2624ffcc9e903896fb451489f902b1f3617845b8c1d52a01036606c850894434d245104a4f9b46368429d8b709443047c13d82c5070e118420685ed32e2137c046808b00ba049442e802b070a04845109745149e0ccc7f3834b12d63fba527c40d05ee19541b1814b064e140c9658ecd149e446c88a8f97223a129cc6c4a4f949e2b8e8b7908722c621ac8564a4f858a63645c68ae314821f346be8a4f18492b8eb4782b91482293c571973b0a362fac5be8bee95c71a543498bbe949f15bc2b48d77075e355a520d1712112459443590ae9443047c1c3805d024a217401583852d5e24e6b14993a8b1b16346858bc7077a349a42ed1c32efe0cca42ad08f06360c0485946418daa4bda2c6c58d1ade0efc5f4458d87722882158cb371a3e348c29a98ca84f70ac49a4827b0562293c03382c7011e010c14b828304fe5004bf68067011e010c26497ed08ba0e141c382c7054e1904033808f00864abc02e836300ea144c9a296010e0e173421697e31a9a63ba13dc2b126920a4414a82b1149e1174bf68067058e36fc9579401070a09ec34386790b1a61fcb558fda8b1b01741c3838506922b8cb9a440597c62fc213dc299070e0bdc1c28443080a163442a82b50d4a1ea452096ab302a47240c1827b0406650242ac2cf05320e1c17b8385041a084c085925d328239fcb18832904f709ec9808d4d27fe217213dc9392ed25d8c7fc8f71203a409480d809f0c7e09ec42a93d292734e2c6a6885da2223f3483e9271220d163611a81e525ca08343d482b4880b0b3c02e82f708860d24b9a98150e0e5fc49a291c7080a128c98093ff318110162c697691ee240047d9901b080a408a2c6d38b2ed2441c7e6910d20fa3e5449c81d125fe2172158ca4f070e0e1422e97ed00ce110cbd882b10b1a5bc402e8f0d0242047c092808d05720a5cc2a8d97267a130caad84852c2d4cf602e94cf2ecd3c361c397ed08ba0e1403382c7011e4abc0218297050619047868fe785c25b6a2c6c2b1070a5fb403384431fce048408f8125011a0ae402e829730aa4cf4261995d2ab602ec4f0858d00554cf61c2805d052e61546cb838706c64cf4a67d1c3005602ec91b8b7330c5392601d8e48a67b28f414b805d05ee6614ab3802b20e65db27f3ca4f0fbe5fb422e82b12f620e1c1c28067058e023c9578043052e0a0c1558fe70c823c32851d6010b993c3602e84432c02173421697e3299e) (ReplayFast.packedGroup 6 0x5cdc92d989c837b23bc24e84850586017435797b7204a17a402685070a064c6c317869f0c0a149c5b490f712ae3a3c06e95ab037a35dc8efd1df052d43de79f90fb202243f487b8033205f1774b638250a04b127424282c3277a43a4ba48c4f2bbe0bdcc924f0f8c7a273a477d02f0bd2121431786050d3e4c6c1618415204a255cba48c4f066e28ccb4c82f701ba3c3cc6e824d22a623bc83453d596d243a2817c48505864094ba489e50c0e18bc2f38512a04b12149de90e89167331c642837318a9121616182bb058a12144598aff12ae313ca6a9629204a1034b9b917b22ee12c42b68fa303fe5e2c0b3969b164d4096161840d2e6e45ec8b184a522ed22e68bd8fa3096245da459d0e9090a1164312862708860aec02e86af2c5214547ca96470b9a18d479e90dd21de4154831921d117222cc3ff892914e65ba42ec90eb0ee6199a7f6d0ef21d612c47c4499ba1c243bc25290ea890b110c16182bb090a255c62794d505ee58a44cd4d61aa2a0942242c4850586611cc5f4be3a05e433a242c2bb08c64fb431286270d8a1b2c16182c500ba132425f80eb01da037411d8be312ae313c1ec98cd14660c8448d8489204a12125f1c4c901ba03b414780eb097e127423186250c4e110c36582c300ba1abc6b096291fda10ccbb0802b17c61e3c1758d4ca7a758a4ca64d61a1a65ad48084d59a1725ad48034b6180ba0f5cc0e87ad1ac24f241d24b539ab229d42a083a094eb29d4b818b61075e2d4a5f1d92921710e865f183a0a75b12a4870534d9e7a4cf60c78fc8a5ff2acc63d8c8f1e16325a965cc9b2686324a964cebb123535fe72190b89afb35fc6be46998d3248e2936d0112716434a92ec4df02124d62924d4850b9948462f48f20a4072ba41af514b94ee2ec2883c6ab229540ce8838b169e673ccc2279032a2db620cae6514b82160ad2888ca8515820ddc558510798be0dbc64c4b6396c6361a881c6c7246d35dec6884c285170a2c6bb50b38eaa2e4a847cae906b541f62ea85db220541269f68468a08f53ac2345045aefe0bd2812c1c100d540769f68462a00357a42964701aa3a143237dc7010b4a1bea6dccdb925913fe6aa681549f2752e4924957a890f121c0b4989e9a8b35147c94fef863642f27f6c05d28221a8421584df02fa118c08284130055369e2068ca886d3369c59283691621369e1ba8da69f9b316462a8541161d364e6c98c4a9f5f478c3fa85270a521844af44f95a9aa09ac9f6826d03025ee2786cb251bb718745914db38d2a4c4a6d1d98319313686303862c9b272c5c1b38c5e9aff61f4810831120911f6e3ed95749afb4044860831b21f935bebbf82f29acb3b1c91a4b5f96be35fa6a9cdaf219d346e1a8975326ba1eec2de92d50eb61e149ea4a2994521362202d70907ce35f46ed43a1880a353c1db8d8285670284842401f803e0f641c240b7aae2364c4fb401f816e025c092811f0242574c00f82b9070a0e1c68d83290e0e1c3c15997ed008e545cc71930b2962006414b8d6509890ace05b809726920e1c68d870d06520bdc1c280b7012e0b1431882b9024a047c09095d30fbe35bc14b82b32c622da48c88d53099236da159c06531ca4d7415982190b7a0e826b7c3871a361c341948385016e025c16286310242043c1b182911b4258c45b48da3333e62346b74da38c621274bad4da1870e346c38680b7012e0b1417b83850c620ae41a893ed333e5a6424e95c33299346e1c38385016e025c16286310572049408f81212ed6574c00f83631a360114193931f0056638cc8f963100ce613ca5887a70f6656a498a8b691b42368c14b995d305e13146b54da3803263c26d0c097058a18c45b48d6fab86631a68dc3871a360cca6b5cdb722f1354e8a594e92089346e1c383852c3602dc04b82b90242574c1a682e10692144c68d82972ab60a342da84c52a2d346ebf68097058a18c4090801f31e2127434480192dbe18543d4931531c264ea518cc9b18f60ec46374a1599360ef45d642a988a240f213dc7550f190366a6d97971a3502de06c82c5016e09ec1c2838706520aa41489453142a5a040238e892b9e023a50ac291051e0bdc02e844308c2189431386cb0d8a531c2e692a52b323fe491b935316e50aa605b827b01b20e1c19482f730ee0e1415d82c5253a0174221836300ea0aa414b80432ac2023cb1894112b9e1e9c3d98e893016185c22f988708da4d4c28595670aa636f410d899b151e2dfc07c81191016231c9e58b2d146248424cdca1522790aa6162805d0bd61b1c3398ae92b9e023c023846081b302dc1548385070e354c045832930ee023413d80d92692266a6b2c05d32ba02ecbfd87b3323d266eb1882b900ba0a4417b811f0242266cb4085ef1ad61c1cca5995d1ade2dcc6b291789ad7048408f82f705220ae4b18840d133535960878d652e3a5dd26b2d16d1f5e3fb482380a12405266e02e844308c2508c2f3994b32ba5f8cb77899a81b3049408f835131ca036410c4d539aa64d241544d538552048414b827b0552048408f8125011602341c28387016e01742f58a25065261dc15c94531aa6359422f982d2caa2ba435699093062590c8a44d658bd61184206870d0d16471c49c4d538bd6022cb96949126ba11842de86ad081a1a2a5abd09d060e3f3a154c0b704f601746df929d058e)))) (q (q (ReplayFast.packedGroup 6 0x1e1402e870d0dca1aa41c183d9314e5a1cc7a98f7a072390c89e46a980ba19dc7b894db0f0e1e1437282951c7633ac3548f4ab1a71b9496d58c5a05612b47b958c39c8640ea7b8d4011ee147be53493031b953dc634486e5052a195496d8f7105820adc8f796df0c625536aa698c4a3df3dc437282951c760adc1f589852e8e1424289924730f604f437484ff2bca0e0a7b8c6e525b618c434482951ee247bc767838505ee144c19398c32d3a5d946db9932a3df0a54b7b82b90cee1a1402e8ecf070a2f7457497fb0a264fb4c694f718dca4b6c31882950d12017414882c7070e599c8f78f4b05ee0e14c7a8c8d1ee244f28f7c6770d125eecba393bd23de62fab33d10729021fd4132834f1d76599c52b58efa4d20e1ac72c7310df5244e4898384b1c3649c910552b80ba07b48728fff02ca52c4134952a9c4b38945db58ddb21e63da712cabd198a30f4cb58cc6930b1e9c4c246a98c1e182c3548e248c9b0f5415b864cb1a31a543498c36b19b392c52b58cbaf6214aa043c08705d9372e42a8dca9b4317946d058c9a20e4bfac62cc8d1566325c5d68c9932d630ca96dc46b25b6118a980d3011c8644224eec0bd13b95d8eb4e92f12ec563062fd80a4b14f52149694d0f80ba1a144f7878c8dd71baca414cf59a1e33d466b8b3f2b2634d2c4fd1091c86407a1cfc219073e35bac47c9e106c1454627e887c931b26342f085d722a1623680f93ff2211621e3d7998cb10b64fc922543fa5a650fc3185395874a0e8c3d293949227244c1635267a4ce441c1635883a3260b1ab3dd67b2c21358e8118e43221935466a88d62a7fb2ba49fe4f759eea0b1a5e0cbc12e11608e3d39822b0fb3324cac8c84b0db1a54b9d58699a4234da76ac1b50ab1393e1938ed48ebb393c3ae58238f5a1ecc9e7475d84da01b43ae8e4aaf03315c62a8aab18565d2e34a98a6a62f0514ba54d1b87a6608a08ac0c902292f0698b86b88dcb1b94513d269003d1b969e986e48d5b17ac33b8a1b0d591b963728a271f660f6402e8295003e4a746df83e907d60adc68d8bc1008a4da495789e122be01848ea94b1323e1ecc3928a5730b52f0604b85eb07b201745e086770d5a5a1cb2a84608dcb007c15b83e91b7e4a745138fb307b2017414a8513008a4da4a0389e122be06d428495e50dc9289e513844326110aa6154902aad0f1c0c3c2860b14ad4c26984801e944f289c9e9c2c1003d289e1c182f700ba0a5400f80971b7e0f541f483eb144e0114957940700ce018423085e5269e5e04a1194852b4a652cb4384a327a5289e1c18295144e127428985eb0e1a618ea8d84a2944f01d45c5801f07d60f5404b838300ba0a4414a86890cf2144c19487070032618c218872725521184a45820b144e5212c31d29d012e61a4c31860ab0d31184a4298638982142c2a89566b0ab315c62a8aab185628745d2584380763dcabd8c7ad0f661ed49e755d58c8a5752b81d4810fea441a7d9c37b003d3dd688387f50f253dc69ff8f75095a410a569d0231f6607447b84a6994d22b4c820831d1f6d593605d839d051947c63b199309ea347c43344f1d84da392c3ad8257048a09b4135806d1c96006c00e964c9e2b3c747a884b11e295a266238ba5075e3122948c0570bf64a42b09cbab01922ac2ae5d2f12c25554638f8c80a41f38b41d1820d19d9423eae5866a816702ccaa84f3f8cd6483ca204d8b827653b20dec1bd0cf619cc6c58f3f0fb20174161895715d257d41af4d8bad12362cb449703052a06f269ec2e1211d33be03e8f3c86cf0074086977e86cb33bc1b28b5506ce34f2bcbcc85077633221c0c6d3070144064298a29021210fa4c9d101220a1ddc87f40218f8600844c9579195862ac41d88aaeaeeb01f458a5773a212445425091209e233c44477576dafc65cdabb3caad15862b045428abd0f7e08a45ea497b957a2a64561897b155d2f5619f8bd495b72ac4ade8abc953b2ac455e988515852a6e54d8adb15395d6e5588a99077a2b0a5eac3cb155525ce4b98bd515f60dbc5f855cf8ada646279fd7532b9e0b0c79f9749037a1b1cb4e51f1a3e2101a8e8d1d118f95d4eb44846aae071abc876900d0bae5c0c71782509fb731f465494831fb55d361099910ae3b2eec1b78ba6ae0720fc3f386210bf64152b6dc0b504315b4e218982b279d5b1e4bd8c42ad6312ac7c64d69af5635a2b55c15f03c201ac01544fb89f65672b44c6c7037958fe6248c6d076a322ab00c0ed26612a0e1168223150557a6867938b20194d2e2b8934aab9f06f4363846b16d257ec16189571e7f06f4363846b1e7d56a694d97910749566615d93eca5234a4431054db8e061c242e650f985ea5474c3641bda6a606f416190f929b65d24aa6d3bd2d3953ae07380db146543e60de94db1e7f4ef487c8f3f21a6404422a8e42a9b706f423554cfa9b203baa44c05d13de4aaa87bd9571629409664c8b170a763242800c0c931f539be2ee8e6f04a906f69a981bc9c3f64e48744a978322064c7924a9195062a2c5488a5f152d37ae57980c931d935de5f18c8c988b31346388baf195220a465148ef866237ac19a436986d231122e4d4532001121607b85c8837b0b0c24281bd00ba5edc70f88ef0bd2476498d84170c5e1a7c0098605277a43a44ab973706be60bc109994b092d23be9de90e92e92) (q (ReplayFast.packedGroup 6 0x372c3205911887217b4158921f0cf21a2425b8503009a0a4414a805d05ee0c9c320c6310fbe6454c88909d1f2e448cc468640b2232b8c5b48ce92f6238b4c904b5f96be3d748bf845722ed0ac621c840d05615d9e5349766b21b10b435384d8b2130b1c1c282df232534360d880bc914363d417742b1852a0ac40f688a11a1a0a443ef84390bda5b2c345990b059e4b4c6b448a19a1a1f7c21c85ed0d166424158cd0d059e4b4c57084390bda1a2cb6587df03720a4414a83630a065fcc450990b0706478c8f789db32ee0ac26b4cae11ad1642e32183d7238e63d4c864d698a9a47bcc8548a186c60c9c0b391c711422d4cc468dd922392286cbb9177223635a4450590bb11a3162c84c333070a63d61ec834d2a41343668682c6979b2f348f557d9a07245f47ad911b22de0c6c9675767a03e3d1489197d920b934361c3805d0522343421c974706660e14b9a82df0826464a686c4390bda013428183872e8e0c9c0b083852ece33ce132919299ab62347cb8f1f194d2f362b0856f17992f166988d0d19e62cf4ac98cd4939729a47cb89cb223a446c88a8fcf179e2f1429f8804b1a735347ec8bb917563c2c5d8409380ca024ac46d11b223e1cc48915889a3061cc48bf4d7b976e2eec2998bb2821347049f68108931b29a488f89cb18b2263430e8bd091bf15a42b98d7a8a3f14ec38c817511be147ac36c5270a521e9cafa4bed8ace2fb2c29d99d0d155fc6bf89819806e00f47b957f19f6e00e47b54805894e2012738d18322e242bc8bf8f5d1ce240ea551d4df139525be4b78aa2823744748b88fe11f4a046c81d57d98bc24852bb3c9851a3133a6674864caad30754ab45763930a185468c56c798b2347c29d8b369847041426f4bd79f4a40eca89908892df308c4b78bd6ad870f5c17656aba2125a76464901ead0f649481c5641ac822dee29e853f16f51be6015810530a50c2636a83090df148f680f81d51ee51be637c824e9d0b175c7424dd780ba385c5294dcd86363b7a6dac7872d0d121e1dc848699d329d42a183a099cf0e746c54b2f83c65aaa596cdb50ad2375a595cb2d19ce2cac5974ce7965a339c6744cf7a47a0bba174c2e91a29035662c8acb0f9216644828dcd129e035467b54df83a607547b553438f0a33aa7fcc7850f0e537a7e0d6c30a25058e0b18d1296af2d5c18c83011f813f767fc80849fb32a6455b8ac3157e2ad49a18aba90d73f3c7de8fc11fb221ac7ee55cb830613d48f145238a4613d2adacccf198e15c45dd433f84520cfaaa6c7192f8153f6cc0962d1c4a653c6d992e7985e3894b638ba2a4ef2e8c0648c348b2349dc2c85287b0aa3112880c7c70d752cae299854116552b2e62c8cd7179e34d4691996b15951cf63e4873c9c4b38946514f1f9776032456041039cfe49ec0814235846a516271dc38531c60d82717d02127fe442a6f3c035007e3c7a6ccccc91916333c0448b269abf35345db8bbd266e4d2a6aecae1059e17acbf896cb09c1354606d80e70055351ec8d981889b70eb45d4410989b61364084860c9a33295c4f786ee9a2b38b4c4744f5a55213d400c4d13841a081c0f24d099d8e38b424c4b038c3a1ae4ada8740959f2e940648aaa8dcb4a1ca3644398dca50fc35484388f071e0c0f646a9ad3a1aa422884571e991aa68a084531ebd14de2a1853716050e7e1cf8211043119365678d511a12351a21cc6a90c9a10e493486e508d64d149784d0987120edc5674ce1993a2ebcbec8ab5195232846528b1918c203e4349821f0f7e622266cc4192af52b1e15b8c488c9b10e432698ee931b34545638d091e163462489c3031f6d193617b988c8bff314458785352f01134ec7f85350bfd121e1df8c8a8873121c26982f731a618c421c849d0d521b944898329065a2634326960b29d2582c8a08f4d214a3f54bb3807d29f9263616083849227634c3188e3a8c9b0a5426996df31a61aa432a864d056e4ef46198c971fa24b9c64a464d870a121e21c829509a65b7c17b98d30c6219e4343849d0d521b9402e829106f62ba43ef848706521c1c00c89132d325d8a243c05d087219e43438ae909a60dec14a96df05ee634c318849d0d521b9466c8f4b2e3e582c717898d04aa53a441e8849090e0ae4b7b93ed3331121e19b82c70c9a0174b9a82632f76121c6f34cd989a60dec14a96df31a61aa41b195ca89a7634c31884d3070519368a090611cce3d32269c3d908721a1cc6986a90dca0a54c85946d2aca63d41f5985b0c9a127426084d32d323d2c856911b20720c04ca64439b1a61aa437282950caa0b3c969990908720b0415b8cd88b77059c2dd4cd9adbe553221cc43907092d7e6708cd91abe35745af92e699c32d0c6cc986d19c110e635487df059e4b4c57098d30dca01741b183d9322217acc0a999f2fe25b2c321872b220210e45b48d13318d644635482cf25a6642ec698e3b8dca38eac3ad3bd30e9642635482cf25a62b84c6986e528da38ee9de969d22fa446c81c89eb2279244e1c28e3b0c26182c4898360a5cf1a54973520f8746082c9074913adee244a929c695122d3bee3bb8342977f2d0c5df85410a3516ee2dd92529bc32c9c58f8563164137766ee87c30f9a3782082c1051df563d63838386a9e353c437d4f7180ba60840b28a369a93342c5f483b31a911aa6a008f710f0e) (ReplayFast.packedGroup 6 0xc5c19a82e7989e3f34cbf426f8ade469a0cfcd4d180a59f4a5690c282070b1c13785ed009a067c0dd805d0522040c54d8ae130621a2c6b48643238e0b9c1a14a9b820609bc026819f03760ac44c2948f02d6008c961428bb1223fbc806410383760ac40cf826f0bda0a541ed8503009a017414589850476523c8e682ff1a32042c62c898d020634accbb8c4c8b1b62441888315203d0e4e39a8737230d09be163858d033e06ec158839315c21f7cc188a9b2b4614247e096ed09fe08ec23391ed04de57ea54dd30319a90e4e0cf83928eab09fc981458d858e067c0dd829505160e4e34292e305cb50f4235428b96620ac457098312b7e0bfc62c8d452252153454d8b5b0b1a568c61080c916862f0a0cfc1bb05620174198813b033e0b8414585ed009a0d0c163428b858e110c0dd819f05ca0ac419882dd05ee0a2c8748b53068b401c9ff90b8851706ec0cf82b106620b8409d805d02d20a2a172c2e5058d0d0e502839305160b3c3ef868b05225e8c35242e5a22206ec57f99492e6e5a3c1588331033e0b74170813b0caa01740b4828b306264b4c56879d1a9a4d6c89492f51b050a2e3428a57140a09941489192833f0b1c4ab81bb05620cc409d805d07b6067c2f6804d0a060a2c1678ae10d16614c148864306850a2e026833102760bdc3b4974705220a548c98faf2c520a2a0cfc95703760ac417b8443033e2b84c1888ef2b4643a4c328dd90689067e0b482b1066204ec02e875505222b8c172819f2b52295c133919295c70cc4a8e850894cb35fc80349fb8ade158460f43f9b0560ea21cfd89522810d0e17a872d253656a421996e2851740447c590fd21e600e41a141bba4d22b8c5328c4f280260c41458415037636fc94e96d905220b1c1fc829915c20bccad1942f073e163486685ed008e5b2c4fd919283772994a00983107f250041458a65058e0a641488ae3189e105473885ed03721a2cb65839f0a9a4edc10681bb056a104c4fd439fa00e3f1483a90c924e242ea137c3d904de0d541ab82ad073d2b8e5328c4f280260c4145841515c233846df929d2db20bc4aca8c59225235145718a9a99c32994a009831082a0fe416382950522313cc188ae1059e0bc41778023003a050cad18271276e50bc933868b0bda3382532c28b082a0cd2145d40130620a2c1fc813b291e4da4026846a87f3105417f829118b24e54678428b882a500414882c7066204ec14582dd07f236fc02292b114661ecc8c943f9b0620b3c32a805d08d617b40dc85032e1a35348948ca7199e32245dd8ccb1e3e2994660428b882a0cc409d82c70522500457088ef0516011495891930f521ebc1fc91c885170a44a008ae1082a23bc763829519e650bc7ba8957066204ec163983119c217b402685030d16411c1454ce18886119c8668ce1194d39c6c18846a99e740142cd4b2d85fe38b45964cf18a9a44a266ac2ff165b15348948c5895c72e940648c4c91e723ccc4395b7279d272e57189cb0cee10fc21c85ed0caa2cb44b28bf3b0fe514c7818d9692cb58a44b29780965b0adc20a4ae38706272e21f8415248e0dec38083328c8f58b4541443f882a10e42f6850324d210fc0b3815f139606e43458ae10c86191ca41930323de59944ed91e30705272e11983d52e8e1f5c9238d0f052a0e0ca76952a8ddf5a2c596443f882a0adc1f58291052a10e493485030bda0f5432a843f03725b2c34582cf15c260c4bf995210dde0e0cc8591e32c5253f2377d26905ee0dec193872d0a2a335457186ef08b65aec95746ef9ce26374c37443f882a0fac21c8503009a0f5433b89852e8e61ec687843f02d60e0ca478023026e4a74a5884992422411a21fc4390a06261420a83eb1a1e26343b482b707d249a402e837b064e3c74377843e931b10c429346efae8e140c2f6951908b65d8a21fd6292fb1105620a82950f05105632a8439052a0a4415889cb087e12dc34486ef0c6216742cd8203040e1e943d483a910a610542868bf30a9a26325f9c3332e66051cc4146ef870e10e421f82b1009a140c2cd87a70f521e94148805d064e05843778019058e33cc1c24b37966e33c46858cd32b26349221fc43f070d2fa610693b6887f10e42f682b11396487c20b94010d160b3c008951705220a5432a9733087e0e14a299267087910feb998011087e0e148f882c71a9a4d9cc6449cb93960e1a5bbcb771fbd272e21c840d13952dde8b7813117d1272e5bb83330872104c4e585ed2d960a44b99990897db3f3c88d8f45031e5d9a5f4d0391f463a148bc4b778872104c2f689cb2d9606e4148850302c20e147d99831058e411c8c94b5facf22fa246fc8df17da2fca582cd4d19a9272ea0082b1852a1e0c158496f8bda1a24320d21f03d90ac64b7864108720ac4148829506c629a473f81b9139615345ad8ec7160a2a8cb504b059fc23e945a18b769473113c8aa496f887239fc0dc864106660ac4148829500ba17b428681470dda25bc20a8019058e0e4c50291932e6a099c66e951c92df0ccc37681470fbe18c42f6865506c61a2ca8b98f52a3a497c9db820d2d1e5ccc3528b5f154637646038b0512de28e273fc439056217b4344841700260a4402e98751cfe599c16358758562190414882c7053261d2320c4390bda0ac490f8679052a0a440268503096e1a24c88805d291e))) (q (ReplayFast.packedGroup 6 0x3b1c1eb80b52da6272a290c33105ee23bca7a86cf1d423a6470992f71c8d124e19882dd1609086e08182950522195402e8523058e17ac383870d140a546c345864304365b7c24984130a0e1404bf991c10b3a080c10383a9056a4a8c5658d4d31a63f640648b471bd5124e14a81032dbe0a44291870d306217ac345951b0e0e0b1c32a82e52382308494e832f092628845f482f489271c3422191f115963534980421b8a4617ac081870d0d16546c16382f7052a0a4432a821b0a0e14040f691c12d1e6004551988b1baa43cc8f88b5284370b1c1ed81030a461c342f598533062546c16791c108c2308471885210a15052634386791ce20b84cbe41038206052442c82b70d021a2432a85232bfe124a0a4c1030d021a2414a82910886148c62795ff081a05240f686e5200e42e4b6493fe8293148c20692d7184104e615a81492325040e08185eb0522195402e821b32f204e433b83ed056e216410290b30e06480c43584939ece163210dc6c90cfe1b0ca36985b0dc2082476d859f2c5104e6081829100ba65e416387870272472410390b314360ad209cc2c7020665e4148805d05ce1c0c356886b1ecd040e0818291052a1b2433d82bb0cfe19cc16186c30d8e04e410d438d885a652a09ccc210826140c9a9838d02d63c0ca47813918b20e8c678438d9842104c02e8c4f02be4394c658493256236fcbf5920318461bac24b82ff07de3b5462c89db19fe44a41c6907a8927313c23493ed240658a43758d7d21820fbc87e40b59d8e0f5c684942f09264f2405a994aa34f11949f681bca1fb311c62d83b118910a2e551828aa1e707b45518972a1771ff40048084a16b175cb5b8622a1671c0c3c2878731991b96372854ca157111ca154f75841e3dd2732c7751cc9375ea3f83169b6354d46eb416380ba058a377cdb10ddd26360da94c08e4f1c9c4c650758ca259326eec58f1bb941261ea987aa00b0384c404fb184963ec27f7d5e12779139e1fb84e68b0f1a4c2c343998f360e627d6c4a51f593f362f396fa9f8b087c9b54fc38f6655e27bac203293d39962ec92c6859b02c416643e187760f82538ca711cc93da618090b48a33088428c4a558bd6295278fd92b2bf53896c6c8b688ccb12ac3324a4194824472612ccc10aca331a291c291052a0354343867900ba598c206850908723f0429181690662592c3768c211e42595430286070df2118c6df983514663092291c0d5081a10e4284966305220a5432a805d1c4a49a415b85231e3e35f42c64e2581aa10347e0966305221a1c1638c211e4259548c98045287d1be671286f88a4713d4291820504260854872957108c53c7e4ed82ff0dda649c9814f1d92621bea781c317291e0bfa742c3172b7e0bfa73fd74d240539c61708ae906be28147e14e25885e308a6ecc7a9289d25964b285989bab2edc8a58bb89b075c7457949dd8416084c4ee4d7f983e07540e98f689ad3103421c42b3813e0aca6a2c0392a5d346607696de99e744249c5901e99c3004ca834cd582ca057c0154aa3954665ca622c1e9035e06d427f4c1f9f8a430c0e88f848dd704ecadf86eb05d92e5e85e8f8921c243acab490e696b75d341ae4acbaed231f464e8ca51e162ad2541d99b220d272e21f927b285d25961148a8290d70bc41778143251910feaea96db285d035614a886b087e07b406a48f39ffe4394aaa81ea914316fc392966a90d721ac081816701a921ae19a810285176454435803d299a211440d8159026204bc855410381aa040c145458d9f9a5e02145c28b3062307c06a828b15c2163417f930303660b3c02e829129064edcc1589a70bda3082380c561172d1636145983104350c8e34a98ac851703541458103887e040a145c0d527f60354c5281bb05cd09b63d397b0837716341454103852a07b206ac26d0522040c15b81bb064617b406a8ae10d165b2c380843f07d6642c4509595250d1c0619185ed01aa06e4c1882cf04da0a5408182b70376195402e821b0a065c347128c0719aa17fe5ad828a84370c5c60f40d5864617b4136829102060adc1ea81bb0caa01743eb867713960fb410d8203040a4a344b280d5009a23cca4782ff0bfe2b2a191c26d0522040c15b81bb08721c045708513188a0c8c76395bf29aa4baa622cc4526060bfcc2a4c1f86863162380c43904da040c15b83d5037619543eb86770d0a0fb4102870112cb017460f896511e73e544794c1f8c5662ac4b247018caa06ec08183d5056e09b421c87d70d0a0fb410d82050522080c9468c2101ab185c3158f212caa18146c5835f05fe0da462c80d5255234aa136c1bb183e272c570810306f60b3c1f583d5087217b434595210e5a190c21f833305220adc136983103720bdc14a84430caa017438083a91d8e5fc4105820d08261434ad4852100e601d47128b8b180e65dc835903b22fe6224b954c259d8e23ba60fcc1f30620cd417b82950376309466ac2cf00ba17b40dc85032e1a0d0c6ec89b5a076460c7d289b522e1309660f9831178525eeb148e2512f6653cba592e6984311842358067255d307e08183ed040a1a14198833502760adc859898506be3c849589048980b30942b48dd497870cd40b497e708d52d6e8c1831122392a6e82093ff22890e4e94682f486875b341c996ce85632c3462083771861040e0dd82b10206) (q (ReplayFast.packedGroup 6 0x1ee4b4082c53052143a4d0c9a112cd26deb7c89b699b73ad47098e472e2a39aa5f5c5e10bc6436a3c4c70d0f110cf66b88cdb1a9635d419e8bea819700e4b8c80ca9a2312acc504cff8f5263a267ad25b22f5306e0b281e70096142a540ca81176e332465a84f314412a0654085710aca32ec2798cc295032ecc5de84f32695207e2798a8123921eb440f4bff80665512185c30b2b5d2fde33f843884f709ec1994be78a72306a5afc0311fb92a7e5ff8a9f17ee3c2c5f348df91be2d7a678cc95162e326462f833f8f920cfa668c21f01920762600d55118b92f1664393c719892cdeb7a8c00809f104c0274999858a266459b8cf50ac22f12613c04d1811309657e83bd16a930262f48416980f129489c4c05b11245da5fcd0692072485c7ad4bf3aa1e10e25c2c5ed08712cce2278f9c93330b145c282c519ea2d0c5998cd1045226625a4c413092127ee6008bf90a762bf2336c9fb180916be6b783608b4f16bc2d3866c82f3350c5b2817916912fc62fd826097df177499f879697d35cbc8154bd3984a2eea3a0d2b30e811266b1c8d76842302e424c8210979b4af45d64555848e01c401543f980ba0fe224cc555093121ae371886a97870c649ff4b8b8f5650a20cfcbc3033e2e2a5e1cd273026348a5ccc4ab315d0bf6b1e82fc8fd7177c3f54553a04e443c7a4926120bd05160a280b90aa647a2565cacb19292e5e5cb904b0bb241325cbc5d70ba617448274b8b97a615bc69b4b859a222d0c69a46e1979a1b848f54b77a11a449c85b918d2086462c5aec63d1ed113f630e84fc96af325c3308c9a968f3ccc22b844b1e5d2c160e8857c95f7323c64b8bad25963232489cb572006244c80f4acb992615945d646e18dc215a46974a5593e6049a4fdc58f13f6302a3b5c6b10ed51dee437877a85d321bc174822515ad28b66628ca30cc23322510c56b0ae232f2323c6472c5a2c8250dc2bb1b2d1bbea48901c80d701ac27f46e98c1e110227fc2c3070d134e365864885d321bc3bd8b5c82d31f0c2cc4161844a346a035c0b500ba144c193816702c205a417482c305760a3c00f8c2108c6189431386cb0d8a56641c283d91b2e134c50d80b126a61be4bb0802b0dde08ec1d2931700d5134ecc98361042605fcbfe939e85d3144c0b4816102ce0c9c05a805d052e0b0c15d8c21003e189431386cb0d8a118c1c294892b32134c952955b0e4a0ba2269c0b505860e141ec82bb052e2e1417b83630886130c91b93530dde2dcc37484ff1c5e603426948179162205a50dc0bf07b201740588a051c220ccc2e6834d0c9128160b393729397008c27b99208e47514c391497b81ee164249ccf731f560c7c7b5477b845a3c623b3d6c32d3d1bbe285832d0a1114ce5f88bef0a662faa086c0ab02191baeac38afa8dcb1034cbc46c38d8661a2370cbcd179d1b263df877a8d872e6469085611a651ab6ade8d468b1b5e5c62a4139a95a04e45de45218dde301c6048c270ace307227ac3a31c5a576a269d9771aa9124e39890b4851764dcb144267960e5234584421ba70a31f20cfc56d0ae62f3a0a4c3430376316209cc56f199102d605a81390d0235a209cc0b5052a0a4409c82c3087217b40a485070a02067c17b83290e1a546c145419f827202d41618439029249a4283829503da14041f583d500ba65e433b934329b61c9c5518d7b0205052609c82c301a904e605a82950caa05242f581390d9219fc33986c30d8e067a08dc3d70235067e15d86f100ba007caa5846b08d2531c28384130a024fb42e681ed26a63e3c307821b0652067c1c2421b83da2a8c0818ba515e6134c5db4139829202d44c38149016a10e4283801f058e140420985eb052260c4b65951b32f20ca48238138829302d414a84150d9219ec33f86730d8e052402e82bb003e0e14235846917e62ba420993ed0b360e1410d961b2dbe24e210dc38500ba0c9c0b3819f9a2a24e20a4c3870169046e76383a3041a52aa081cb77223502d608182f70522110c02e80b5093a1a04343840d0a461c1c00c811b065e067c15b814912ae57a20cfc10305220a5405a86810d0e148c02e87070032046c197840d05ca36fc94e819f0ebe142cab3983509ea084cc04419f816a1a0420682c710b2017422195cb2c5263da08dc707081a0bdc02e816902c2046c502919325620994133920482371274163885905ca30846df808f0c0a018c02e8fef2d0d02d608182950522195405a82b70586216429185eb0e1a6054a8d811b0a0e14040f697f3033e2e5c5518d82833f47c4a6a897a823702d416181030a461c34c1885eb2a361c1c42c82b7052a017408d82e500ea4a742518b8b059e535471882cf29aa559c52a8203041608349208d5d0f4e4fb41af411b8e1a60c461040b582060bdc14a829100ba086c364867b0cfe19cc36184930e0e28b429085070a0207b49a987270476046c4ab819f016a622a0cfc957033d046e0f6805d07fe612c3b385490236067eb14819e8a43086c364859b04360aec36391a7253a36fc02e810309261c1c51686730cfe0bdc14a829108865b7c6108461085a10c424b95671d8e1634b9b85208b1b5d745a9930082372bfcb9b992d023514865b9926c8927086c36386c30ce619fc33d86c902060a54148805d066a059c0b08bc30a064d4c11d849312ae14847638b97016b) (ReplayFast.packedGroup 6 0x35e605b845d2f1d35de3638da09aeb114ca994d6d80ca550a227c5d72aae113ca3a4d6b8bae51d471b4d6780b22ffa6a7c6c5184517d6adc80070be92e563408438971739549478de296a307c400f481da79a01840088f7503c64bb237cc4b923b1162604f91a9100624a4a8180d3076e207227bc4f7077e0ef462444f7974a0eec5d5415f91220f1a073cad721d213842c4815f01b6039c07098a5147a01749ed8cff17161d0cc908d35165e13dcbd085551ac116260af80ed15ae28f42d793fb308e2dca0b2d32f1fd5057e5778ad7147a16bc02e93fb27b633fcbb890e503da05940af85050b1214ac5b98b6926c21be48ef4aef947a1e42573d5fb27da4a0a56bca93314a313a562d32724f12a4ebc58a3d852a4fec33f8a250d1216bc27093bd2eca35aa4b7c231011a022c51e45af8b5e25bc512c0b50f7b038451245af9aee03b43c885ef158a505cbd085010b12624c9ed852b0e1a33fc07086f127f60a3c9f185af056e0ad4ac48db90f1e11b43de8a928b5f35dc3c880e10e1a505cc4993db2f422b1427098eb0e062e2c16398a504660e0c9f685ae958b505c3c88d772f4217bc280858927b61c0c67f80ed23b2138402e846909be496414795610c2a27bcc5b4a93817e1004b148a930ef616644808903120e243447688c52346227c562888503f22b5c627922695af2b5c5738c4f290d2b9e6a78d791ada1d4c2b0854e95af359c6ba856109652b165a897ab158a2b5456c8c0d15152a4e5ca8aef15262b9c4a98ad6972b32144598cc72daa32d25c4c561171237245ca4d7b851e4f8a6bbd41703d9351e6918d471a4935a6ae685412cad33b608b888505d12d7e3a189cb31a923ce02b8b5e90df21bc1f344e199da0a5467680db01c223cc270805d0f22179c6fd8d6903c60784318815f13ee0b926b4c4e111e633b43c885e7284659543158f210c0a181c073805d01b61d0c6b48c450a1535a6070820704663586147927e99db33b46aac5e50bce1e42676c4e103da3ffc872816502be355405b8f71003633b43154d5583da5b7c8728fff11e61384318862b1e42508c05a86050c0e1e445c585051aaa62941af8c4f23325dc4245cf6709153556c3b8383046616ba6a3d573159123ce02e93fb11e662946a380e101da039c06d95a7016a1164bc593db0e86313c6a5d62921d1351e2f481ed0a0e013440c8791082e289405a496faa1e25ba479c5e909c218c43158f212d024c6cb2a841311e6038405a978b0f22141cc49838707061f5c11996dd2962563c0f448f3adbe23cc119838689c313846a3473b8f961cea270c67f0fa60174076881929663ffc9ed878f0bce3ac44f782970c0e0aecaad84e10cfe1e449ed8cff1d62351c01380ed259a0a5ccae84c49a8f01743e9867f0f1e1e442f38a2f0d3e351c1618d4b037a61dcc498fcc9a97487ca6481ec835f08340d78cec9a8f19fcbc59681058619fc1c38cff1a8d350e1628d429a8f34d43e982c500ba1e443c785e7145e350e34f8d37812e06f269ac7d30d9934ce03e8ab49a5f17746b04d158bd24d7a479c05d11e5302e30e8bea959b00e4a98956a8d831a4c566466d8cda302a338c7d30bce1e1433886c12c4249221fbc3f7283528fe51f8d1480d70b1403545afa84216ba693c53f133913f627e8fea88df11bc9924d2188da4d8268dc90703fa4c8a4a9c2270a761c641bb89529a2b10ac73a915d09bd2fae1bb915096e3089403e85430f960ddca34926a959b03e411283772e225cec44e8811119e571c08b4a3f88561ea43d98acc8a1f143c3e6962a8a1f33143e38cc68517110c04a80672b8502de05b845d2d7102de287828b2d02048405b93d32ee102de05b82c1003e0a2c092859d138761bc874450f851602dcb40811f02420b142f282910c62508cc16982930624d3c046994b282a10e4302850f1aa62dcc24895a50a5a3b34b80450f858a10e4874428b816e5a04090828b05825d94b9b428b816e143c2f282c505820174318982d3062255ca0a828a8a1f02dc28782c12e6d143eb40812112e113065a5891b1b55033631e827c816f033405b968102420b1426084c92692143c16089c332f61f7cc5349c3ad02048434484c88a1f0b0428780b7019a270c090968109921794c1a94532ba6110c24e801f0d12255cb4182f72bd1288e86a938b2025270eb408125023e4522066c0b7024a04841ea820f0f56007c98a80cd03ca1eda066c3d5003e0f6468a40b7824202dc06683d50f56007c98a96df0f6f3b6c1eb83d907aa665c4ab8b531d19033616080cc8917122ca7495c92022402c7b78ff3201e4be44e1448ba1a6424482990cb21a2560c9c840cd816e143c066805d024a048415c9491003e047c8e180452d020b1448d8631305a022c2ce802b0f6e556c24582970bca1a24511934f15d21f7ccc847b7adde17941488e7e819b0334092811f23865dbc02e80450a1e5a0409082c50c6260b404598df0981033602e81210572524400f80b705ee011424e9681021e57ec3db82970bca19e4ad28a3f0136574c29384430a0a255c1a28b7127fe404c7b781d501992dc67c3900921aa2fac5b847b78522132205bc50f2d02049408f812100ba1edc05b83d507b2539c68acb311d2502de8e180b68f6f0484ae98a2519c1143e08f82c509be56acb5c87b7023e137c04681250116)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa1407d8121024a047c045808d088602f40fa83550f6a0854a8f852a86ab57ec125977f0056377c21882ed13ba0bdc3a941f5824203ec14497ed017243a42619771327102f614497ed0172048426180fb2ee2043c265842b03ea2dcc7c590fb21c6392486940b985125fb4125828501f60484092811f01160234087844306aa02e415c82c10522336cbbf802b1bbe343405e820b086208f43d487af3072411417686e305ee1e346a68344886310c4afd86e906bd10c6822951d0b7e1b9c29584408173049408f810f024203ec1aa82892fda023404580bb19b6092cbbf802b01720864292828508860b0434386891f3218441fc8431030a246c0b595ff0a2518466a68a648a4b049408f810f024203ec1aa82892fda023404580bb19b6092cbbf802b0172191416284430582149434580e7251a5da46ac4525824a03ec142828906aa047c08781212fda023404580bb19b65dfc125802b017208642db90e9327257ec2158525320e43e21aac2892fda048407d8d52851303ec0908125023e022c04683550176184414882888c230d5407d8121011602343088f8921de047c09280bb021e438405086b7a01a00e4a8887968177092caae80bb331d18461488355888602dc09080fb050a0b241aa86550c2119b601c8e7a8c23403482a90dd1f1243b483c85d70072017c04f825103ee20f441f829d0fc621243f3921d0c0228d472a944910fe44021aac0fb02423fb41aa43ad896243aa1aac0fb024202dc087900d1f1243b4b859078850b0ae49f680b708c20234045811f024a0484a7282b929c64d742df83550cda0a1430880b7075919b6123977f0d6e33746b743ad852e091c1628b5b037242cc0a44355824a0ae4a7194e5023e022c0468355075a1adc19785070661157e9a294151a990eb6092808d02420ae49ae86110116538c50b94e5050a091cba6896b023e343407d80b7058a0a5c5ef82cf21664ec487583430cd90d5615c93ed016e1182142c12505724fb49ae94e329ca047c045808d016e486c10c8355050a0cbcaa78330850b0ae49f680b708c20eb409281210572538c123808d023e5394045935d243608644f080bb050a060c1aa8291058203ec05b91c90ece039c8e687330abd1d9ec4292d5131a2cb21d6c1250572538c123808d023e5394045935d243608644f08355058202dc1d687d525aa4d145964753afc657a21d6c12502420ae4a718247011a047ca72808b26ba486c10c89e101760a140c1835505225cb49f684df058203ec16287df01ce4734399855f2fc60eb485e455f8abe42f4c178be1232a2cea399c12502420ae4a718247011a047ca72808b26ba486c10c89e101760a449b046b7848e5dfc1aa97410055157e712976921811076af5928c851343bc9d68f8881f70b04046808b023e049420e805d189e0b14ca4895705f20d8c07d8b1505122c7439591ed0306285c164821912d6068451b8b1f15e61d4c1d7985d28f60e5a144c2b901f62c9438c8583058a65243e38b15011a022c08f81250512107412b805d189e255c1b18cfd05624d742d98611071a285c58d8767260e2a4c92a8af3112a617207dc08d0116047c0928289083a095c02e8c4f058a65244ab83630d6e32243e382b919fa0ac49ae93ed0b660e3463f930710c22384a298c810e32528c07d84e30e961d4c6458c830abe026235bc08d0116047c092841d00ba0b14ca4895706c60ddc11387330342157c51b8cc117761d4c1d7985d112a220c1cb82c923da32e40ba86b68e67089c1bb811f024a0be410c816d0d6f0b14ca487cf011a022c08f81250512107412b805d189e255c1b182b919fa0ac49ae85b3071a32bc983886524aa52dc44a81a707ca2eec1d880e7199d107620e8c7718da0ddc589441d80ba313c4ab82f92bd60864b5789e08513255c627808d06c60c84045805d00565abc144841d199e31dc15c8c89058a65243e08b25044e0ec41f2889506c6255cafd8cb90b06048409282b10d2a5374389835b059226847cc8bba883b02341b18957189e0c84045805d00560a24afd82c532920484092811f0f8e2ba458a8c811916160c38c82b92d5e0ac463683d30d2a1d2c48b88e32946584420e86b71f32353220ec4190d2a0f4c2c187a310c6278c4ef8957066e197432b86612e6e56ac63f80fb1e12107430082751096590c2d884e519051ade3a587c729ba24cc4ad86b70e661df2574c2c532921f1c046836312ae313c190808b00ba00ac14495fb06ee2c742c187190ecf2c9c62782c53292255c090812505725abc1588b130d2a537444a985d1f322bca144c05d189e255c1b182890b8a16dc69e4289989e2f741b189572bf60bdc09080b708860a2452b86890e521854b9b94152fda5422144cb7d011a0d8c4ab8c4f0642022c0158bdd024202dc05d823d05220a243b397ed15d218548514ae99c7e2ba253bcc87190a31fc1148a7699fb0b844504bdf85724fb405b90288ecf130cbb6427b8f4e0d343b3415d8fae08cc0b3870d14d6057413d4bc78a863d92093c2050426035c09343ad9a9233f45ef83ad178d33f61d783b919f938de05f8a589c63608c2934e2fac360e12716c00900ee4772708c319223537ae2f0917c9bab3c744544dc9821e27cc02891e49b570d248dd82bd0709360e2f08033062a09526becfb3253118b630384590c59) (q (ReplayFast.packedGroup 6 0x2ef226ccd7f183e3e340e78fca89a7323405a82c109a61364046c987011913662698c8d016a0b0404586850cee01741c2941508d2591426c44d389a6323226ccc7d1632329c651949b193d134e05a82c12e6e0a5451e941518fa2ebc651986f278e43040ea8f8a89870b0c1608add0caa362426984d9052a21646c384c30a4a2fd4c528d9d1b1a158c6c2452590b2361c2b898f91b1a36143eb83ed0eb2080ca07878c89b321646c387cd045a49d4483893729c20adc66f44d388722e14a87921f098707b45518bf4898314ac294860f0879094e08c929523410716019803d1e4904b60968253038912667ef8e112071110622b8f56886308b49c38cec82f31a9c429820709b210d40bc859d2c5105e624c836308821a9c429820709b210d43038613083208f4c8691c10be610c40bc8f5b0982130c5928b21277e0b0c58a44c380fa2af455c916d1581130658b8ab31922326464a961128264b7a0bcc2c71eb645e48348fdf2072446c02b95570bae0c6441e979f10920dec13084c117f22c5c0bc8c911932325464b82252a9913062878f0d00fa58b45608bd51579126622086a710a6081c10984d9086a181c309823d321a47042e185bd0b66480c2188b6921d245e4b4d895720662c941618dda8917122c81e85d52055122e2eb85e322811106353823d321a025a218c59f24d20b1a1edc4550baa17d21ecd23314910f562a584a521410eb625480a10f2e22ec31d84a9159a15ac5f7435589a660b20bbc05900662ffc12891e502ee113c112883d0f8e33ecbe4430783262ffa17cc28931e10b4e9d882390829021e0f78cf726fe021a168c0592a8e53ea122cf1716663e9a10bc719173d083e4e587ad0f66194c136420996ea15b438041bd9b522eea07dcb7317122efa03fc0fb0f621eac03f80e1052a1e2c1eb83d51a9a3a9a03fcdfb041e08243d591c900fe3b6c98d98a92c5101fe14a80fb0d5e0f5c1ec83d5017e3ad403f8e5124ca552c6eb83311c3a2cc462c88411d3e3a6c49481bc841f1eac3dc82950d9906f64dd84ab13a647e476b955d1ced03ee0de821701f6083a0dec217037a03ee17c8245042e043c74e85071d6a048407d84551be109161ec83d5070a0b4405b810f1db609142838eb51ca20b4c17c8df085a7178c22994d285a30b4410b820e85a3085c0dec5070379085e1ea9876837b091412b87b9042e0f540de8d60841f08241ed83d500920b1c05c808f25c654d42cf87b68173083c09080b8841f083c04b80b5052e078c0f08dbd05170f541ec89571d25083e148828f017236fc0738297041e4f1415b828b0519083e14b80e70a0e25c426480450172023c0338dbf25624394107940b05761414145828d098243a42948b72851716d42e296df0e21083e28389710992439405c92b1052e0b1c13f92cd06b22d2c022808f00ce141424540b9a1ca141c02282c5016e022c11880b9012a4c2c0f5915f099225c403392cd0d460d641608b4b093102e6872804501164c2c118915f259a0d640f5820f012a019c7ff850700ba039c160828b1aba12744ab80b885174394022808b261608c48af92cd06b207ac0da820f2ba6141cc1a969509462d2c05cc0b90513022c05a40b9a1ca011404a809729760b1405b828b03664b3405c96df1ece5e7a142c9932192430c3b990c68173435c84c90c501724052125c7c10f9e0f0a10ac74f05a650d20fac03b24c504962f586711ff1047e08f8cc90ace328a08fc5611b8903ee1228e471be20b44a6940bd858a29dc58a408d852a289416086170caa022c162810f088602341b1843908b2500415c96f72d1e01744c2852d2846295c3048ecf070a0bdc1b08327017a2e3459586952dfa2a8c299408d811a1f5402e86770582179404582c5052249bca1180fb24063a949468dd711de0b9a07dc08b2ded023602e86770d120b042f286550116343c98a878d0c121d6c3ac82b901f63c4404640fbadee480a05ed0391bd62fe205dc5df0dfd02365988dd71331022e9e980fb01160234bf690dc811b03ec09080b71f1243b480690cf1b5e023205cc30127150236087970b017603ec9e1829120ed022e14280fb20aa02ec05c80fb0242022c0468075088602f47b78f81058a0b04148805d1f0a3df427a838b060231d45898c6d188e01bc113887d065e22640a5946e817b02e407d909301760a4407d907901f642f41c5805d017203ec74a808b011a0ae416084f5185e0f4c05e40bb81f602ec87740bd81f6048403a82c5088631d46178b1318da0a6c037822710fa226444e8821040206540e3814b12de2ea205dc0bb2fda0a1407d8121016e110c7c483ad021e415487690dd0ba2017c80686b7007234ecc60879701425e14a9e40bb81f604847c4812101f65dc4092811f0116023405b810f088602ec12480bd0006026c050802b03ea41f420388ad1012034410a91c3217a073c7e44215aaba3a420fac2850172023422180b70116047c092812101f602ec12480bd013600ac001977121b2424486b90531d6a470c0a08fc721a21b6c80483070f2e19b493684ef108902f6bb8810f017902eebb8810f017602f60fa90ce8177027c83c40b981f60484092811f0116023405b810f0886092c14497ed017202f405d8215013600acbbf8e13013e39aa10ad771219e3e240fad07d286502f605c82892fda) (ReplayFast.packedGroup 6 0x15e47298481108e23f26d7c49d0522386c7398e531d5200e4bf78845100e4ab47714da99de20a54148810f1c3639cc7298ea9013e178418d950103aa3b8a6c6c4ad03aa07d26c5c4472a51301e01d85db1c810ce62c2858300b2112421142fb89425f5a16bc33905f60b5a5cccb99180e45326c4c69501ee195c32e857f2afa356c974802f12024954441927910fe3914a82805729ba20040538398934b49a44d24d8796d245e26c2cf3b2d6a3ca23d8c7b1230910fe4b8843f094536067f596732af535fe1159794833b01f41128905120e20848d1819d03fa2a5a6bac7c126d935be1d98d809acb01740924be78bba4cfc1284615a7b618543c745378a6e27ea584cbe7161129be3508a6e9abb3224bd58cc685173dec257906e80db0a2c036478f85161e3a50bc28b142d354e145904486ab0a2c1aa412585160492338c28b0ce135261458e30887f0a2c21f4d3d8516533a68dc28b314d1ade14586b69a230a2c6da44e78516139a675c28b19d5343e1458d6e9a1b0a2cbbf464985161922685c28b22913426145983699fb0a2ca0f4cf7851636f2305c28b0c1533b614591cc99cf0a2ca904cdf851653d266ec28b29d9336e14594d898bf0a2ca634c1f851652ea5ffc28b29092fe6145928097eb0a2c8df4141851605025f0c28b280d2f7e14592ec92bb0a2c4ae47bb85161eea10cc28b04312f5605a8296977f4da4971808b2ed52e7e22b95f2969b51c427997508723019caa14169992a326c64b8b4d173e2acc1168bd502d231bc1c88bbf24e90e462b1856d19263f4c646416997aa32545cf8ab3045a2d3464d8ddd072202fc5ef93bd02d12f7e64c8c9512062514480925512121d2c559822d192e15fc5ef8be1251664641da86b11896537438c871b1922317cc248257056e1fc46194be18ac636746494bdf8e96325c3978ae9056e30ca5eacb9f15662d3464c8c97193632546ee857f179a3f44a328901120625145df8c6f079e1d2c1db94d10efe1cbc3b54bbf93d2279c15b880f18652e7e1608b4d98f6326464a8089162d0e4664c8c9b192a0e4463d83b12b822c5a1c8cc9519362d345e68c97056e30cc1c88fd31926158cabe8b9e8723325c64a8db70cc20e445cfc2c115652e263979918969b15c41119465249e50ea1b3c28b2cde008c1b34a97844a4e6a306d3ed0c1a5fea4fbc6331d9230c23bdca972d351d56747895689af502c363867f058a02d434082c3012e135c3aa877b09ae0b1405a867f0d020b0c4fb8c9b18f6323464a8641240e0ec41b192c107fe31ba4fbc2c5012e1b1c354477b89ae0b1416180b50d8e19fc3408167058a025c3aac6a926de1906ba18c9b191a15b464a44d7852a0b1405a867b0d0219021cdd94318f50dfe3d6922286970b1405a42ab9b7e5b62124c21d2c1902ce1458327027609ec1248b4d06fe0d2c059875505561dec3189423305a4c0c1ce839b0f7627dc10c84d72eb11dee14586c519ce4a023aac3271d9e1b2c1f594230eaa0b1a1bfc3270ef60fac1bf4b4d87d20e1a155c28b04fe0aac6c544d789ae041402684628ef72d343bd86c528452e16366868a96fb175cc604b7586ee5182385d4db0f211c16382870b0b992d8e0ba87d10a6a593a5aed64116c5091e2f582470dc657fc2e687850f0e392a5adc0b52a1d2d2e6858d251a3a42a45644b47946e07a259dc88d112246e4421824f049a168c001827c911f0c6401e888e893f34448b4849f23012cde350948124b901c60388e96966739b4a85462d8bd218b2598c54118b12cbe02680490991183e30784831d152cb61ba8f54963b442c89593e920412c1e2b48e0295d30f4c9294add9aca0a5a27ac05d051e03ac27a4ad78ee61bea545cb37293a38a458347b58bc20c7c3da4a778bba4852375c5dd060d0a2eaa5828a8a5b14b4b6886ea94cb3ab4228945494931cd437d43f18bc60104128884511560fc251ac065263e022c9574a258e46638250bc01f07d2507a4eec45714e5272ea29838293770f4438d922493430b14591499f88a645f20c5c18b030e4aea4ccc4532235264e2549200931b12bc477496f881a18c24b5d3530c61245e231863092273e6c0e7910891df1dd42ec92c4811f014404748dd8116023a0dbc1b7241d1fae3f5899e869f46e443486d51bc901b61a7806c9187244cc5a48bba7da4d6423241c5838a3edc0188f3090ff1a541524325864a052c0f2487581c26412430d21f066920762fc844b0c451e3e2e689ef2a421e3a3efc9311e4d1f567d387b9896245fa3dbc5dd16b91ed601e88ff29f242ec42247ab8bba1eaa3d8d167094a45fa3d7c131063a475c6f747ab89de23fa3c6c7750df51e2ea2f8e1902ce01fa37ec8dd23c113be4218931108a00f418f86d309de1bf23bdc8752259107602e841c875b17741d6407f80fe20723b3c5db13750f5e01a8d7487570f5c1d5475381164d023a7c20d1ee91cce22688c28e03022c9ce44d38d12134a13dc7b304f5137603484dc85c70d8c56b41b7836e0b8a174c2e90b1e1dea374c08b2bed1b3633d8b8489cf5b7ca95441f883e139a202d22708091ade0248b2e8d4f176c7a84653893a3eb2184c5e1061118468e38d088c1f120c11e45f583f24bea2e1cd1b2725167ea0c8c928a671f1c3e08d9e8a5b087410f8221151514965a3903c89ef13dc6458c5b0772))) (q (ReplayFast.packedGroup 6 0x13c440095228b0f3d8c3b98f608b0b1224b8645838dbe1b745fc458181422b34a9185a31c9915fe5d28c2b18ae163c50e8aab05820b9a26dd68909b62eac1d98c6c89b70ee426d457786523b3a276c57709da07b419585448aef1b8c11987d724825b7419493df05e5151e8d297a689db35ec96697a10dc613b468782330a8b0e1c07344ed8652039a25dc7850f0e19c468d4017802e2ba2250c017137511ee00b92248317005c0c54161802e058223cc0170ed5114e00b86d6888f005c8de4429802e615a211c0171115108600b89828813005ca6e43f5802e245219cc017106d080600b820085f7005c3f64293802e20d2136c0170f4504d600b89688153005c488409199b2161a047d56304d900b62f38c5f0b99005e76e802d012200fc04784530b0615fc0c7854711d622a420485db0152005c14a8e62811f02a40478dec8153023c6ff8091005a114c0c78292811f023c03394a5002d023e0478eca805b023c7658eb7012200b4054844308b62732054c02d002e3b8c2f785852a1e1be42bb8eed1da646cc90640919c6623a401680910a0a38ca048ce3305f6114c72994f71146234c457802d0152179c0488193002e012404785850b02160c02e8ed91d963a5427684eb026a181c196800b0b5a1b3c741874f07ea173496697af1da502a60548ee885f702a47748dff01520ce40478ecb08ba0bea19ccdff016e3ba217dcdff011e517c0338eca812302a400b8049011e0bec22184531dd23b2c6ff8067016e024217dce530527160c2bf88a529ed02a62288e431ca5023e20c80a90526023c17d83391e961bf43f188a3084238044af8ef888431b6c19c82fb0a8a023c14984191e961bf43f188a3081217547808e3d116a382a19cc08f015200b419c84211df2141471e442185f6362c3f188a308421114054842329ee395a211c2fb084211146c587e311460ce4016850529ee389a210c339015200b477a85051c710ce617d808f0672111c780433985f6023c2238e5f05f6111c222808f002e53dc45187e30852558473442fb85263ada047c2fb0842127414980170b0a160c75b8edd1dda176c2228339008602dc20188a30fc6023c2114421893a0a4c00b85850b02160c25d8eb71dba3b4c222847b0b46168423c91b7084111ee2c285810b065fa445e8423000e11ea17dc293083200b417d8eed0d8e1284144846289433594cba42fb81523b6419c80b70526005c75b8edd088a0bec7698db1268a16946d2433989420a4c75b8dff0bb60ce43f188a3129616962558ee28af300cc12844a18526128475e844d1bed128622484451c090bee2c285830bb6128417d97e9115e108c4518dd08aef23dc0164293805a23dc054cedd0aee3adc01685ef0af2169446a88b111ae22fc00b8e33116a37fc05484b90df2546422195291dd102a600b8ee30b0a3b4c054920d1ce60a4c77645a58aee23a22bcc5772f9e23a471945778b0a16042c18edd088a15e427684eb000a15da2bcc5850b06235446c88b11152108421185a12ab115de00485a51066108a253c36b1345049640f87a71691005e7548ee3002e10046d48e1b0b0215fc0ea85790aed005e70d802d1d6e141c00b849d1c6600b42c0857f0a023b8cbe98ed8802f272475b80171dba00b42f784432a2e37fc22b8ee8802f27242218eb71c36129c0168017005a141c7198ee31dda074425885810afe15dc0168b0511e9005e25b8c090d8e005c09281b8894f3adc70d802d0a0e38cc76984a71dc52d263d28b4c939323a470d802d0b0215fc75b8e3303da3b8c0e889c917fa607c5fd49c99c363b8c0e8802d0b0a16044e48b49303e30425a4ce1b1dc6074401685810b0628fcc0f8c169393074401685ef0b0a16042c1857f1826272460e8c1908562d224e6c9cd1bfd2c1646997cf11ed2736bee88f78a023b62474c02d0a0e3ada37ed5290dfa382a36dc505005904d636d81351bf9111e2238d8d2a9122d62c1857f031e113445a86fd8b0a160cbe24545806a00fc6f4402d9de200b47768ee30a8a3adc25597e10af323e445492571ca51516771802d1dda3bc44e68e1b0af238cc47487730b0223dc2d985b50bd210447748e53063e2c1425286fd1da63b6491a84f31dba36f42a28ecb2a4e37fa582c7732fc223ec4a398e51db923a624e84b911d123de8ec88f71dd22c1422d8edd1b7a3b2a582cdff1dd21dcc2a28edc91ef110c2c285830afe546422c8edd1bfe3b2c0c797de8af3273470d8ee3005a3bb477887730bb216042bf8edd0a063b6436995852fca127425288d711a63b4c47b893f016215e4b94950d03860bdc39a93731d9e3a52474d7cb1da5151639885830afe115c2a288eb11d2247c4a091b4939b3bc40168eed1b5a3b647718773173a3adc6d789cd063a3aa24e6c773096215fc58288f9125623ec4a389cd213536b677184b12b0936962c085830afe36b46d244298b0a160c21444a7814216142c084a72f9a36d26dec5830afe112c39896bf2a5122f62c28583117a22bc45888a32ab2108a6dac5810afe129cbe84b9d8b0215fc5ce84ad2e9d36be2818e329b53386c77184ad1d6d36369059528805b3bc46d482951b5e00b2277c5e109dd00b614880b5052a3bc40168e1b1ce6394c7548ee31d6e027c2f08d8c805b0a5477885810afe17b420b921f005a3aa45518ee30eee) (q (ReplayFast.packedGroup 6 0x2fe2181c1d5175d067629f819d2bf1044e3e48207041a044c96e80bf063a0c0c18c832491d31f144b189be91a32d5c64647ab99ce2e1214dc29b040119b66f0807d192a388c64d42899f2e407c88f970b20fd024e47993d3012e024c283866d03da0a24206912111d23e5c88e84b1175d19b6090866d081a025a336c8f3008e0aac9a285af142e06d4086911c812723cc02380930f5619b400f9309255e0fa467e840d03c254d2336c0930f565fac51a968111a2417488d901f223e444c7cb844b0cd92346b40988c8f574f4c479409391e64f4cbf696810f56024c7e7911b223e29a4c469113089623da3d5c4431f9e5a043d58a69311a558447b47ab888623cc14482971f9e5a04023911b203e448c8908a69311a234447b87ab213a019488c834932a123ce88e82892d0223cc28391290f22333c8918773224123cebf696811f9e444c88f911b089623ca144d681051263c424e99472a1e0a4488f9115203e41fc2eb863f1f2e4474ab58acd107a2a8c457850304e6446248ac5f927c923ce88d88f3223e407c88990bd062600f4b04491189721a8a47bcb9b223d0f5e1eb94fe91e742f439b911e91bb0644bc648638bc20c5439a94f31b0511c6020847087af22b43ff83d686730ce443182a2812b237404a48ebad361dec9a648e98a0e2a8a400c7851001237e88d917d063640e246ccf5d08ae45fa46bc0b5052a235c5ca840d11af022c75282c105220b141679827087217b40dc855d07f24d24c1085211a9a447246ad77921d122fe54182a72e05229640797a68de71c543a386f30f7e02a4acd488b93e65bda2a6c18f1b090d162a6834490cf01046f3403f807e00f47964557870a43a229bcc8d1a662c62296c7d12711146693e8bfe87bf14dc58489fa8743048467b433d8aae56740ff411f9eba28e48bf410d823e32840868cc2843700f418c8e0e836f0bdc7f440d5a69202d2037c06f01c206dc206804b051e01bc08e8123058a043c22f85e905ee035c160829526921e4406a83310c56017422185bd0b7e18247478d5312ae3b1c290905721fe404cb8d8f4081ab012c0db845908be01bc06b82c101aa0174193821b0c12229210dc5e900de0b1431540d580ba04740918333066a36ac686802b2d260e12037c1b711161b1cbda862500de10342f4828f0d8a1b2c16180d5066a28140b3850326a602c4056855916c214845a9911c81ab06dc206888b05860e1410d845928a60d8c15d86c72f6a189403788670bd20354a9a940b2c51086e70b82df2e61035602e804b017e00ac6a880b1015a5abc296855d0a32035407c81171016468c476889b067a0f7c46f821a867b29d41d097690a76144419e488b91162d6cbc5488b836e103405a88bf08be0bdc4458a0502ce140c05880ad0ab214848c0903b1eba460c88e91710eea4b3a445c88b036e103405a88bf00de017422f84590886012c2f482f706660cd41bd92110c56508c3029629092243e446a87ed0a4123567ae8fe120d6460481d818f14ed222e0db88bf00de017422c804b0bd2222c06d982d2b4a58a2445c1b7081a012c07780ab0bd2222a45fc1b7081a012c2f49269268a03bc055888ba42259546b045198a32222c29d8a9091172a845758ad514be2b9228ccaf115b22a9452f8aec81ab146406a8b01170e2d6452f8b808a3337046b88c0f14be36ea06ac53b1b8e35cc6728c150a32370a037c1b708be0bdc88d8f5b22fa01bc35786c722f61dd42ec828f2072421c01982550c7a5452037c1b7081a02fc17b828f210e40e488d845f1eb600cc8be8481108a1ff441e88490bc211648a9805907e6110c90880d520d245ec7fd806f242e3a8c31e80a702c11d0e7e1874290cf06dc22c85e910ce6434b0c862a90cf17a402581b708b2219c44581ff02ce0ccc0a3850c911701746118d4f2ca9219e0db84590bd20b14b2a97fa836f222ca8787912d02219c17b81b7223a448480f8f450ee600ccb8b8c9b108624c44b5911b0df614f466441b7aa1e1e44b4085e923b2636c02580bf07fe039414786310d960b0c978975b1a9a4cdc5b081b705ba0e14c76895719dd22f689088b58ee64472458c5e90d3d22963028e3a911717a4b294867aa1e636c8b5918923064104b408f6300660bdc8e58779224520de5938b230cc22c62129c22d04a520d67b58fd5095e3f92419c7311039168601b81d10b4104d64338134903f1bc428648018f0e1eea2bcc5dd0af11fb6119944a8d3b0174383870f0d391e8e8c087752305146e593837719150ffe07695a684131b2c1b187a32aea4b9410489572bf60cdc17b83ff27021174b40962920d244f48a9899720710ffe1b186cb2aea255c10492e52bf658a41b1820907fe1b2c3d1851b08860bdc0e1816720d23d6c7ef969b11e5146e1b1957512ae18bc30294eb2dbd0ffe16286270bd234da104c6cb06c655d430482bb2b32524410497490c5e17a44f242098d961e8c15d86092b322cdca4886c50c4e059cacc846306c655d49728aff0576255c02e82e3081a5cdc1ff832f06ae1eec521877b0a360824cab911c8f470b0c627476b947a48ea3a7c21d06ea588a14fc275053d1bf630b8468819f043c15980ce8dbb08ac70a410d8ada32f2034c06902191b6e3e58d7e8daf0decaf246cf9e2e11347ce44cd81f21332338c4ab207516960198f228b43) (ReplayFast.packedGroup 6 0x23cada8ccf14ba2eea0d6c0910b1e023cada8ccf177606b452e8c88835b06b462080910b1e023cada8a0d14120b0456089bb0586332a0d6c08f01220adc15d8196811f02445dd858f035a0a6c644808f2b4609fc5e98b43272e0ee462c974512ad023e14d808f04460b1a14dc223158206b43ad808f199602445dd82b71882287477b8ca6844706b41f782c119122c9404780911776088c2c78405113a24246938c99053631649798ca709a60394998429b964a0b04644808f199602445dd82230b1e06b41f78405113a24246938c99112a495444c88e10572310434a829b0542158412b83852c2e5d141a98729309e29c214dc2b91882226443c889d07de0b0464483cd164a09d494692b52e8a06841648c69068205cc14d456197ba0a847848257195e55dcbfd97d518d2106465c96290e3d0fbe1608363189e255c158d2932e8a1ca43928a70835b31dc0488bbb034e163c047850f19961da40d68c8905822b041588ca7332e1a2477b8c590e8a1d641d98cc117a651146cd9329225e052c31d80bf17de2b4a158c08f199606b464482c1158202445dd8a1d15b106b60488bbb075e06b453d8ca6835b02445dd81a7075e06b45608b2507ba163c047850f1996088cccb8c59189e2b545b192bf19722f4c279860f195e1a4c1f741ad87ba163c047850f01222eec11192f525f64cac5e98ca7021e332c9c782c7267632ba047c0911776163c50582c50fa62b0433f82c319121f440d68c77075e069c97d8ca7213e4cac158889d17a62424408875914de1a0c3dd8caf011e52a4a538b69053f02fc99841ad8cfe1d6cc8941338eb22e4a048c1c3141a28244788ccf0f860a7c665809105820adc5608c41045a0f4c07b869514fe329c7e98cc10ac652bcabe8d5b1e0a62b4480880f005e17446c4925511da31dc93c887f035a592404f858900ae0bec09987e881230a7c66588f1199e163c5058c890ac22b04163899518b20eec99593972dfe227444d8563119e33049de96292f4a02446574995853e15841638c8911e2333c68c8ca715f2481cc3c896d12ad1586644822f053e332c4788ccf0b1e038415c8c410d2a29fc65383ef2dbe313a1f7cc891aba26ac9de86170e010a7e1628ac1045a23c46678a97194e26544809255058632242b082bb15f2481c6209879077603dc62c895712360b7412b829f07dd2a5e1618c8911e2333c2c7868101da5b7c62c83bb2dfe4cc49de4a65947a039c1608f1b30ee1e42478c58f11e226de0738a3d2c525e2c1c38383056e2992478c58f141a282417180e7147a35742b0823305821f5c15b8ccb158248ec9ec8c41114a330465387f318ed15862c7836311e2329c1618c891aba2be45a18ccf0ac233049969628932b1f0cab648f181da0b0c3c1452da6a6331a158ccc705622d0c1718bbb0772665c62c42b1a72e331a0cbcccf19122eec665852d11e232644ca8b25032e0ef411089b7056126566658c89077a2b044b393771d9222746578ca711265064660934727f20b1a478c52d199e2eec47893490a5923c66658c8904421f1456089671d9222746538893016a26546608a5f017e23c24cad419271e32ba478cd21268d14b65dd8c89199e331cada8a5c832f333c6448bbb077a065c66395b5272d065e6448197199d0ac615c8c40832f065c9a48ac0832f332c64c83bd00fa065c4b393771d9222746578db71022224ca0c88f1198231049fc9346832f18740cb93bd0a1e331ca53890723462b945664197832e4ef4287861d198e529c486889f159a089403e99432b764ccc4ca966d05c6255c158896d30f1065e9de850f0c3a331ca53890d113e241c8d1890510422b34112807d179a2ba4ca193330a5a2a5c0e781fd032d2ba6566861d0a1e331c9de94a7120e468c572ca9701ee2b6615b8c40959b2b345914ad5964a62e45dd4acd964a187458b4aa596462afc03e8c9689235ef46254411836a6082048d57b083202442098411092113963788334883f139420f496d83660b744b64aa182ce4012548d345175d2a0e1388bf694cb5b74af24a3980b252fa321ca390c8649a4a6297371c3d28e616198be9243328c654810d0ae256745d74643a6360b1416195992fd61abc138973721d243b487790551e7a17442fd845700ae329c31083431242141c3fe8a731f91130e84f8d34887b1404873427184e20b1405a843c864b07b4192443d8bda476490f827109ae2ebccaf935316b909c614885ed0caa0a5421e80b5243e105c0088a39059e1a2c0dc864309860b1c8e08a6504e22ad46528c7d193a3c2ccb491f123a12996352820d1a262ad46528c7d193a0ea4bb48f0a898710f405a8655056e130c9348ab5194a30d4651822d16f636ca51cc5af175e10f405a85ed243e0a54551443d852a017414885ed021e0b0451c9517243e3a94ad8843d251a18c4bb48288887b17b420b80112a2e65d4b6582cf037208f41fc855d087a5da4bff8afa9473110c26985ed01163a9416783f9021e18accb4828893f717842ee9188939b19846ba42ab82420aaa4e4c313061a3f3a4dfc5d514c918068308601226526ee40792e8934709d47154997852e2f5495c4983b0c625c24b4d6ad14ad258eb1a92c886970d2c21c495f8c4a628a47bc287074923ce362802c8f931f2402080391f351f26c21902a864b2a8c5d7431d8c9e)))) (q (q (ReplayFast.packedGroup 6 0x185c4af86250c4e1d841ec855d2b3e19bc65a962929061c64c3e95d8822b2c8464287c5022a61f4c068ec7297a1d94b2e9951082613ec9a896df14a611aa1f0c101026604e42b681b7093a04346428abd045631541f0879b0e8a567c048962914c50f8609c81b7020204cc2b6849d021a0e042c68c55190a1f1455e822b11ce22cc4a884b126ea0aec61e4381990a2af4115849d145a33141c08c550b1a5cf43ce83e101210e06662849d145a2af40b38091190a08ac5908aff10fa5cec44c879d11c21adca5e987d103e25420dbd345020104e60809345020212740868133027206dc0f9c233036a367403481e8836f04e40da8ec518b608cc27c8d9d248207a49ef828f0f4a3b1c2ad8505036d04e65618cc91916639c09c8b271992075e2a0809083970ddc0484139845a1f44b824133893a4d24086841102010456048843f1132225c47089450d6e52f4c58877d0de2239c62a81670a1904060808139269204040998bbd0ace04545da4133820215cc2b48cc3022b040409c8115177a49a45d58af30a92166454c80910a7604cc9a98bb8826719845b88bad01aa45ea08ac101027215cc08a8c5b24d22c9c64585490b0a1e640484115820204e493481010ae62b0c064813919162b0c10f85490b0a2c9c08a81d70266069c63c90730395075e5938c8b05ee2b0c04880f501f20ddc21f87190a7646b444c889d0dba576403e88e103e60e04b0841cb964e340c04883850a7643a2099c175079a087c100889d087e024208ac21f1a9a072cad1980d20e6310c1648c6b1a061212080c5f50c1e5004c6e8101157a61040998c8516420454b9281cb0772568cc068c55012230f416482dd01ee114c6324115964232140808abd019261045f28cc529ae4cd40fc889d105e20440eb8115029e01f462a8c9503631c3405a87908267183c2fa940131ba040455e80c9164204cc62a81b1297a31cc1d9813318aa1d640d8855b01220dd40d0814f30822af40eb882b10425b8434e8c94836304cc0d88c5482030b0408041b1964213cc65a817501221adcb1488e5104a1d3a080c49d1642087408082910caa0b146628c850f9e2c840488aff036206fcb9283e31132226c4a789370d0632549de861d1b211a0e04586828363321404c928d0d6e5c94ae24101990a2c8410e809115fe1ab408081b101324c6435b866f11ca4a3444f9725087d06c665582c5198a32143e78b21037e5c941f18899113a238446786b71d0e11b49e582b91879040657f8091190a2c8416289ff02020e340d8889911c21adc743848d0e151ade27184f3294632d2356c091058a33146428b21192a4ef460543ef87de2c4a34ec0b51099183e2fa9401176d17d62c7856f321e1d6457985352ebe08a4c898bb92c1e243444f80912e2221345d545358cfe19545798229093a2ee430785350a7e583c48389370be914d63ac8bad0a6a2ecc2798e090ab63a1c3d997d52fb514d65d68bb90caa08a44d785352296022c080838d14ae48cc341c2951d49183e30780b51759183e54c8af3088614fc03e80971eb517d695e86b9177116665d98125176916166618125197514be64a9025024a324a28ec9672be24d1a24dc4df093611821bfc7f1285a0a8a175c7c30bea51da143c0910a82155a010c70d01225acc02e870f0e0e173434e82c50de22a7428e96a30b3224144808903121a253c4768945113e1cf4a49879b0e36161401083e719150086b51805d0de200843bf86551a9a0dfc27682eb050e14bc16e875e8a5f13b4a12852f05ba0684236854f18c516165408585269665145de458580ba52f42c28d4d0d5914765db8c851992147411083bd0dba1e6c5a785731442558c6834599ad46166228ecbb7190a332465a83bd0e321b721fac94f07e907ce47188110a3a07f40f981168aaf255c2ab41279d1e049c901427bb05a4ff2082c8bd224502ae46f860e80d3017402481e327be1c7c055816704261a0c9a280691b9609ec7f788de80d3017402481e327be1c7c50c8a3b020a01a405586b702ce1a0c0f083a1268a0e0c62c833728a634ac307917d20723d6c834915309c61784bde9215116e4fd462a471f83c607840b3805d00921c7c10c468383c607840b380490d06086402e871f8706036c4f046838a0a141c37881e303c20e840b3934500ba012405586b72dc6118c4f280911922325458b8c0d1895183e81c911b1eb645dc8be916f0b6700cc77d4583a5c2160c96b45a5868602422b0c7d1270514be3b197388a5b17748fc437f8f4a0dfa036c20b00d906be10581ae84231924108438d8b660e32276c76311ed123e51e84ec88f301042d2443f844e2dd207dc58f01f504b604e812c841f005410743f394ce6502168c3f305a110de6a18630880b1acc23c41b187ba10120d7c1b1035d0e362df838c886b0bdc7424359989e255c16e835886a72a8c21f8bae868306d4350843709e6567c2ac87ad0f4a123c2978cd5086a290cc05850c85372a140648af28447325c4688ab3175a3234299985f186506b68ff89c1126602fc92a93a7052d02460478cc724d202420cbd3a32e790246048808f198e06b4a008196835b023c9a28cc6812314b4047c0910b1e023cada8ccf177606b463b82230536332c1a082c115810d063a581a7076e4ca497e80bf0caa2964915429b8586088e64480910b1e) (q (ReplayFast.packedGroup 6 0xdbc52682488363044c07f8ccd0362321a0c1c40d301d044e5918bb9022603f466281e503060a1a0f2c091190e0ddc07e8cc50a82248a0c1c0910226321c1bb80fd198a150407f8ccd030631d48398cbf0ac62f120c1c3b12b81044e04880fd198a03fc66687c301c62afc1198b230a82044c62b8167004e329409c85c7120a21e44a7818318ea0f3c1068c6714d60dec3d382b7187e03dc2c880bf2dca07941af81a127da4bbca298cb6841b150438d961506de528439e41838226315c0b38027194a04e407e80e3198a0244591854101fe33343e18abf056e550461f80bf12f5044e07e8cc501222c8c2a0823301fe33340718abf045a281c50186f506ea083463a81b328b2329409c85c72c6e25d4c038d69181a24143cd87170e2a319c65b88733232060c32d86630432243c0898e58841b2c8c048837501fe333437a80fd198a15040718abf045a1d2c1da94512c6e158c6528fd3197d079e05f8d20836303f49b28cc481ff2c8c07e8cc50122150407f8ca5033704e48bb40ff81c603fc0cd81b130e1066e07e8cc501221504874999718ae038c07f819b177203f466280910a82143c1c38ef708221d6463a8cbf0aca10fa0cdd99701ce0e1c1f487d702db0adc9ec40ff81fa331404885410a1e038c55f8c97154a57e44828821332e315cc388ad103364b7405f8bb9029607b207ed40101fa04e46528ccd03ce32dc07f8cad283205b20f3cccd01fa04940b6ccbf268a15ac5dc40ff81fa2c8c9348139194a65240488c87199a038c55f841b0a761c6464b96d7268a103462b8bb90aae43a41de8fb30f02185c23540fd82da03fca0080fc81ff03fc0b6d345177103fe0718abf24d22c8c07f816d1e8e01f4552840d1ac505b600f9949218503fe9348c8703865c9c1de919d199903f6666926901fe03f465f40ff81c62afc65280c9190e297c66640fd81c632949348c87157e03f463a95a3058d03f6064922c81c7147c9a480e3177233142b380fd199a0ef42dc40fd998a159c07183dd01fa4a9cca4856707ba248c09c9997194903f65dc83dd0772315cccb9949194a04e45e240e381c6329409c83dd03ce03fcaf38c67046203f463a80e12dbe515c62b837d05da0b2c84b40fd846203848af40e383ce3334118805d01c603f4374816d0762457c63a41e787ba01749fd82e3198a159c9e38139194a284400f80e682db02444d08c970a864d242ae40ff999a1f144d082270a6a31d41d8805d07ca2254441889910421d2c11880e12dbe315c1b882b901fa03fc0a59987197e3b047739349198903fe4d08c5706e231d41ee80ff043206841cb82c902da46c4bc48cb682db365caf140ff934205b40c195e32b1503f6118820d01fa03fc66a81e68acf075c4d045358a6a02422aed6ff198914d629a8a65199914d655089a106ee315c37a83bb0a6a3294b1b9345198914d611894588a3f0b0464344fb844e59ec28844d98442159471044538f2e555c8c24435a4aa38dc15143938d261f34a2e43458d8e458c329917a833f4fb459b413388b235da046c0b5005b00b4380819f01160b140468507052a641402e8271005a11a4688981502660d1488e434ba2520242046c02d0b4a023446b4345852a0b0475294251a990236045805d011a1b342218291147a0b042698677052a5bdc752928d068a5fd4a0a8ecf070a61fcc5d83270a1a3b445f68aa30a6a5c921a2c02d011611a2046c02d011611a4046867700ba1e143c3860b0e0a3b3a046c2c506961404046832d011621d40dc832905ee17ac0168291058a0354380868b2fe61484520408d858a0d12016c02d09f60b0404643458dca10e2016c02d058a180c969419f81160b1496d402d872600b41a286790c8a08f421a87bd072600b432a80d50c2e0b140dd819f14a110d62e2946c868b00b41c982c525ae022c01682c5134e03947528f4305820e4c2f284430522147c20683a305fe313c1a2402d852a19dc2f282c52caa00b4a0a84e105820e4c4008435062e313c62c84d908a643a221ac08b05725bdca0a867709c20b0402e83930bca0b149e6935924064b4ca118557086a4aa44ed43938bca022c14882c509f62f7433b805d005a200419a83310276508c93782952dee3a949018392805b01743d38605005a261227dc08b058a13ec20692da8a3f10343a985090c0e592a27dc2c5306113e602e8d10890b063cb38445395ea15045e743058e6a5eb205dc6d5060a1dd405d443f845216549278d6e882302d4b6e43e38a1212dc743424986de09221f0d15f00d2512a175c3bf05d50f6681d93ff227d09de81f938b228506de10f80c9139904e6080810d027262940f982330fae4fec24e85af17ee21343ab8277136e0b345cc41398202043451e978b0a89043608a92690202045409c856d093a04340da8ec518aa06dc590838186ea02420dbc1b5046607a40db849d1b3a01a43ed8a2d052a431a0dbc1b51d8a31541da8d9d302e31ca08ac1390ada06dc08a8133157a32540488c8506832dc45904115893a0404099805d027215b40db810d190a2af41c083e115fe0f8c07c8cab022a0d0465a4115827215b40db8133157a0404642849d021a0e041f08aff00ba08ac1ec83e301f232ac07b8c3d2abe1064a088b2101221f1408a87730a3d0f8e3e28abd2dbe02fc6bf43d995fe02440da84f9190a) (ReplayFast.packedGroup 6 0xb0c50d838485d301740258b4683d3502c05f8591065a0ca4055836303d2080c103823316a20ba423192890a020a3c1f090ad210e45bc8bd911b0f6e40e21f0c2c5151e2dfcc8080f91afe1584b4642e988860bdc22c82e9015633d4ca642e9821a2dca0f4c62500ba0e5c2e2940b058a02fc2c8832d06520bdc1b198932f4207a41f08c45036a142c22c951900962d1c4889289051e0aec161807304ae599407dc2e9151e2cacc8080fb19c6134408b459580ba624c0f8827b0709164619680268abb1a4c2ae4431807e3ed21ecc0f90861043608683d88b0f0824c234585a3363d822c0cf4d031a3f522b7d3db12b9159e34a855d8f8e1af228fcb8d0cc2374c5c88d691b9d133609885a0897b17943c8443f887e12f422197b700ba0e5c302860726a6279438685010a4e0b0c1c3849e897b110c9be449f989e4f5221fc6c70f2110e6087829b15e62c7c2668b1a88370dac93544158ade292a1f2c71b06de1cf21d8c7c30ada28aa1d3c2290a7e5c4a191c7950f3a1af2169c51d274a152c7614289a11242bc7f0911d10b640ea111d01f1e8a417488f803300ae2df20d8d14120c2510c7a640bd9f6e3dac7f1970b1f7902ae05e80ab0362088c1698223015649a44c34223844606c421c850103720a242838bf30c6202f404b80ab24d20e1c1c281ed0652478c2cd859d0f4e1e943d48203040a081c1b083a710a63aec191936719d25a92191c0970caa2c5c3268a9f1f9e20540c78f12844706c405580bd24d210520d8d353015502d678b81d51eb902ae05580bd016a4c22055c0ab04460ec40d880bd016a2fcc21c850704e2140455181ed0272040c46c8bac8447088c05583b1017a0c8c05a86cd243e10e2191c0bd0762105453480e30362195405a8a83056e04e4191837b01224ef4b3a8cf0844702ac1d880e3017a0d8c32a8439016a2b842f682712a1e487c20a813907d60fa415b8a690f561c4c191837b0b76088c04893bd16050c8e62a8c2b06462aaa0ceca99157a15c456140ab8762038c05e83630caa023428f80ab192a2acc21f8c8f045a1a4c15b973b18f502ae0d880ab011a2e5425e8245023e19e434485ed017a01741b197ff03aa06741f5849f07c9067634484b7076202f420a8d5f0a0e009a055c419011a0ec405e865501c6147c20d8655017a0ec407184190cf21a240468b95097a17b402e819d0ace0b1c1f5849f0aba2a8c2818507277a02aa2b3c689097a0ec40718419017a195415b84150a0e2a8c0f6855d977a2a643e08f92833b147c05e8ab719560ec407187cd06c6067458d451f811a2e5425e84b70762127405e84cb238210fc1d881b101c6099c28f85358c3a024228fcfa7207a45fc7af9167118207542c0449f83da4394281850731962da4055443f81c6195464a8ab318661a2434a8c9b315a158c1638fd11fa6324a20dcc951566323c3e68f92882345fc08f8e5522a90f965de8af315322edc3b8819c87bf0fa411d43b18d9a02f40d88363016a025c26b829505221a0433f83b104e2487c5518139012e3d747d298bd05350ec616183b507623b1c29099170c810ed680f910930e65c7cb5a43b1858635320d8c6c7017a06c2144c0b5017b0ec401682c1003e0b1421c8bf31d4a530c34484b7093a4d24148810f017a0a2427b8d4d05ee0e8c5eb832729be357a05ec02d05824d241d8801f058a10e45f98ea529865a3c15c96f7096e1b341b186550c2e368432c97b92d52038cc688b692dfa02f21d8c02d058a10e49a48271277a066a1cbc6cb11e50dd613f910686a74d945d743258b0e3d72165d35327790a1e5a18bb684cf3d1488f825388ae446a124c4b704e1086e9f687f51d763c7c8f14219abbe252a106c1210086659a0f2c97307be43a20dfcaa304cd05b67e199932f25044e0b68043022602dc6df934501dd05b605b8dbf037e044ca8c81e5246e05b454841e5a70211740899269016e0b1ca40982d092d05b60e1816d022649a405b82c7037e546491b81e5217a49a4b9b41e5a8065da20b6ca27022706fc0b68043022654640f28d79055608cc1d086a303c22fa4b489773093e44fc89b821b228507960f285b502da010c0899519016e0a3c1638d7929020aac921929d2ac2007c3258be30f6653ac4ab41e5816e05b4163828f253a5954325416d82da06fe05b81b1816a18c20b6c1132a3225c2089c113012a018405b81b10bce35e402e80750c2e508cca58ca3194a2ad40b68c9c836302dc6df81bf03622814c3781e502ce2eba0f2c0b7012e02d422195190c2e44f47d1917b22fa446c01d81d50eea328c6528ab51de61a3c8fa41bf8362044ca8c80b703ca3ecca118095253a285c031820306660bd40d981bf05560d4a0f2c3350363044c6bc80b700ea185c0f2820d0432520416383e9049229a46918d251592334c34a81b084934abc9e68be10d463de210cd519016e347410c92af279a285c0d985092442372a10cca691a3908360f281132a3202dc30b8097253a285c046851326d21e440da81b30a1248846e586c31a8d07960dd8c4c836303dc129416d81f21a4c12941138086011419240ff84661fb4034915e81fb1f5c119816c81c703f4662809101c6150459140e3964603f466280ff199a044c91c8905129e20840d880910f86038c55f8a07140657b462b869918ea299c633871b19f2))) (q (ReplayFast.packedGroup 6 0x105c7e4808d031e3fb458c40638022181c91f404f8b3616743d396bc80231b2c162805d0d8a317c0f4895f0d8e004402784bf0ca22f5416286cb0d8a317c0f4804f0b360b0c008802105761bbc02e895f0bce1b1cba984bf0912192424e929d1b7e110c02180ed00e2635c11d871107420bdc0e083592bd1013e0108011009e018c88182c32e6e4d4c4e14063858a017436586c518be07a44af8651009e18944cb404f83d20084008975308ba0b1494e8dbf00ba1b1c2f380bf2db2010ca52820928160b0c270828f1a9e018c87483e1217e49643a140118d961b1462f80210bce004402787110a0e0cba027c6cb03d201743628c5f12be1b1c2b7401183d2008416182bb058a017436586c50c4a1b1c2f3804f04ae4fcc8dd819f1f2a0d5c008801b17f260749dc8a43052e103405f80ef0b36082407d90e8809f179c0f4802108b2189436586c518be017436380710b361c44280841303e205f439681f31236013a0bec7ad0e5605f4b71929b05e907ce0108d4a83e307a42f386cb0d8a317c02e86c700e214042cd8021058611644af862517f2607432485270c9e28a414b80bf009e0f84874404f804207a4365805d0d8e01c420686430b360b0c22f84590886082457f8d4d325a3d1c82d804e83d31b2c01085e7270218bc34f84370c0a181c161859b03d257ec1ad849f27aa0b74ba48209087e35349b341e992ae271c9ea411b8042046a0c2c0f7137a35fc21a889483032c34c228a8482373cf499e90e881d7113486e40e982725d0a038ca2f3225013e8619127225e1bac811403f8e762554288402180424d4c010926900ba179c1c38385065209ec102859c804301742f38021058a02dc2bb8f210c56181c160838504f65a4c102821302f62952010c0eb009e189403880e9007e0d8c1618020809f01c4196832901d601742f38f210c565954302811b003e0e14163827b0426358415a8281009e623a08dc5e70c5601c4196832901d20f7c01f80eb01560dec08d81810826140439381e91c2e54d40c28d3c83d3657c15b8297175e6584c1741818236044c2f3820e8237179c31581e901d610341f58ceb00e25954196832901d202ac28582e9081a0f7c055851902364aa40c084f50991046e206850b02360a3c26441e98e1a01c601f80eb01d2179c1c383eb09fe4b5c67581e90eb2044c172850722ee1264370403f80e20b0c0f880eb247e00fc28081f2807f179c01f849d0226083e17280ea83e71c9cb1441f1a4d201c207fc2252809030e2ee912480e301c41c283870652030c07f870700ba179c3048f2106a20c742e640c381d601c40f880c305761bba061c05d01d601c431285e70d961b141c281f106a21eec52183970c921374bfe8635070e1c341949877058a00fc24e80e906c611642e4935307c22a3c29080c3051107c60388385070e0ca407fd63126a658a2038c0710aee179c02e838504f60e1400f817b02fe017444540718bce3c8400f80eb00ba0e1c1639877070a48fcb2a83292962084c15a8d610502013c4f0403f83e200fcc16807106f607ca038c0eb007e48fc07f838524d210342f380ab05ca0fa403883a1099101c610592a92c5100fe0f88329007e03ac312805d09da0e5a01fc1f101fe03ac02e80e90156179c01f86091afa3c8416282bf070a0d44206870726a6118c4af807109ba2fe41aa8d09148636e49b0820f2c3d0afe1bd82bf237500fe01f839503e200fc07580ff065a017405585e7081a1c1c38685cd07d60d145ff403f83e600fc0f880ff01d603a42de840d0e1a0d845a99353247d0d8600f81f1065a0bdc07584431f9e063c795403f83e203fc1b084c5003e0cb417b80eb088603a4055840d0e1a29d47e78553007e18d407584430aa21abc94b8e6f203515462de923e898b0d841cac2c330590d860f983eb03e203ac07f832d00ba02ac2f3840d0e0e1c344af85cd19d60d1628c850b05d3154425f41f383e203fc075805d0bce007c206870712be0b920f8c0ff070e160c0f4c0eb081a017407480ab0bce1c0c3eb8cff27b65b743c790492d82181c304838306c2514c102821302f6342cb2f84c881ff64e42f380ff0c0e18ac0f48d01072a179c07f8607143618aa0f4c0ff0c0e01742f389ef0c5602acc8940ff81fe1c344e5940116e503fe07581e90a0203fc0f4850101d607c4089846283e32dcca29839483d303ac1b1861703d20cb428581f11c4a1c9ca298395247d07c69a9926930da4d242ce859b16f2217454682070f523bf426f8a4e83d34b84b2398ef16e506be161801e81ff289c23140eb8bce1a7c9f780eb0c621f64afa8fcc81d718c49f781af01fe0cb419485e70c5e181c34f805d01d202ac7e683852d320aec075829732ba60bc262995f175d03ae1c296992f6e02ac07598e3016203741a298be81d703ac02592432d8a62fa0d7c6310bce18bc30385bf0d3e0174161994b04263f3207fc4ff0c6103a6074838701d2179c07f81af0c5501ce0f698932f42142c22c807305d106be02e80ab072e15bc70340ff846603a4304838301fe4f7c8ea94b109ce01a4c4940e981d207a42f3869f0c5e0cb40f698932f42569cc558fcd046607cc68540e983d24e042f3869f0c5e0cb40749893035e07c47e641e9865a07b42c8832d0652179c0f481130c560b9402581af0b2907a638681e90652) (q (ReplayFast.packedGroup 6 0x51e012863d205617747ea803d028e067c86783130b02095441e91b904fa002cbc6419f9faa067c8a081471e9a40acaab88450ffa009431e883d237209f400389dd2279067e1b180250c7a40ac2ee86170022451418f88ff107a210c42091b9112224a413c91090eea5efc44783c30d2a07344d54147a0563f5401e80250c7a17740a3836322120c6412a883d108a210c42091b910362244494827d04f2002c14c819f0c2e0044a48914520c21dd4bdf815702b20a741e1821d1355067e012902b007a1774884831904aa20f48dc95031f36010c31e8279053209f40068007250a21243f18363228205f4830829d0bf62fc48cb819f00ce02520cfc71d228240ac01e8eb3226603ecae1890b243a35ac3e393cb1196233443c826d0db251220bed96d1ad9051e8158fd5007a009431e85dd219e0c4c12a883d2372540c13e8f9b000e002c04d8147002245048848fd5040e40ac7ea803d062609544218891107a21248ee83c103d20dac5f89060828f0174021902b1faa00f4867831304aa20f44348849228a05f4185913b214a051c015806700ca180419b833503dd05f681591451faa067c47f411b8eea433c8a2913d20560c545244025a05607cc8a28025219e0c54a208841125218f48849209027244fa012c1c102fa3e6c08d813b064e009208dcfd503e645140e08389041e44eca8e8091066e40ac0f9914511fe2104494863d03820e24107913b24424424bdf87c7071e20f4434951d023641847d98f4d10923acc104946b0bfa1c5c223420fa05623fc42189311bde4422104d02b03e6451447f883d10d221240e08389023641842fd8e6707ee3d3489d8fb3244107ce0e083892056177400892cd0dc645047ea803d03e6433c194953b05e60bbc8308015003a0cdc128883d1092399c04a8f4c83e707041c492cd1faa44240f9820783a644fa0f9c1c107124b347ea8011228240ac4c4884510360c4c1b181f182aa574489e41e9aac216020e0d0a5071644220dfc737227905de0a58363228a00448a0902b27da44ccae18176833f13bc89e417d84ea29820b6d5c308ca2aca093cab12eea31ea08dc337069255fc85240fba2664504ae1891481d74c94a2d92e881b72c9c1dd8b0e810312bca1840738e1a148c3c8402580d2597a009c8eb161d004600880210bce004c01280730236023404096812f06044cb2a862b0c0a12fc82483ed040e126a040c02100e60204874805d0236023401287d724d2004c00885e707da5954315819f040a081c3028bff31560e348248e252d0a266a040c02500e6179c0088f21004201741f6982d040a480c386836880e700443188073004a4c7401085e700223c84075851500e602dc06d8f3d011a110c08780fb1632415402b8127006202043fb87e3243a437498d9846824f1bc4b74984681f701cc01080b71e7a43a40c78fc90a0e067a075c02509c2009403994150042036c8748011171a0ae459586953202185cb4789aa81b700943868c4e80e7017403980250026004401085e7097618acc16819f058e181c2709481280203ac283849711d62c644cd80db15e6012c55140eb8bce00443158607305a18c4010849d081e569406d8e2521d101ce00893812d02044c04680730991018e2b6930e804b03ac9348063004a017400885e70c564b5c0cf86050c0e0bdc089820d093a58a4b4340eb80c60094039c073051e0092039c0110bce59540cf80b7253a192c1634063804a179c280806301d6141cb40801107fe03ec1198f2100e503ee012801300ba012c06d806281d7012c009801101d625bc07740eb8096017416080db802200842f3982d1e421d52031c0130a024c6c02e802500965b8c00880210de2185c8748063268a38945b4808d21ba43bc87385170a3d018e01090e92d023cf42838fc9031e4c6c07580130a020174012804b2dc600443788063093a1034712981f24d207a2031c02121d2004c07793492c51009601280630a0e004408981ed15460084057c8eb15e5018e01280110226067a012c0110c6202349984013802260b4010817d024e0b040b6811b00c6118c206808d0a02141c20080250046006c00980110bce35249f99655184623ac58c80af2406082cc4981bf016215640e040af80c605f408d8463081a008428381270582004401180250026179c07d85011a92595461188eb163205b4046840106d206fc05780db065e1d7c0e0c439150906fe0f681bf1171049e0e080fb02fa00940118013002200842f396551e42255c09382c70502464a0e0c011305905b693480fb003600842f393f3009e255a08dc0110c6103ee07d802102fa3cf4031811b08c614040b6411b81f64d14a00802100c643a40be8f3d01d649a400885e70de2185c31786050382046c57e8b5516da07a4110803f29161c645b241c18a0e07020f4cafd16d62d9c5aa8b6f044207a42998c25106107a669f8b6716aa2dbc0e781d111d105b62c790e90a0e3f2486e873321cd03ee01090e9002203ec05780b1038205b45b48b8d1c4a140483c808d21de439c87590e10cbe19841ea416d816202bc03180250bce07a428096470a4e02340b640fb804243a4031802501f612740e08e25081a07a62f397b70a0235220e0c17d033f018c008891682fb006c009809481f7018c00980110226245c010801102263cf487485e70a0e) (ReplayFast.packedGroup 6 0x2ac3c8859d268a080c1028385070e0fcc6a641358a0e067c055879103e249a49a281350b3616740488e4f0f4a080cca9988c83e3067c2818faf0156141c458809116d26234602917d207245ec0f4c1391cc9067e283819f0121073679e900d21e2439c2d990ea837f45f4874917722de3d6c81c87772c7506c67a2901f217a446c89191190da6218a0cfc8b1068505de2e8903e828f4fcc15d829700364ee209ad3532421046e0088a6881f70c9437d405b869a0e12012c01108d1001e1a483e907d61d72001c0250016450c07d848b2282000c841902b051e44247cd8797107a21144218849100e224408d8299054e04d415b80e320c201d40bb86b30bf6097c12e80070012014402d81471faa244c730929f309a198420d83c8828f011404a411b8006420c147800b12e2000c841828f00161324815800321060a3c7cd910901f645040a3811b32a9051e0019083028e44dcaad83891cfa002c8a1902b051e3e6c3cb88411252442411f819f0cd6169c0d881d5195230d412c89bb194506c6087800b228640ac0019083051e3e6c3cb88431122442401297870789067e005819f2285051e00591432056000c841828f1f360eb489f413581f6000c09a9082804b40ac07d9141004a3d34357848b0006420caab844f107e44cc3f397f720c21aa444340258d5e000c84180251a820a3c0a34025858644240128177a0560c3400f90ce804b1abc0019083051e051c161800b058a03ec0bb849d2fc648bc0128e7d2f8e2aac55e8ab120e62a245a141778006420c14787c9205603ec8a09409107e1f9c3578f9b00160b148a1848b129a16a40adcdf50c4100961c480250006420c14787c9205603ec8a094091086224435781471f36442415d800b00ea1274bf1922f01926584be383c7078202440ad90cf14b62d0c19480f719ad056e07d81bf228100960019083051e1f2481580fb228250244208929108622447cd91090016300c16286af22864514955831b0eea00948fb41478016450c89b863b20563e6c91b894c826b0a6415381b081f7002c8a1902b002245140019083051e44247cd97ef108224a407d86af12e247da07dc003210644248158011228a0a3c7cd97ef108224a442189310016450c18d80fb0226127447740fb828e18248308f4d0c0e418c2f9902b0066002c8a18011228a17840019083051e15e405291091f36210c18d8775112203ec30b86310122038c2218134828f40ac00891451e9a002c8a1800321064424939884311221dd418d828f1f3603ec315902b0006420c005914322120a3c7cd8011228a0c6c3ba92731086224407d883d1092178430b80e30c6202442218135028e0adc153906100ae4fac12d833706de0e148674147802245148848775097a310a09ac6950ace24cc92a82a124f2534a07dc28f00221abc16282bb1e7e440caad8389132200961e380c91585002e00182912105000e8848003228602ac867902b061a002c8a280250ed203ec8a0839f29e260fa07dc0250ed240ac00591450bc2000c8a180ab219e0c3407d94f115ed03ee89f902b001645142f08003228602ac86785e50d8e3c8457b8843112220f442480250ed20c3404682951aee3e6c30081d506da0f22012c0032286009414a8f9a804b000c8a1808d004a40ac00591452fde21144038039028e02accba839f01210096815800b228a5fbc41f87e700721784001914301561abc3639141073e03ec30f85fb2b324182005c003228602ac867902b061a00448a0848b307e20f441f91b90fce002c7cd80251b1e16a409a86af037e187a09ac003228640ac0058f9b004a04d405590cf061a00448a0983f107a46e46c786350f92211440385eb0d16051e24e92ad227d04d681580ab219e0c340089141307e210c4488769078e046e0ea913e804b002c8158003228602ac867830d00224504c1f884510360e241c590a5259a3f544898fd50006450c05581f0801b0b0c26b867f1a99002e00182952285000e815863d004a051c0058f4d2212268c090800d219e0c3408d914500224504c1f8b3b107a46e413e8003013644fc3bc8be7078e12740e196d8823718f42ee8775023646e413e8003013609544218841112224a41e39209038612749b9411b8eea223449283c72412070c24e82aa81471b5472d834f276500360058f4d13460484884814700d24b8c193832d214a4a848a2400ba21240ac01280330bba05dc8678251107a46e494281cd0c7a09e434a827d0146026c00680071086224443488490fc6051c0f48f9b00923acc186824b0016429409d811b026a16ac130906102b60a942aa9255166644ca09ad02b006617741288843126220f44248049047e243c09a914100223c9c8a2413597e217e483085552265046e19b91990235002e186827d0146002c00382791bca0b5416b833b0db204d4152411ba05600cc2ee8251108624c408d914482ef40ac01981470c7a1774884817705ee0c9c1968255214a45141a7883c82ef051c884902b0066009431e85dd03e6451400891412aae20f48dc884904f20a640bb90611cce0cdc8cc90a51c1a141489d41f3828e07a47cd910900d2012481580330c7a120418d883d069e523c85241e9a05600cc0129503237220f4aab9141002245142409108839b40ac019863d033e34ba0e0c2c501c5067e8848779227d))))) (q (q (q (ReplayFast.packedGroup 6 0x136045802d00123d84000828f1e6e18f479885dd1e8a017406b80df00223d8c18d80a31e72013422c806f144a3d6cb718f5318a2145c7ac404d811600247a28f311ec60c6c01683250886000ca9b992f1dbe3c940418f588013000406b80df00120ae408e8123051e0174026814113e60174016800304ae00d40458443021e118c23586ef08322fd421784330022051408694d3004a41748389065325d0436001903f203e41045f48a94809b00b4004800304ae0ae4045846308d61bbc20c8011021a40fc81b9039203e3fd482087af07ae3edc026900c821b00b4221810f29a60094833905d20e21dd46e640838002038401684430a0a04f4b2f82f70f220432026c009000600d400080e101be00b4221811d024633b417b832d064e2a6c9ff903f203e355c3ba87ea80130ae400080d701be00240268fb7080200040728507026a06fc6548057827240ea026c00101be035c004804d03e20b14071800101ca038405f8b1915e620dc09c82c1282a2c5459087cf16862f641f7404d805a40fa004c02d0886043c004804d23ca5a9cb2889fb0bba0c4c8c2802121dd0136045802d0886043c028805900ae0134012848520d10026200808b005a110c162810f0012534c8f28051009a3eec83190691f62141c09a862d20a241c48368731061101369f6935908d100968ac93ed20dd00264fd85dd0a0e3f92000c08b005a110c08782b9009a08c40008fe51e4a1774a6991e51f7601649f68fd6800308c40e6808b009a071415c802d08860b1408780090c5a4fb40128237108a1ff4041800100ae063c8344025811608c4016810f00490026118808b009a071415c802d021e0024012cf611e2e1e5c4228807231e3d72004c02d0886043c01289fb04a24794770883d0012014402c9063031a21a486e915b04d60d2418f833705b2429a012c08b004908de12884531eed08c6026802d021e40fc7b98fb704621fec401918f207508c60458f310886043c00081f1831e40e20e6c08b009a071415c802d0886043c00181f1039a101c456880904623dcc7db80d1039e407a118c2b9009a07349e18002839b000c045802d088660cc11b883527da54dc2328011307901360168443009a000c11882f7039a4ffcc1941cd84620bdc0e6802d009a07c43e480030886101c13b938b1152229c7b99041126224a44c6901e846300b4045804d03e2000c15c96f71d4a08c445d82370116110c08796b51e6257747fa4237805a022c0f880030886043cc19923129a60a2a118cc1f27990736045804d002211aa026c08b005a100409a8297033e09d4283840100ba04d402682c1037e073462d84f710aa08c409d95ac839b10040df813505823a9417b94c11a9a08dc19382dd0a06340c0e642379d4a53045de82c501c60ae462186950582322c3e78b27044e0cc4c06836319860f9c44e88951212495426c82a3199203c411b4257880249942ed85d500224612125c37125e508fe2bf8c54844b1a14b78421d8a925dec9a585651779084e58c814f175d083e04885432ced07c69328011205907a622190e911aa626c9c08f3c837f00140468790833f02340cf85072242024c7a284430122407c01985dd04a221143fe911b311a11648898de30a76150465d94c51991067e80f844301263d14890819f223e00ccaab883f0fce06c40df93e50a0e62320dfc619012106c62e891c51a5d067e0498f4508b2444c02c912108861e44010901f0bba446c7a28307217904d60028003011a04d428381f3116a448a09ad1210a0e07ca002c0030a0e067c002849d184e1692002c0050a0e04d40d881bf223a3e5c3b9950f224106fe0f987772a1e3e920d8c135000a067c28380bf037606c43bb917721d6140c39a89b48363141c0498503036104d6002819f0a0e448c8c181f32a1e09c47d584b703aa45ac05081bb1a8a4102002c507009a06fc2f6950f082e140c24e84b7026a448c8c18fab22ea45ac0ea854b0af623d447e84f110120014c2c4135837e01342f68417096e1274281950f033e04d488d90e922ee3e8c8b79163062207542a5857b11ea23ec457894704e6168cb944135837e01342f68417096e1274281950f033e04d4283820f068607c4049911d2232445413381e90a960f8c6ca41f184260c4437d893f128e250446988fb0fce07c47bd8fa71f4a3e7c7d085d31d56152c36984eb0a6215d20f8c3110df62524423894711f65fbc0f84213a17a43ac87690e71f1243842e986d303aa152c37b89430af5083e0df804d0bda105c25b849d0a06543c0cf85072d0206c410781bb0399083e18887350df6251c4a488fb108e07c46c197ef1e2d07c681b903b206a48f42e541bf833e141c3c881bf012642f488d91230e6a07c40f4c2671b3d06fe283819f0b4a141c0df9183033e43c48be87912d023d8c0c981e9041306ec62d41e98a0e01bc0b38fab03aa2c2a0dfc507033e07a48bd82092d02140c0df42098bb2141c1a18207207107a6283819f0f2208240f481f192d607c20f4c507068643b48bf8d9f06220c1437d850302ce24fc8b98ba11852234c369853909d615a40f442098e620242103c31b2ea907a68c3903d1cca46120cfc0ab033e141c10393bd03d1081e9de911a83e75c1c3d141f19992326c29f8b2683d345f481c917b03d245da0cfc96b012204d4283988d24d2) (q (ReplayFast.packedGroup 6 0x24c437d87731f49033e06b8f6b1f46011c7d58f7311fe13bc7d08845103624e40ab812f1f061bb40948843110202ac7c4873506f20cdc19a82f0808f3dcc06b8f6b008e3dcc06b8f6b06323e5a023c0cf008d035e7cd85071f5604d47cd8005011a3ea42ec8f971ee60c6c127884312625ca42818fa0819f033c7cd40479f36606406b80df1e2e3e8c0c88f89015600840688fa91f4e3ddc7ce97170896582441e853b0fc6011a06fc0d7031e3e8a06bd4f90bae01460088fa6808f3e9c7cd80471f4623747c480d11f3a17e4225842700a20252068d3d32fd5033e09885011f4102f60649404815f0f4c19c40a5973e3d4c2258f5e806704e4490400d801a0b1433f808d0d02029405780330d8e135c14a82c325e22eb464693f702d900ce04686810cf602ac90f8032815f0294340808d001a0b1405586c709ae0a54ac88f4b2ff2091400282710ef60a6a052c08d26f9003604686730cf602ac10d82c3059643a42ab911b189e246c00640a38e6e45fa02fc08d00a7543c02980ab065e07b45518ba480a7014c05582fc80a7141c05582fe805b05bc0b8800e80131dd40614001858a0004318800900ea00b415c82c100020b14087805f0006122c0298fa7207a45fc25695ef03aa0ed2029c48b000611540718c7b18661f3c0298f73207663141ed405380061154b2894d32d6a014c4b8865510bd020e22b903880bf0004016840100be00140558083001201d40168001000a64141628aa31799020e8bf91850272028a02fc009005a0004200800500ea641455180ae80af1004002803391d62c5a016c03300ae00b2019c0e5001201d4000810f0066017c88f95fd0bae444cbfa905d04ce534a02fd5a700064f4488d403380ba0394070800900020b14160811d02460a3c14a80e30066555c2eb88431262017cbbe92f11b921d6c1d5405f88aa187422b8003000a53248be917b09321e32019c2c501c60b0415c80e100662e8c5d58af30d2a089c0e589aa80670b140718295051e0b0415c800900660394000805f0d1a1a5434798d1186208f41d783b9185e093456e883d32c646e413c908a80bf0b14071802d2cb20b0402f8c8500020b0401682c501c60a540918631230a19849d88c8a80bf0b14071802d2cb20b041de82211356024457f94150a3500b607280e100020b145d78b1905720b041478c3501c6323463e86950f9e00b4bb483bd077232a462692b52e8a0b2463099651b6e473c048402d81ca03845d7800904a63baa004c00901ca020a004c02d00120004002810f017a3c9478b805f1e6265540e78f4480bf002416280bd01c63c5c00080051e4a0ae4160802d0006043c7af8d15002218b42f486592d2e3cd47b18f530be65fec02f98d11e6200dc2f080a5293234ecaf79785039e3bac63f40bd805a002400080050006043c05b808301a202ac14884b7017a035c0678fa721da422c1899512819f00040048003000a00b40688083015612dc05b810f052202f406b97f1019e502206bcf73207640d480684cd206e140418b903903222012067c009016e00b40008005000603441488083096e02acbf8883d108a22bc40380cf1f4a3e7c7bf95250a963e8428096270121034605b8009005a0004002810f01a23ea481f91851fca65540e8918081a302dc004802d0002001408780a301a23e9406f903a81a300040048005005a02dc05180d703820b0498480d12019035e0008009000a00b405b80a3021e035c7b580df9546655206bc0010012001401680b701460b140718001000a5fc4a048845100e043c8c782c126123e24068c5352e91028e0878fa7207a45fcb798fe2810700b400082c516320ae41608c3501c631f434a82272e6e36dc4d5402d801200040028003093a00b4bf880832a3263c4a8b85cf0bde032c45c8251108620fc49887e701a2035c8bf9581180a460c05188da81af12c47d38fab12721cc456b40d18002000c24e98f102724602065cf73207e12c481d40b5afda40c2051c6fb0cc2575a041c1391eb900b6004800300021274002950f23b25324ad385cf02423c940e28f311eb63d8c7af831f04a21cc4421893101f50026004802d0242100425180012ba64c2416082b9093a100404180a3052250bc76380b503d242f42af80e8816b02dc05a974912ae570cafd9526816b127416282cf282a5d24b90976481471004c199771051619f441f87e7080202dcc1d8ead2321020e03292450c1a554a026c2a9207100b6004802d016e000498485a4805b00240009309058202dc200802d008a025405c8067279a570c17b870d25e233ca016c121016e043cb4e88c91ee640f47db81cf01a2202445691fa8013002401680e5009a000416280111b6e3d7a026c585052a00b6798810f1e2e00b405582911e7a3cdc7a2830d013e02d4065402d8012004478b8f3108023d8435493e880133cc47b1800906363d12004c009080200b491894e91e6100b60048f171e62178c08780ab052206ec79b8f45013e02d4a804009852a3cc47b08f631e8a01048fe8845115611c47ae40018012022c2218f310002390c0014001811600240268f5f08d25fd479a85fb1e623d142218f5b000214047b1831b092500060458009000203947ad804d08d20a3c79b8f311e8a0174091811d005a3d840708f590f6e3ce468689f3086616747ae810116e5) (ReplayFast.packedGroup 6 0xb14357811b2fda033c0ad411b8c2e00cc16280031c86043e02184432f1e570a07dc67d108224a4b5a852d2c65032e900852d2109020e1478033004a003430b80a30d5e014401d956b108220fc49487e71326020c31085a90be619a424e80cb01f603947ab40fb8cde1a84acc84dd09bd032e012803300a2003430b80a32ad61abc41f87e70076221c0728f34810700cc02880df001a185c05180252ad620fc3f388431122211440d803b0d5e110c00280831a820e2413380a52b32032c22b8f251e6a0c640e785fb0c3e150c0aa40cb8932657c1e3877922ed029605296a4810700cc357800d01460094028956b108224a44c9803b0882458a019c03300763cc4041800d0576028c35780fb123a24a4b2d8033001a009435780cb0cd503ee72a888720624fb47fa40d18a0e000a019c617006603ec068852481f703ec00197ed01063cc207dc4430c2e1004acb83912c1500ce0198f31058640e408d801f201900ce81c80331f6e01d40e2818f001a028c35780fb1fea56645c590308067009430b828f1ffa18f4161800d057602fc05182c50d5e00cc20098eb026a322c81c8ac31886199ca5a811b124e61ac2684033804a0a3c7fe863d0d5e000c01a86710d4d0096006903f0bae0034357917b0066014415d803b00723d8422b9409089e009441f40338066043c048800d0c2e45ec601805d0e624624261800d000646049a98f6122f60b1428385011fca0cf40c78de0806700348bd810f0006185c7448c0300ba5fb410680910e6246249a9918116d2140420684c30065046e39b8090821f01042eb800d0d5e45ec228810f20de5154443410f81be100430b810f057605f2087c00d0d5e3d84acc90ab22b103ee22b818f2521039602886af0f2e20fc3f385dd0c4216a44a688450ffa037c0808135007203ec072810f2ce202140648e2c821f1abc72a88870576063c8a993ed20d10436357803b01be040402882bb026a03ec07280910f7e1e5c41e884906c63d7c08691570faa4fb44a6906d0b5218e431b8a7728d6063c250410d9dca1e5c42287fd107a1f8c02c8a730f7225342d486390c6e109c38c847a820301443cb883f0fce2104494803903621f5433540fb80a21e5c41f87e70bba00ec15d86af1e4a3f8c22788871fae4fb47dd40e58632046c0288797107e1f9c2ee82bb0d5e03949f6911f110e4172072c03b0d5e444c88f844f1e89037e01d805101be03940088f63133e00349f4918881cb100401d82bb00a21aa400686af01ca178c00686af2ad64fa441f9185289a4562072c5e3083255ac9f4883f230a0096c35802481bf100401d800d00a2390c06f84af3139037ea74831b001a01441f8912081af06eca74403b858a37d401d96810022035c0359380816729a40598dca81af035c01d96810006004400680e501be43c4bb8992f2179037e06f87350121039606b803b2d02000c00690e901be0c548c8938a81bf035c01d968100060044006983d2d69035e01d96810006003400886af00a240fc8209833180e229c49491f7203d00ee0d7803a81a340e4026844b0169033e2f9935d148d028e2eb817680770b146fa803b001a3fb401d800d0272024405188b880770aec028800d0d5e033c01d80d12d6a40fc35385a91d5d0346b5a903c819f00343578003019e40f48c28797108224a48bf967f0125033e06785d700725024420883f12521f9c44386210b5217cc334935d20dd033e81f85d1019e249c3f38e550169033e81f965b0cd502de0de8af280a302dc7d580510c2e04047d140b7811600347d486af008e10043e48f731f2e0c6c004d1fd0012210c2d687de8117035c7d580e5008e3dcc200808b016e3c5c06880cf1b063e7442293ed0ffa3dec7fd84430c625892068c0d101ae3eac07280471ee610043e48f8901563ea47cb91fd0eea210c4208891125237e47cf800101560b1c1ee83c30712556c14b40d19ee6035c0688faa816f035c7d58f7301a202dc04b8f73283a011a05bcfa31ee6011c05b952d1f4d035e7cb8f73008e03eca7480d7061a3e2401080df261103ee023840101f625c206fc00101ae011c2008fa308c2019c06f40fb81ae12740898fa701ca011c7b985e308021f240558f8904a220fc3f38fa30e6e3ab47b68f7b27da3e72072c0471ee63e8c0728f9d088a53dc45688470bc610043e4825081cb035c7d18f73008e03ec0728f891ee6011c303811308ba127499093c11f55039606b80e5003d04060238f7301f7162c7d340e581ae019c7d182bd01bf3dcc02392af1f2e3dac18c93ff088611443188fa681af037c7d140cf889228e2045cfa3019e3eac06b8f890116037e78b8f7327a2011a045c04700423e9c22884011ee64c247cb808b18422f0c7b540d783263c5c0c88f6b019e3eac02384010f92004451a8fa7137e3dea067c0470802035c7c4819103263dac78b8f730f920c5451a8f7b137e033c9ff40d7808e035c78b94ff115a211c06f8f7281c3000456f40df808e00d40558fa923fa3e5a06bc04726123e5c22189eb1ee5034618d8f96819f110c9c08fa6808f3e6c7d180d71ed6011c7d58f730bc223fc41f87e7019e06440c78f891e2e5a040688fa710663e72067cf731f46035c7b580471f563e6c06787311f4e5a0498d8f170d9e1ed2067c0cf1f52035c7b580471f563dcc47f89391086))) (q (ReplayFast.packedGroup 6 0xe629a8039207a422c7af906d013e01e40fb403b811a00340718655007500d6883808d001a038c32a8035007731ec6478ab304561a4cba4973a806b0a64111808d006a1aa4883808d001a038c0558401280200140f68aa31a9a2eac5d8891b0f9e03e457984a7174d00d6354840128020014bc8975b036629b2019c40d000500ae236851c804b12fc26480b10a263f042848b2f005610bc8f440218002025a00fd995217900260128009006600f416182bb002229a400f803503da008201ac0bf00de0102010c025002200245348033058a0144567800d052e007c012803b0bd25a040088009058600f4199805b26362fe41ce81471a9a4d9c5f6401f804a00440048a69057600cc161803d006a02fc0208335003e00847178d4c804300cc24e8035003e0aac001989f13323d1200fc021223a502c0128011001200cc01e82c3057629a401a80bf00820cd47178025002200240068033007a0b0c15d8a69006a02fc0208335003e0d8c01082c530fa2d0c0358c8b024e0c92020c2c51856312462d8aab01ee08ac3e283b126e231549a284f6807b0b0c01284e1087e00cc010800d058a0044bda953f012231ec5d68ab3200231ba019c00d01861e4401280330082030c0048049001a01bc14b931b06660aec161805b17f241d4b0c809106c60b1401e8cb11586322c621869b0f96061201ec0c3001a00f2024c2c3057601041b18033018600245348025001a5a0401082c50d5e31345558c2b18922d0c62a88192816316c27b83250f8a407c89081850d2e273a020c0330077030c0129681001223ac5348335161d00ce00188c9001a40fc0128011000600243579041203e1dd405940098066014401d8039008200940088021001a1abc88e903b230200248c14035801a000c06f9832806700cc00180490042009400686af207646048bb867d108224a43b39165016200d4b5a81fb088a3d746bc9154806b012400682c5093a03bc034858680670084012800d00ba1004b408005026a45dc9a9844308b201c481d91811eba332404891550bba15046b34021804a003402e81390066000c0108005026a01c46d34021804a0084008809b0066000c012800d007a1e440378208804300cc001809b004a00340108a69007a1e440378c5a8067009400880330272009400686af004206bc01e88c9207e3cc401a908e806700cc09c80d681870044012403382720034357903f2cb600cc059d723211d00ce04d828f0136012409c86af001a40fc80f967f125a22ac20080251ffa004431e9041006619946bc95c8813704e4028803b007201040068025002200f4357809b20823cfc8c44039807200bc798409b808200340128011007a1abc059809b1012201c497884513a6093481f40b380a2003435781d5247a40bc890409b8082003414b82bb00a2548c069809b01860e24065901f02be02ca065c041004a004400686af13f609544218f3f11220f1c89040c3801a1abc6a0828d206a45a431a80c28167014400686af108624acbf791f7207d01060068297004a004405981ba8067003481f85db080208647984025801a0094019903d052e447c02082f7061a0c6418090ed1fc642c4041c04900d2523a020c025006600348c2908b0c7a40f43578e79027245fa019c00d004a461481e85dd0d5e0a3c028803b01be447c01c8f5f04a2211440d80330886043408090ed026a0c347f181cf031a054468b4033801a0aec0129185207a177414780df00a200e41288841125200cc8b3955b0712210c448911f000a3f8c18c81cf078e1de48bf403d83e60412019c00d004a4614357846d0f624802012c2bb007a01440128041096200ec7ae803308ae00f4020800d117100ce019803d0c2e03940124041806600f4028800d0146020cab5883f0fce2104494803b004a1abc4a691f90b523cdc3108457210d00f60418033004a1abc01e8041093a032c0678fbd1e1e3c92067c0cb008203b424e86170586020c01980250d5e033c20080fa819f00cc0128617001a1abc0018005026a63ac067819e81970104076849d0586032c0198617058a0454200810f2d69045601980250c2e00343578003026a63ac04980cf977a121c79f40cb808203b424e803d0c2e0b0c0068083006600943578fbd1f9e18f473c82f731d613da020c03d0c2e0b0c006808318060104155948301963f3cc759969022a3f82065c1e303c20e82020c083007a010430b800d0066009405186af0236033c200867d01f620fc25587e7110e032c83540cf801a63ac067411b8066003405186af038a3c94128844f107e3f5c3f39599110e3eea067c0030a0e04d4654809102723012020c0330886033c02080050389033e2218033004a1abc0678003000a046a067c033004a185c00686af080203ec22a8584807b185c067803d0d5200f40018e430065032e9f68410807b033c00680a3006600f4128883f0fce2104494814b0586020c01286af0196127408d88871ad6047482e93ed222504760068617014600cc01e8251107e1f9c35780250296033c04182c3108224a4065849d0236221c09c98eb023a11a4acc906a823b0b0c162974901d22694978411b8c2e110ca64826714d200247b1845722f9032e30b800d31d600cc01280a318060b1435780cb0a5a07fc25c8fdb20fd033e00680a3006600f4128883f0fce) (q (ReplayFast.packedGroup 6 0x1a4a47813a8213042415380ed052d073600495a3021106fe0018f3d037e5a0487685d1039a43c487581d51f92403404981d306323a0421e41d5ad025b9c0e6d0ed0ba24034874873121d61dcc10390bc837f3cf402390ee8303326c5d68ec918f5033620c86fc814f1a5407b83d3045a583c0318db3308a0034480890d00ee01ec92a92790fe218f404f802d014e03348e9402d88520bec733802d10a1033607b81a703460dfa017c63d013e00bc04287e50fee1fec8dc890f0b12085406641439dde583c3cf8740827f03e4583413b99c205da099c79f135504b61b88b428243203c2cb411da4ee037a01dc569007502f610f80bc82270ddc27d40d99222047204cc08d2c01021e004810880db0814036405380a6213202fc2f70025014e043800a80731e149eb4037893a260a01ac0370259002e0058012801b151c442400b811a002c01a800d052a1a1c9af8038806b008400682950c6200d200cc29500bd00560c08b20802702349bd81330032021c00586890156006404680870bd6004c38882b71142005200cc0190d1250040054019801a02342f587110c521b7c009802105220e9400c86a901b1006628380528027004c08980ab011a00569de836921d1004e089801305e21b9c2db85bf05da07bc05580d5010e0a441fc820b0a560732009c015011a004c24e97b3003217aca774019802612740a18023022607bc0068019285e0264a8d4087847206fa00cc015011a004c24e97b3004200644f28d770d5100660558013093a002c934808d02260054bd98365052a4332009c13b015604fc0468021003a044c0f781f7010e048400c8271099623ac260843b00262c5c34481d5014a25ac6f041f78276044c0f782490a15006609d80ab011a008408981ef024209c4475850d0dc62c6c0bc801882430234010812103ee1aa2090c13b015602340108113024107de046937a8243364c58b90e90a9a3f22089c08d26f6044c09986e328da091c2de8120837f02ac3ee92408227044c05595fb03ee06fc3ee81cc83ef02acafd81130472073662790e9041e40920dfd1c90225052600681030031044e9bd8113026702ac0a44113801617ac34495648207099408440f180ce6012031c5c12f4d017e01c803480170034005829505220b3c08180ab039a1692005c295001a023402f800b020602ac0dd8063022635dc4f2913109a5018e08180ab0b49017e02f82710bda040c00680ab0caa023417c81f710c2487c4758149168a2cfc5a080f10c2e018a02fc103080206fc2868401037e0a44055805f01220d0c09983351449040e2f58011011a07fc51e829503f6487c2808aa31516040a0fdc1ff002207ec028420d80a25d9488d830322ed07ee00584f92b8607ec26941ff801a17ac14a997903fe002c17b96df13062ebca748209a47a40ea0ffc00d32f217aca8d8295011a487c13896df15462a2ccbb40d981b2627a0fdc4ad318507de05581ba83e71efc38c853b07ea2cb20f8c0112d02144a041cdcb010629a20f4c3d301ee0a4a0eac1d503d2404c187902283d30c6418990c283ab3ee44e48fc8835f33fc0d7405d90ce11e4218402580ba0092000c00107b1049e000812683a301745af4073800201ca0c0c0010301073e0008490833b00040ce41cd8002265a0e2c05d0ce9070600097bc837b00043c541b980ba35420d8c00117a906be02e8614833f00041b3419180022d2a0c6c05d0f1d06160008a1682fb00046b0417780ba623a0b6c00110dd057e000896482b7000461041578002191a0aac0012c2505460008ada828f0004bad4145800214da0a0c001222104a600092fe824701747f7401980ba0062090c05d14ad047e02e8a52823b00040ff411b80ba28da08ac0012a69043e000962c821b0174a2340ef800203ba084c001058d0416000823a820300044be40fb800225e2078c001150d03960008ab881bf000455440d780022ad2069c0011555033e0008aac8197000454c40c380022ac2059c001155d026e0008ab2812f000455e408f80022a12045c001158501e60008aba80e30874661934b197901be579823521ed01ae004863080b70dcc04840578b865732024c0f103fa1afa020d135275100f606480508077088452f851d077a12a476140398002023401c8097001a0b1c9f680a5007900e6148808d00020adc15682af0072025c01d4039801a038c15782ad056e0a4404680ab00025eec02380390116010405280568083000cae1816d18f6323c0208c8c808f0004046809680831f3cc4c403ba90200e404680ab00ba184c3fa896312d200ec2f583350696059c6a6403b801a546c0844039811a02ac34386790072086c26f4039811a003432a97bb00725ffc97f40398d120034071808d0caa0bdc01c8c7b191e2acc5188a1504561a4c4b692c12e7500e624e800d2b86564429281b9008e047c0ea82b31a8900d600080ab052200340718035058e216401e803915521a5401d4039815600f442c800d011600e461e8b2101ee0034071869514fa024201cc00d01c608b402086950071010600680e32e1e023a01ec0ab10b2023400680e30caa30cc5598c950d2a08b49de9312807700340718655157a1f3435d893b121226cc5424035801a000414880e30caa0adc8838035007600f45588ab7157a1a4cb01808e807b0a64006808b01c6) (ReplayFast.packedGroup 6 0x275c5878b31014d028e1e997a7308a24144808405129e46aa04ac2b705cd020e7a7871b07a24ba44818945120a253c43c882112021f342a0836f2c2a52542c983e52c0a1b54097807b0c36510c428884f103624c443681590dfe0b6c202989680ff198432b80670f9a20ec41c87ff0fde01fca3c8a4b01e611f203fd2e9120e468c48088c7045a031472e95732af637cc92840678c321a4478340658192105202fc75900a501463ac93db1699013e3bb8738809b06d40f685590a06131a023c3472c2a2fac2fd8240803f3cf400f8020808b079c28e4043a8322ce429d81251a5100de34a89c4803f01d40df900d088653dc4568847006e007c7e44037a1d201d40df808d0886011402185db146a0254033804d006e3fcc8058403114622a445387e3126223e4494930d008e403c282901911de401a026c045012a010c03a81bf011a110ca7b88a911f2013417b804700fe12bcb58404d888601d49ff81be808f011404a806721d20bdc5df81c301722bbc17f82850bfe1c8c2be858f31fd010e8748075037e0234221901729ee228c3f18043008a28d404a850520b2019c87a930d21bd010e2218075037e023480b94f7115a211c88297c3008a0254863807f2fde3e4201bc671037d006651e93db19fe3efc3eb8233059a08440f54005801603540059401000a004c055800b10b216749a2859b04061e9400c8331052a0a441d48ae3009e0b8401081490206083495c8ce907690066005859b0f4e16741029345000a017c00980ab10b200442f58291052a122c001803700320cac282835d0a560794104938b0d5203c4ae1401980a22a8ca748042800b004c0558401008e001419a80110031010e0fa809f1ff90076032801d010607c48148020803b40e404181f100420074155804308c24d14c4985010a5258a2021d039010607c481e804d0e6e403415580670086046c0c24083803a034401084010146020c23040a380220072041c45d02b50136026861700ca1184010406580ce5292026c01d052a40fc05190392076013481a8501206e02d440e8919094a11fa026d039052a028c00e85ef097202c437c844308b6140481880d9206e12542fc881d0a2e132cc0d8918803b00740f8903d2082013400190390e620a5481f85d30042116c81881911039013600e81f108020134032801d208207c481e87312071019600e8fb720824b644548931008e40fc53486fb0eea407a00ed4a50106100408f80bb206e40e482085df003a019403381351fea40c408a930d093a51f208fc44301e2572205dc13d026a410404185df08025bb40cf900d01560aac193903f097e1274801901f023e02ec03389472b9254e20cfd03b05ee40e4041840120821cd40cf81bd300a206403395c919361ddc80f419fa076110c046903f0ce21dcc6ea9866826b078c0f08bdf0371020e8208003026a001414a968108b62e5c81c903d20621cc440e891f12621bec17b80830375064648f8931012629a43c6405585061a92017c7cd30c2241c49b91a31202220c92a890d0352159411683d30d2a287407b81e910fe49e44c0919f29c23bcc02a85fb013e03142e8802d005d05f611383e71132208475f926a82f30ddc29d817512a6528c77f882280574d946558087267647040158cbc821314d4071400980120422081c009020505de004823e80e7002403940e38012038a01bc009006d05ae004883682d300240b4413b8012064209bc0090a1d04a6004839a824700245164105801204a2077c009329103760048bd0815b0024682406d80122d02034c0091a5901860048d3880bb0024692404b801234c2011c775223d006e2ce8dd90b35001e003804b0086500400d80090c621aa49de98f68037001c02594010016006c3848d550be1006e00480070096010c172400780120184a00800b0f2233fc9ed978b0e121c0c008801b070e0e0c15b87d72dba41241f4818d000e06bc0348023027634340cf84d502f1008e0bb963101ba008c21688c2800f0e0c1c383e9056e0044147800b000e4fb4036826928a6336cc6793df00ba141c282902d1e96119c5b48acb16ed01760778813004700245b49607039e5e7c7b2401b8012039ca00800b0f225e2c14780bf00ba006c01180ad01620374670841d2632475417e8c590dc2038c6268ba501a6311c62a8a1d31f62b1c615405d80c2039ca00800b0f220044bc593db051e03bc24e8123026e05ac435805d020a514c9ea80a51b4504169f698250aaa0adc0828d0c80bb0184a00800b27b65e2c3c880e701de0a3c24e8123026e05ac3b48443081a017462796dd2d81017602e8fc91ab205f418c8ff72012405c31e81fe82fb288c0e98ba482d7127496182fd06d23cf47e481cf174a07042068a2303a6356209bc5070a0a523c0b593cd026e3ebc1ae826b240a0adc24f412380161e44378978b27b633fc519809102ae21ac1b48f3d02fa633c10382fd026e048c8744207839e31540e8948718a105f600480e3003a4f348c982fd1f922c3c61589d713b2034c62a818f014d0186a00800b0f220044a52956100ce018400487910e121c0c67f81af0fae05f20ffc5db23e6102a0fdc0093292198428d8ba083ef2edc5a18baa83df4ef404881272f560d0404b40e981d232320eac13903aa0554064828683ab030c5a180968277337c1bd8cdc80d3)))) (q (q (ReplayFast.packedGroup 6 0x19847f84057962a00c45d580570b1e02440008c8b010a150407180c325d22414470800b019a31f404986612c2232042159160800302442a080311756038c06192e91202231c11682e30002050a049c41918fa02140a580311756038c06192e9120e24dc48188c5191619848ff8c310f2611b425a80bf03d902160188bab01c6030c9748901118e08b404887c718fe1a4c075846d00ae31f423780871906568cbbb8c6d191610243a58661171256ca02bc14b004d00c600681c300ae353426d808501c6030c9748907234600c405e8c7e8063015c63681a701c6030c9748903249a33440a58a1d1862070c0aa80311906003426d8d4d118a241447091c108da1234259840101260334bd294812f3a10646004093821603347f39803222e3554112403180ae00340e184db1a9a00c4042d99718f900c64ef80e3019a110c06189e3005e30c402b8c6d25d22404476936308da59240d389072346240c926890511c202443e380bd04de0194668847318fe00c407a81310f261f94033c419085663ca02bc0e301864ba448389372346240c926890511c2033422180910f8e277c4f180d113763b1c6188c8300ce06a402b8c7d017a09bc0328cd118fe00c407a80f306ea02146cd8bdb08da138c09887930fca3ebc20c98f2810b00c43a687510646186c2d888390ff2003c0a6808480af038c061809101a2019c7638c8325d2241c49b89df13c6127402b879d0e921d343a8832310ee62b202bc0e30186024406880671d8e320c4f189df137630c49748907126e468c4828879045a033422187c71b362f6c23684e3238231fc07c86932b421574a54925108ee11d420c80590c360314274841f0fee3204b0e8de31c6a0d1c62e400d81c6030c0668087001a31b413f81cd1906015c9748903249a024c5d5956f017e06c2049c0e30186015c0068c6d039a320c043822d01224fc4b758c8b0e8a525c0208c7d1a32000a02bc00d18da073464180870aca158c5d593f11915003607180910f8e030c0068bab034e4bec63e80570ae20144645405781c602443e380c3001a2eac0d383cf010e163c005822d019a110c4ef89e325d225fc9948901120e031406091a300ae49447a28c7f01265e94bce8b1c80af044417d818702564ada006c0c3045a038c069813924ea24044638903128a24f464584e1223e000604380e3018608b4066844301222c5417180e70a82015c1c2800100f607f40b78175001a3204055809481b361dc07340d398fa0334221840d1a32313c1c38d5880a3163c00580cd0186038c2b28c83081a001c0e284c718fe11b41c980512f39034613a80910186038c13f8c3100ea150458a40cd98f60244066812900d645e2066c543162902e600584c8816b32143b280c301c64e649a894bd18fe11b41c984f3320102b62158035a902021a000c1d70122030c01a83630f9a21c4093807700f6277c4f182290b1e0e140068001028603cc63f975719021c649fa97c102624e8201ac0c306c61f340eb803510e102ae34a8693015630c201ac18f2f4e24144a78901022201dc11683850122052c4ef89e306c60e1c17b803505f61e841e791ab18da1bc4b0d40959902044463d809501420e4c055d7a518fd025664089df18f60b44267975718fd01d656297a6808f063c023406d962e323c07f809a80d3059c0014061865e0bf4001405d8702000a025c317066a000a021c75b1ded0096a328903128a493448088830ae21d2c1db882926aa0fec9458a45000500760da84f318360432009c1070372058a008c373135100160718c2f0c6631c2001c003016a3122001c025017201740098005093a110c20696630992000c008846b27160072012c06100da59b462c80d3009602e404a805d0026001444c88210f9e02ac115814b19c206540cc859b081a01d43d3938f165e11ac231804303a20092030c06d2cda034c02580b900ba004c00287cf03fa0a7c6bf405d80961f3c06980ab07ba0254a0084f72f31004e025806d0156034c62c8013175e1b0402e4013913a0184036966d18b2226c49b88cf01a6012c05c83dd1d92004c68e813b2af6157403a80cc8027025405c806d0096034c0308ec92cda316444c894f112a004c3e783cd147e347cb6389530e32476c202917a80c30254a008c5a80bb01b4b368c5900961f3c06980ab0172110c04a80bb01a1012e03680ab01a60254a00806101ba0ef40788899113a0364470882f00ba15cca659147034206a4056804b0eca04942ad806909c6528c62c40f1812a500403080ab01ba0ef43e2979901a5036605c809501560374a00806100da034c115889911c203640258c590b36167409287a5040601a4b30855a81b3225c4a2889d112620bc1de87c50ad606a4a31934703ba19540f3406d80da316206ac72f015103465e58a3f179101b604a9401168a01b405c80130f9602ac069822b15ea259c7648b19081a4e3c25f8b3908da120c28e8b3c817708ac1f38899129e2384410853b02ea4d5c8ed81132946208c02c807b0c32109440b91e6817331640698c4b16e22c3a05ad269012902c62a190e881574d1404ac09501a500960088024812b025404380b10156316a058c0b10fae3164071809518aa27644eb8b0f2b9a150440780a7188e05dc3f9876b18a502c604a8c2a815702546158c55045a038c34a8a7f13b2) (q (ReplayFast.packedGroup 6 0x4458c813916860d8c0098957189e2bcc1de83af00b62c9a008c043000200a45908011164e036c9b28d1915e500460488043000200a4590808f01c601cc001838707720044073975e80870004071808f00522c8400596ff272e04e458c9629015a010c58d4029a4d2038ca008b270f82023c000822b009a023401480572f324d145798069163e0114c76406981c6500459387c1011e50649c78b1a80530004a008b27011e038c58c80291d9243dc0438af3212a5baa02bc00128022c9c1de806e809b009c58b4029811e08ac59380e302d62c6409c8196803349a4005844300822c84014898f1316038c047800700be2c7c0178af301fa16bc58c8019246d00a60719269164201340208695164e29fc58c808f131e262c014805715e65194012880f1625015e0718b21009a010434a8b2714fe346458c4029964e038c59087cd009a002c03482331fa603b402b93c503d62c7c6f08aa708da00a2034cb2701c6023c59087cd009a263c4c58af3330215c4090401b8a3a11b400d40678ada0d4a026c22d0452023a021d32b30a2227405f88cf26f24d82018c56b00610106043804124d230f2020c08701be08b407189d113aa01345d1809100ce000c0218c430dea15c401295ed2c5e0efc17593ab185e19740208c3518761d1c99c807f01d630da021cb0d009a2e8c07187cd00be30ecc308903249a15940338003012225dc6b7811d008630ba033c58f0016019cbc58c4280cf0bdc048804d1746037c11680e30ae200946178a67185a020c586404d961a08cc2c7800b01221504ae68905129e0134001805d079630b40338c43000e03f42d791911869019e001809101be08b407196691d7230e43cf95e514fe516461a404d81be038c5868091045a059c5498d19067e310c61a8c2d14fe19841bd879d09ca573a011cc9b01c605a498780230e7100fe07189ed01ae029c61a4027802a110c035804d004e038c29a809100ce00fc034808f028202c2034c015009a009c221806b01c614d40488067007e0004a008b71164e43b400980b7077a447a01fc0010122038c29a9401088601ac1b1806916e208ac27e8b27007e2f043788773311101a6071808f0a862faa033c0e30f8e500415b8859223e60441b18067011e022c06780df0a861c6c34a84a10ede1ad2033c0e30f8e01f45938b0d16220f4cbcd86950e3624d4223894f0ed9009e221806b0212110c013404d888600840358067009a02440848bc6809b110c00a802100ce013479e83871e8a000ca008b27077e29e45794067809a000c00a940101c614d40488067000201a40478b2704561bd401f40698a8601f439f808a80cf49a400a404d802a0d8c42c8c4e802b110c035810900420054b908f64802b013402580910212110c07182b702ae4ef400a807d012e0ff406f404d8886012c048810900c22bfc0f7844300990186000853d01124efcb7f8363189e255c05b83bd075e366402dc2b1162500fe099803e80ab0adc621404b8096042422182b7009a038c9de801500fa025c06f8695074d0136035802680970424221806b002600840f78f5e8027012c009806b06c603bc4ab9749006614d402695fb06be1e9c9728d86809b004c03580212e92029475d804b0002016c001836312ae00cc39594d5268a002c026404b8002016c03440138002016c001816706c6255c019808700c20c84009805500961c3c5944061810e059c019808d009a0d5c030404d84c60d7416f81b9284d007600e8001133a243444f87d10b1e155cafd836302d90076000806712ae2d0c033858f027261bc00e804c80cf57eca29914f086606e43c14051815a0142026c0910a820132028cfaf09e600040488541011e2c6c07c804d28a610646c08737249501362c78001070a255c0738de1168500d60718035011e150429f80e0806b00045c7803506c63fac44c88211686163c00587d1045e0084026816524d602fc0fe96df06fa478c0f6814b0a06065405c8f1516310136000836300ce051468c8386806b00040268051006a019e09c8b42806b163c0058021009a014401a80e7032605ac58b813908ae4c3a01ac0e71e7a00d47b0816711d607ea028cb190a7e3232026c00101ce00842c78d190006007401a866d25ea04b406d40358006039c0008f3d1e8a0dc406d401d803a06d410293b4806705ec0bf81b92dc900c63a493a52516138c37898b2804f00847af400d8d2646ba000c001190a4d140008c852802322c07180910f8e030c5d5821f001a31f40aa8661036e27dc636827f2b46320c3a4940d027e13dc63f91c1117e0b74308400d819a12740068443004e5ad481d402780660332006c001190a500464580cd0886024409c8c7d162a00345d5856b190610340928c810a7663da006c001268a3212000c58f001a000409c8c7d004e322c2b885631756320c68c80b52c7d009e000813918fa163c00580510f222eac06c8026800300c40008b148063038c06192e9120a23840668091006211b40758c7f162a019c01a40319916013464180e301864ba448389371202231c0188c7d08de47fc63f91c1186100c60188bab0b1e002c066805781da4d82026cc8b00622eac2c7800b00ae021463e80ed0099021664580311756038c06192e9120e24dc00691ff1862568c0b3963e80af015c0188bab01c6163c005802718fa) (ReplayFast.packedGroup 6 0x3dc34a83d30f820edc00b81191016203492a888308120bec4a282a502e2008a00ac0f707a6280408780e3003e31ccc5880170232202c00a82fa802f0edc07b869507a61f0403b802110ca22244b08017054a008e9098398804320bc100818707f5007e07b80e30d2a043c7638275002a02ba00cc0f7001227f45008011021e038c0d481a3034a069c65e8c731d8e00644329255102224cc08b811929c203140e380770fc220f43cb901e803b03dc07186950386043c0058071030632ac00a801d034e0724639811710163b1c92a8018803b03dc1e9938d03ce058200ac17302ea0054632401b856e000200ad4371969004e22180e3004a015ca328907126e468c48092550ae21f0434a8037233e260407b927929c20a942e885fb2a06215c42587e71cce188c1b7871b0a82028a002c0110012043c00080e3002a328c06b89ed13e2519401282b70026001200ac0e30f82198400080090022043c00a80e3012e0adc9148040802b617c02b400f835a0102006c00124d20044087800d0002001c00a80e3192a026c64d8bad13ce27a4a328025005231ba006c009001a012c04d400d80120044010800700d600347a2911f00fa05a2006c00900d6001c0718091277a009c64a8c9b02d2013c0114009a4d200060068001004e026a000c087001a001c008809100124d140008377044e038cb848897128a022c0a380cb001e035c09c803b127a01e4ad180b2801b00249a280e3002202440008b71000e006c006818119190036008800700020024048801b003a038cb88889d1022226447083770f9e003465481390d8203248408cb1296a35fc51f8041323a1aac29d871900910036008800700020024048801b003a038cb88889b126e227446788111132238411387cf1d920ef44f889ed0056327434993252af6494400694b930a2007c050863b0bf2016403d861b194205e40928c9e805700040488009002228fc64f80872f52044a00ec0e316e20ddc11387cf175e2ef45d681390d8219845d89219032e28fc05d991c80370244008800116e20024003801b003a2eb200dc011012200045b88009000e006c64d801d8b36167400780870f4a080ca398d4c8037002404880110002038c5b88377077a003c00e8efd191e506400d8c92803b038c0088001044e00240488b712e222274449801d0cba195c4f489e7093a233c40883770b1e1f3c1e686b1003e324c297941902fa1bcc0368c8f022203049dd401f912e251444a83cd0e9203544dc401d80020ef408282d30b3d003e24e840d2d5500260088001044e001c071800f0012007c6648097176e259c44e889b1022233c49b809116e23254206802b2af649449f0800c8013003c0058001000e038c00e8035012e1634c3e80ed00123fac44a925500320a5a004c00b06c60024c8140358022007e000808901210026004891a803b038c0008011001e1f3c00e801f02a205f403e8099318d007e00780110132008401a8097192a01f47a2401d802200041b880031a32003e00798be803309d413f92790081003e0088001044e003c0e580e3027249d4486889f2e120002007c00f000600440008227000e038c0918ca31992025c09c8ec9010e065c5db987d036625b413f83a332063194164973b1fd605cc3cf8a1e801f00440008227000e038c17b8371001e04e400c8123199216340cb4019825a0002007c001000e004407180d71952328cb9f89a92b76019c5b980e900a20072003c011280200640078003000e1514c5f800106e2038c3e7813903ee077c12580c9012d001e00f800f0006500400c8011021e0244003975f30de15040a7805f0272025c65e80c90352076441682b723464ebc0204007801e007c0018019000e066c1094007800e003ca00801f001600f47ef8ce1056e5b7401c884c807b50040058790803f1f5c00798a50466007c1c1402d807e328a00fd40100162bbc003848f0e061c249ed84e70319003e00f815d003e0244a0081370fae0064008810f0016038c01e85412b9a0cfc4808907121a468c15b80410d2a00fc00780cb019e299c0598789008601e410b80e4801f04e4071869507a6495403a80f7130261143f88243013e019403180c71cce26c403b8851137600b400781ab175100fe4f8803e807b50045db80072802025c00c803d1945007e54980012802006400880e3012262fc1bb8139009a007c029809714022edcb88807700f6032436d98fd113222740fc80f701e60ac443c882f19a2011c632405381120002026d401003262fc0088a93070a04e4000809106ee5004043808903aa63f43ad82dd12b10066ccb801880872e0cc24401980860044048838700320044001804300020dc41c39401002a151424e8bb7192a0ee42068d58808703f4008940100862edc02e8091026e000c0a7810f0016038c15b80410d2a5b743c8805318e61bc43a283b319f6108c65a8c650dae2b9a021d40100165b7407e9401002a0244008805d0a82010c1c1849d009a011402bc2b700810136a00800b19fe4f6c82487910de2038c3e68003021e053c67d82b701c6010436b8cb301ca27e44fa802e808b038c06589b1135a029a021c011012200662a0805d21d10046008804d056e0062014c2b70027203c020401180522c8404780e30002004458b9721012213f400980608023010c00080291642))) (q (ReplayFast.packedGroup 4 0x38c045805725d2240492a957d1c6e49e2009c00702720024664801100020244071808b141e284c2a080a700a90016004800d000e00440e18005002631e41e781a7002e04e400a8ca8802f001c00280090116038c6648001002e32a450e8054802f002400380051992022c07192e9121a004c63c81a7141e284c008810f0002127402a80a703d206248cf401581c6022c66487cd021e002c0388183196203e49778cbb1502478c635842901222434ae64013800e0014004808b01c633245078a13001a110c00082b70082229401798ff2b1a330a002c1c300220024087800d0886000400380e3000a004c04b819d28ca009448180b3249a0adc02083d30d2a3c149888015081a005c001872128ce0274040910c802f299c067833f01210056071865d0cae5194480810101f61f041df876f000602a453385f7019e0cfc38e94388027001407187c103860044004810f001a000400380131402006c020869501ee007400c8015197a1d2400b8c73003e648c5338c650842024200fc0e3021e28043a4801701ee1a541e989fd0f82110c7e280c1018a007c01088271266256c0ed86bd29c24a2c909818b0bee195c39786d12871008607b869507a6495447682fb24f2153c0b7863f06fd007e08780e302324c14405880d029623b44a28030802f) (q (ReplayFast.packedGroup 3 0x4c048854101c61f040af8907126e0adc071804123fe0112001c001000a00245db8013000e00440488015001e0adcc58809701c61f0402080031a32059c1bd8a6b024600cc3d393e71669000e07180410d2a31cc1e7800303e6579465a400f8466025c071810f0016003a00ac0090022001c0008013000a2edc0488233012e043c00580e3002a054c007c2b728b2003c65140158466025c07187c1021e34640b38123002a0adc96893dd0081005668c8ca30272048c0b38c6501c61f0463998b1002a1b2437883330592585443d893729c2015a00ac71b01c61f044ad84090d2a015a009c007000200240058cc90026) (ReplayFast.packedGroup 1 0xe300220034004800b021e004c00180910a82000400d80410d2a29fcb00802c8003000c0088001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39494 : (runProg 6 (evenMask 217) (s39494,get4 s39494 0) p39494).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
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
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4229 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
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
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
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
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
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
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  intro h20 h40 h76 h82 h84 h86 h88 h94 h104 h106 h108 h110 h124
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s39494 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3372,(R (R Z7216 u82 82) u94 94),(R u1 Z3 1)⟩,⟨(R u15 Z741 15),(R (R Z4239 u20 20) u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1712,(R Z5155 u124 124),Z1712,Z1712⟩,⟨(R u49 Z2610 49),Z6007,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z163,Z3585,(R Z7442 u94 94),Z163⟩,⟨(R u86 Z1052 86),(R Z4722 u124 124),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z1897,(R (R Z5262 u20 20) u84 84),Z1897,Z1897⟩,⟨(R u86 Z2795 86),(R (R Z6422 u40 40) u104 104),(R u86 Z2795 86),(R u86 Z2795 86)⟩⟩,⟨⟨(R u79 Z335 79),Z3758,(R Z7684 u110 110),(R u79 Z335 79)⟩,⟨Z1293,(R Z4913 u76 76),Z1293,Z1293⟩,⟨(R u106 Z2170 106),Z5527,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z2991 u42 42),(R Z6679 u108 108),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u79 Z556 79),Z4008,(R (R (R Z7828 u40 40) u104 104) u110 110),(R u79 Z556 79)⟩,⟨(R (R Z1443 u76 76) u124 124),(R Z5031 u76 76),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5749,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3201,Z6959,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3434,(R (R (R Z7243 u82 82) u94 94) u108 108),(R u65 Z27 65)⟩,⟨(R u15 Z761 15),Z4402,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1786,Z5186,Z1786,Z1786⟩,⟨(R Z2670 u20 20),Z6090,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R u1 Z201 1),Z3620,(R Z7586 u94 94),(R u1 Z201 1)⟩,⟨(R Z1151 u24 24),Z4762,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1930,(R (R Z5280 u20 20) u84 84),Z1930,Z1930⟩,⟨(R u127 Z2840 127),Z6490,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u88 Z391 88),Z3799,(R (R (R Z7716 u40 40) u94 94) u104 104),(R u88 Z391 88)⟩,⟨Z1310,(R (R (R Z4933 u20 20) u76 76) u84 84),Z1310,Z1310⟩,⟨Z2229,Z5554,Z2229,Z2229⟩,⟨(R u63 Z3037 63),(R Z6737 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z618,(R Z4100 u76 76),Z618,Z618⟩,⟨Z1493,(R (R Z5056 u76 76) u124 124),Z1493,Z1493⟩,⟨(R u49 Z2509 49),Z5790,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3243 63),(R (R Z7016 u40 40) u104 104),(R u63 Z3243 63),(R u63 Z3243 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3491,(R (R (R Z7277 u40 40) u82 82) u104 104),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4500,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1817,(R (R (R Z5220 u20 20) u84 84) u124 124),Z1817,Z1817⟩,⟨(R u113 Z2727 113),Z6166,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z249,Z3668,(R (R Z7638 u94 94) u108 108),Z249⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R (R Z4782 u20 20) u84 84) u124 124),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R (R Z1972 u104 104) u110 110),(R (R (R Z5305 u20 20) u84 84) u124 124),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z2886,Z6558,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z447 65),Z3843,(R (R Z7751 u40 40) u104 104),(R u65 Z447 65)⟩,⟨Z1362,(R Z4976 u76 76),Z1362,Z1362⟩,⟨Z2261,(R Z5606 u124 124),Z2261,Z2261⟩,⟨Z3096,(R Z6825 u110 110),Z3096,Z3096⟩⟩,⟨⟨Z669,Z4158,Z669,Z669⟩,⟨(R Z1521 u22 22),Z5103,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u113 Z2532 113),Z5827,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3266 63),(R (R Z7100 u40 40) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3539,(R (R Z7355 u40 40) u104 104),(R u65 Z115 65)⟩,⟨(R Z941 u20 20),Z4554,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z5238 u20 20) u84 84),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2767,(R Z6226 u82 82),Z2767,Z2767⟩⟩,⟨⟨(R u86 Z287 86),Z3719,(R (R Z7660 u40 40) u104 104),(R u86 Z287 86)⟩,⟨Z1265,Z4870,Z1265,Z1265⟩,⟨Z2029,Z5469,Z2029,Z2029⟩,⟨(R u113 Z2946 113),(R (R (R Z6638 u40 40) u104 104) u110 110),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u106 Z495 106),Z3878,(R Z7789 u108 108),(R u106 Z495 106)⟩,⟨Z1393,(R Z5011 u76 76),Z1393,Z1393⟩,⟨Z2350,(R Z5715 u124 124),Z2350,Z2350⟩,⟨(R u127 Z3164 127),(R (R Z6867 u40 40) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z702,(R (R Z4210 u20 20) u84 84),Z702,Z702⟩,⟨(R Z1628 u24 24),Z5134,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2550 49),(R Z5872 u124 124),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3317,(R (R (R Z7154 u40 40) u104 104) u110 110),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3380,(R Z7228 u82 82),(R u1 Z9 1)⟩,⟨(R u79 Z745 79),(R (R (R Z4245 u20 20) u84 84) u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1736 u42 42),Z5161,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2624 113),Z6018,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3595,(R (R (R Z7470 u40 40) u104 104) u110 110),(R Z167 u20 20)⟩,⟨(R u86 Z1059 86),(R Z4738 u76 76),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z1905,(R (R (R Z5266 u20 20) u84 84) u124 124),Z1905,Z1905⟩,⟨(R u86 Z2799 86),Z6438,(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨(R u79 Z344 79),Z3762,(R (R (R Z7690 u40 40) u94 94) u104 104),(R u79 Z344 79)⟩,⟨Z1297,(R (R Z4919 u76 76) u124 124),Z1297,Z1297⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),Z5532,(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R u106 Z3008 106),Z6706,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z574,Z4038,(R (R Z7832 u40 40) u104 104),Z574⟩,⟨Z1447,(R Z5042 u76 76),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5758,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3224 u110 110),(R (R Z6975 u40 40) u104 104),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3452,(R (R Z7247 u82 82) u94 94),(R u65 Z32 65)⟩,⟨(R u15 Z765 15),Z4426,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1791,(R Z5192 u124 124),Z1791,Z1791⟩,⟨(R Z2694 u124 124),Z6110,(R Z2694 u124 124),(R Z2694 u124 124)⟩⟩,⟨⟨(R u1 Z213 1),Z3637,(R Z7607 u108 108),(R u1 Z213 1)⟩,⟨(R u88 Z1158 88),(R (R Z4769 u20 20) u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1934,(R (R Z5284 u20 20) u84 84),Z1934,Z1934⟩,⟨(R u127 Z2850 127),(R (R (R Z6507 u40 40) u94 94) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z406,Z3813,(R (R Z7724 u94 94) u108 108),Z406⟩,⟨Z1318,(R Z4955 u76 76),Z1318,Z1318⟩,⟨(R Z2237 u108 108),Z5560,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3062 127),(R Z6752 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4110 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1497 u94 94),(R (R Z5061 u20 20) u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2514 49),(R Z5805 u124 124),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3250 127),(R (R Z7020 u40 40) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3498,(R (R Z7286 u82 82) u108 108),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4518,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1822,(R (R Z5224 u20 20) u84 84),Z1822,Z1822⟩,⟨(R u113 Z2738 113),(R (R Z6190 u82 82) u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z262,Z3682,(R Z7642 u94 94),Z262⟩,⟨Z1235,Z4817,Z1235,Z1235⟩,⟨(R (R Z1976 u104 104) u110 110),(R (R Z5309 u20 20) u84 84),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u88 Z2900 88),(R (R Z6574 u40 40) u104 104),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z455,Z3849,(R (R Z7759 u108 108) u110 110),Z455⟩,⟨Z1369,(R Z4981 u76 76),Z1369,Z1369⟩,⟨Z2295,Z5654,Z2295,Z2295⟩,⟨(R u63 Z3127 63),(R Z6837 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z680,Z4174,Z680,Z680⟩,⟨(R Z1526 u22 22),Z5107,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2536 113),(R Z5855 u124 124),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3270 63),(R (R Z7111 u40 40) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3553,(R (R (R Z7378 u40 40) u104 104) u108 108),(R u65 Z126 65)⟩,⟨Z963,Z4612,Z963,Z963⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R (R Z5245 u20 20) u84 84) u124 124),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R Z2776 u22 22),Z6283,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨Z291,Z3726,(R (R (R Z7668 u40 40) u104 104) u108 108),Z291⟩,⟨Z1274,(R Z4892 u124 124),Z1274,Z1274⟩,⟨Z2102,(R Z5497 u124 124),Z2102,Z2102⟩,⟨(R u113 Z2955 113),(R (R Z6643 u40 40) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u106 Z505 106),Z3882,(R (R Z7801 u40 40) u104 104),(R u106 Z505 106)⟩,⟨Z1398,(R Z5017 u76 76),Z1398,Z1398⟩,⟨Z2357,Z5720,Z2357,Z2357⟩,⟨Z3177,Z6889,Z3177,Z3177⟩⟩,⟨⟨(R (R Z720 u94 94) u110 110),(R (R Z4215 u20 20) u84 84),(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨(R u88 Z1649 88),Z5139,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2570 113),Z5959,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3321,(R Z7158 u108 108),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3397,(R (R Z7233 u82 82) u108 108),(R u65 Z19 65)⟩,⟨(R u79 Z750 79),(R (R Z4250 u20 20) u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u106 Z1752 106),Z5167,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2635 113),Z6030,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3602,Z7568,(R Z189 u76 76)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4746 u76 76),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z1917,(R (R Z5271 u20 20) u84 84),Z1917,Z1917⟩,⟨(R u63 Z2811 63),Z6462,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z354,Z3767,(R Z7696 u94 94),Z354⟩,⟨Z1301,(R (R (R Z4924 u20 20) u76 76) u84 84),Z1301,Z1301⟩,⟨(R (R u106 Z2187 106) u110 110),Z5539,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R Z3013 u124 124),Z6719,(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨Z581,(R Z4064 u76 76),Z581,Z581⟩,⟨Z1464,(R Z5046 u76 76),Z1464,Z1464⟩,⟨(R Z2475 u40 40),(R Z5777 u124 124),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R (R Z3228 u94 94) u110 110),Z6980,(R (R Z3228 u94 94) u110 110),(R (R Z3228 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3458,(R (R (R Z7258 u40 40) u82 82) u104 104),(R u1 Z37 1)⟩,⟨(R u79 Z786 79),(R Z4464 u124 124),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1799,(R (R Z5211 u20 20) u84 84),Z1799,Z1799⟩,⟨(R (R Z2698 u84 84) u124 124),(R (R Z6142 u40 40) u104 104),(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z227 65),Z3644,(R (R Z7615 u40 40) u104 104),(R u65 Z227 65)⟩,⟨(R u88 Z1165 88),(R (R Z4773 u20 20) u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z1944,(R (R Z5291 u20 20) u84 84),Z1944,Z1944⟩,⟨Z2860,Z6538,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z415 1),Z3823,(R Z7731 u94 94),(R u1 Z415 1)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z4966 u76 76),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2247,Z5578,Z2247,Z2247⟩,⟨Z3085,(R (R (R Z6757 u40 40) u82 82) u104 104),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4123 u20 20) u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1504,(R (R Z5065 u20 20) u84 84),Z1504,Z1504⟩,⟨(R u49 Z2524 49),Z5810,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3256 127),Z7034,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨Z88,Z3505,(R (R Z7325 u40 40) u104 104),Z88⟩,⟨(R (R Z887 u20 20) u22 22),Z4536,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1832,(R (R Z5229 u20 20) u84 84),Z1832,Z1832⟩,⟨(R u113 Z2745 113),(R (R (R Z6206 u40 40) u82 82) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z271 u22 22),Z3688,Z7646,(R Z271 u22 22)⟩,⟨Z1251,(R Z4836 u124 124),Z1251,Z1251⟩,⟨Z2003,Z5420,Z2003,Z2003⟩,⟨(R u49 Z2914 49),(R (R Z6602 u40 40) u104 104),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z480,Z3861,Z7767,Z480⟩,⟨Z1376,(R Z4997 u76 76),Z1376,Z1376⟩,⟨Z2338,Z5671,Z2338,Z2338⟩,⟨(R u63 Z3138 63),Z6846,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z689,(R (R Z4193 u20 20) u84 84),Z689,Z689⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5112,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2542 49),(R Z5860 u124 124),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3274 63),(R (R Z7123 u94 94) u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3564,(R (R Z7382 u40 40) u104 104),(R u65 Z130 65)⟩,⟨(R Z967 u84 84),Z4680,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1879,(R (R Z5249 u20 20) u84 84),Z1879,Z1879⟩,⟨Z2781,(R (R Z6322 u40 40) u104 104),Z2781,Z2781⟩⟩,⟨⟨Z300,Z3739,(R (R Z7672 u40 40) u104 104),Z300⟩,⟨Z1285,(R Z4903 u124 124),Z1285,Z1285⟩,⟨(R Z2108 u42 42),Z5512,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2965,(R (R Z6651 u40 40) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z517 15),Z3886,(R (R (R Z7819 u40 40) u104 104) u110 110),(R u15 Z517 15)⟩,⟨Z1406,(R Z5021 u76 76),Z1406,Z1406⟩,⟨Z2364,Z5726,Z2364,Z2364⟩,⟨Z3193,(R (R Z6906 u82 82) u94 94),Z3193,Z3193⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4219 u20 20) u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5146 u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2593 u82 82),Z5982,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3328,(R Z7168 u110 110),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3417,(R Z7237 u82 82),(R u65 Z23 65)⟩,⟨(R u79 Z757 79),(R Z4364 u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1765,Z5179,Z1765,Z1765⟩,⟨Z2652,(R (R Z6074 u40 40) u104 104),Z2652,Z2652⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3616,Z7575,(R (R Z193 u76 76) u84 84)⟩,⟨Z1129,(R (R Z4751 u20 20) u84 84),Z1129,Z1129⟩,⟨Z1922,(R (R (R Z5275 u20 20) u84 84) u124 124),Z1922,Z1922⟩,⟨(R u63 Z2824 63),(R Z6474 u108 108),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3793,(R (R (R Z7712 u40 40) u94 94) u104 104),(R (R Z378 u24 24) u40 40)⟩,⟨Z1305,(R (R (R Z4928 u20 20) u76 76) u84 84),Z1305,Z1305⟩,⟨Z2193,Z5548,Z2193,Z2193⟩,⟨(R u63 Z3024 63),(R Z6726 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z588,(R Z4080 u76 76),Z588,Z588⟩,⟨Z1471,(R Z5051 u76 76),Z1471,Z1471⟩,⟨(R Z2479 u40 40),Z5783,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3234 63),(R (R Z6987 u94 94) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3465,(R (R (R (R Z7273 u40 40) u82 82) u104 104) u108 108),(R u1 Z41 1)⟩,⟨(R u79 Z794 79),Z4480,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1812,(R (R Z5216 u20 20) u84 84),Z1812,Z1812⟩,⟨(R u49 Z2705 49),(R Z6151 u108 108),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3651,(R Z7633 u94 94),(R u65 Z238 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z4778 u20 20) u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z1957,(R (R (R Z5301 u20 20) u84 84) u124 124),Z1957,Z1957⟩,⟨(R (R Z2882 u24 24) u40 40),Z6546,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z437 65),Z3830,(R Z7743 u108 108),(R u65 Z437 65)⟩,⟨Z1343,(R Z4971 u76 76),Z1343,Z1343⟩,⟨Z2251,Z5585,Z2251,Z2251⟩,⟨Z3092,(R (R Z6811 u40 40) u104 104),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z657 79),Z4146,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1512,(R (R Z5070 u20 20) u84 84),Z1512,Z1512⟩,⟨(R u113 Z2528 113),(R Z5816 u124 124),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3261 127),(R (R Z7049 u82 82) u110 110),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3521,Z7341,(R u1 Z92 1)⟩,⟨Z935,Z4544,Z935,Z935⟩,⟨Z1847,(R (R (R Z5233 u20 20) u84 84) u124 124),Z1847,Z1847⟩,⟨Z2756,(R (R Z6214 u82 82) u108 108),Z2756,Z2756⟩⟩,⟨⟨Z277,Z3703,Z7650,Z277⟩,⟨Z1259,(R Z4857 u124 124),Z1259,Z1259⟩,⟨(R Z2024 u104 104),Z5454,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2930 49),(R (R Z6631 u40 40) u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z484 u42 42),Z3868,(R (R Z7780 u40 40) u104 104),(R Z484 u42 42)⟩,⟨Z1388,(R Z5004 u76 76),Z1388,Z1388⟩,⟨(R Z2343 u110 110),Z5704,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3153 127),(R (R Z6863 u40 40) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z693,(R (R Z4199 u20 20) u84 84),Z693,Z693⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5125 u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2546 49),(R Z5868 u124 124),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3298 127),(R (R Z7145 u40 40) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z148,Z3575,(R (R Z7427 u40 40) u104 104),Z148⟩,⟨(R Z1045 u22 22),(R Z4704 u124 124),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z1892,(R (R Z5257 u20 20) u84 84),Z1892,Z1892⟩,⟨(R u86 Z2789 86),Z6402,(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨(R u15 Z309 15),Z3746,(R Z7679 u108 108),(R u15 Z309 15)⟩,⟨Z1289,(R Z4909 u76 76),Z1289,Z1289⟩,⟨(R u106 Z2115 106),(R Z5519 u124 124),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z2987,Z6663,Z2987,Z2987⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z3981 u20 20) u84 84),(R (R (R Z7824 u40 40) u104 104) u108 108),(R u15 Z531 15)⟩,⟨(R Z1418 u20 20),(R Z5026 u76 76),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R Z2371 u42 42),(R Z5745 u124 124),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3197,(R Z6915 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4231 u20 20) u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5151,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2597 49),Z5994,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3352,(R (R Z7191 u82 82) u94 94),Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3375,(R (R (R Z7220 u40 40) u82 82) u104 104),(R u1 Z4 1)⟩,⟨(R u79 Z742 79),(R (R Z4241 u20 20) u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1733 u42 42),Z5156,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2621 113),(R Z6010 u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3589,(R (R Z7446 u40 40) u104 104),(R Z164 u20 20)⟩,⟨(R u86 Z1053 86),(R Z4733 u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1899,(R (R Z5263 u20 20) u84 84),Z1899,Z1899⟩,⟨Z2796,(R (R Z6423 u40 40) u104 104),Z2796,Z2796⟩⟩,⟨⟨(R u79 Z340 79),Z3759,Z7685,(R u79 Z340 79)⟩,⟨Z1294,(R Z4915 u76 76),Z1294,Z1294⟩,⟨(R u106 Z2171 106),Z5528,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u106 Z2997 106),(R Z6686 u108 108),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z557 79),Z4014,(R (R (R Z7829 u40 40) u104 104) u110 110),(R u79 Z557 79)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R Z5032 u76 76),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5752 u124 124),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3203,(R (R Z6964 u40 40) u104 104),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3437,(R (R (R Z7244 u82 82) u94 94) u110 110),(R u65 Z28 65)⟩,⟨(R u15 Z762 15),Z4406,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1787,Z5187,Z1787,Z1787⟩,⟨(R Z2671 u20 20),Z6098,(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R u1 Z206 1),Z3632,(R Z7587 u94 94),(R u1 Z206 1)⟩,⟨(R Z1153 u24 24),Z4764,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1931,(R (R Z5281 u20 20) u84 84),Z1931,Z1931⟩,⟨(R u127 Z2846 127),(R Z6494 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u88 Z393 88),Z3800,(R (R (R Z7717 u40 40) u94 94) u104 104),(R u88 Z393 88)⟩,⟨Z1311,(R (R (R Z4934 u20 20) u76 76) u84 84),Z1311,Z1311⟩,⟨Z2230,Z5555,Z2230,Z2230⟩,⟨(R u127 Z3056 127),Z6738,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4104 u76 76),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1494 u94 94),(R (R Z5058 u20 20) u84 84),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2510 49),(R Z5794 u124 124),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3247 63),(R (R (R Z7017 u40 40) u104 104) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3493,(R (R (R Z7283 u82 82) u108 108) u110 110),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4502,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1818,(R (R Z5221 u20 20) u84 84),Z1818,Z1818⟩,⟨(R u113 Z2731 113),(R Z6174 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z251,Z3671,(R (R Z7639 u94 94) u110 110),Z251⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z4783 u20 20) u84 84),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z1973 u104 104),(R (R Z5306 u20 20) u84 84),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u88 Z2889 88),Z6562,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z449 65),Z3845,(R (R Z7752 u40 40) u104 104),(R u65 Z449 65)⟩,⟨Z1363,(R (R Z4977 u76 76) u124 124),Z1363,Z1363⟩,⟨Z2262,Z5611,Z2262,Z2262⟩,⟨Z3097,(R Z6829 u94 94),Z3097,Z3097⟩⟩,⟨⟨Z671,Z4168,Z671,Z671⟩,⟨(R Z1522 u22 22),Z5104,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 Z2533 113),(R Z5830 u124 124),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3267 63),Z7106,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3540,(R (R Z7363 u40 40) u104 104),(R u65 Z116 65)⟩,⟨Z960,(R Z4584 u124 124),Z960,Z960⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z5242 u20 20) u84 84),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2770,(R Z6227 u82 82),Z2770,Z2770⟩⟩,⟨⟨Z288,Z3722,(R Z7662 u108 108),Z288⟩,⟨Z1267,(R Z4874 u124 124),Z1267,Z1267⟩,⟨Z2083,Z5484,Z2083,Z2083⟩,⟨(R u113 Z2947 113),(R (R (R Z6639 u40 40) u104 104) u110 110),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z502,Z3879,(R (R (R Z7798 u40 40) u104 104) u108 108),Z502⟩,⟨Z1394,(R Z5012 u76 76),Z1394,Z1394⟩,⟨Z2351,Z5716,Z2351,Z2351⟩,⟨(R u127 Z3165 127),(R (R Z6868 u40 40) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z708,(R (R Z4211 u20 20) u84 84),Z708,Z708⟩,⟨Z1629,(R Z5136 u124 124),Z1629,Z1629⟩,⟨(R u49 Z2551 49),(R Z5887 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3318,(R (R Z7155 u40 40) u104 104),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3392,(R Z7229 u82 82),(R u1 Z12 1)⟩,⟨(R u79 Z747 79),(R (R (R Z4246 u20 20) u84 84) u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1737 u42 42),(R Z5163 u124 124),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2632 113),Z6019,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z174,Z3596,(R (R Z7471 u40 40) u104 104),Z174⟩,⟨Z1064,(R Z4740 u76 76),Z1064,Z1064⟩,⟨Z1906,(R (R Z5267 u20 20) u84 84),Z1906,Z1906⟩,⟨Z2800,Z6442,Z2800,Z2800⟩⟩,⟨⟨(R u79 Z346 79),Z3763,(R (R Z7692 u94 94) u108 108),(R u79 Z346 79)⟩,⟨Z1298,(R Z4920 u76 76),Z1298,Z1298⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),Z5533,(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨Z3009,Z6710,Z3009,Z3009⟩⟩,⟨⟨Z576,(R (R (R Z4053 u20 20) u76 76) u84 84),(R (R Z7833 u108 108) u110 110),Z576⟩,⟨Z1452,(R Z5043 u76 76),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5759 u124 124),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3225 u94 94),(R Z6977 u108 108),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3454,(R (R (R Z7250 u40 40) u82 82) u104 104),(R u65 Z34 65)⟩,⟨(R u15 Z766 15),Z4428,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1796,(R (R Z5208 u20 20) u84 84),Z1796,Z1796⟩,⟨(R (R Z2695 u84 84) u124 124),Z6118,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z221 65),Z3639,(R (R Z7612 u40 40) u104 104),(R u65 Z221 65)⟩,⟨(R u88 Z1159 88),(R (R Z4770 u20 20) u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1941,(R (R Z5288 u20 20) u84 84),Z1941,Z1941⟩,⟨(R u127 Z2852 127),(R (R Z6514 u94 94) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z408 1),Z3814,(R (R Z7725 u94 94) u108 108),(R u1 Z408 1)⟩,⟨Z1324,(R Z4960 u76 76),Z1324,Z1324⟩,⟨(R Z2238 u108 108),Z5573,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3063 127),(R (R Z6753 u82 82) u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4116 u76 76) u124 124),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1499,(R (R Z5062 u20 20) u84 84),Z1499,Z1499⟩,⟨(R u49 Z2515 49),Z5806,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3252 127),(R (R Z7021 u40 40) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3500,(R Z7290 u82 82),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4520,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1826,(R (R Z5225 u20 20) u84 84),Z1826,Z1826⟩,⟨(R u113 Z2739 113),(R Z6194 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3683,Z7643,(R Z268 u22 22)⟩,⟨Z1236,Z4822,Z1236,Z1236⟩,⟨Z1977,(R (R (R Z5310 u20 20) u84 84) u124 124),Z1977,Z1977⟩,⟨(R u88 Z2903 88),(R (R Z6575 u40 40) u104 104),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z459,Z3854,(R Z7760 u108 108),Z459⟩,⟨Z1370,(R Z4982 u76 76),Z1370,Z1370⟩,⟨Z2300,Z5657,Z2300,Z2300⟩,⟨(R u63 Z3128 63),Z6839,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z681,Z4176,Z681,Z681⟩,⟨Z1553,Z5109,Z1553,Z1553⟩,⟨(R u113 Z2537 113),Z5857,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3271 63),(R Z7114 u110 110),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3557,(R (R (R Z7379 u40 40) u104 104) u110 110),(R u65 Z127 65)⟩,⟨(R Z964 u84 84),Z4620,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z5246 u20 20) u84 84),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R Z2777 u22 22),Z6302,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u86 Z292 86),Z3729,(R (R (R Z7669 u40 40) u104 104) u110 110),(R u86 Z292 86)⟩,⟨Z1280,Z4893,Z1280,Z1280⟩,⟨(R Z2104 u42 42),(R Z5504 u124 124),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2956 113),(R (R Z6646 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z506 u76 76),Z3883,(R (R Z7802 u40 40) u104 104),(R Z506 u76 76)⟩,⟨Z1400,(R Z5018 u76 76),Z1400,Z1400⟩,⟨Z2358,Z5721,Z2358,Z2358⟩,⟨Z3182,(R (R Z6894 u40 40) u104 104),Z3182,Z3182⟩⟩,⟨⟨(R (R Z721 u94 94) u110 110),(R (R Z4216 u20 20) u84 84),(R (R Z721 u94 94) u110 110),(R (R Z721 u94 94) u110 110)⟩,⟨(R u88 Z1650 88),Z5142,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2572 113),(R Z5962 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3324,(R (R Z7163 u108 108) u110 110),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3399,(R (R Z7234 u82 82) u110 110),(R u65 Z20 65)⟩,⟨(R u79 Z751 79),(R (R Z4251 u20 20) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u106 Z1753 106),Z5168,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2636 113),Z6054,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3613,(R (R Z7571 u40 40) u104 104),(R Z190 u84 84)⟩,⟨(R u86 Z1112 86),(R Z4747 u76 76),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z1918,(R (R Z5272 u20 20) u84 84),Z1918,Z1918⟩,⟨(R u63 Z2814 63),(R (R Z6466 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z375 u40 40),Z3769,(R (R (R Z7698 u40 40) u94 94) u104 104),(R Z375 u40 40)⟩,⟨Z1302,(R (R (R Z4925 u20 20) u76 76) u84 84),Z1302,Z1302⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),(R Z5540 u124 124),(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨Z3018,(R Z6720 u94 94),Z3018,Z3018⟩⟩,⟨⟨Z585,(R Z4068 u76 76),Z585,Z585⟩,⟨Z1465,(R Z5047 u76 76),Z1465,Z1465⟩,⟨(R Z2476 u40 40),Z5779,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R (R Z3229 u94 94) u110 110),Z6981,(R (R Z3229 u94 94) u110 110),(R (R Z3229 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3460,(R (R Z7260 u82 82) u108 108),(R u1 Z38 1)⟩,⟨(R u79 Z787 79),Z4470,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1800,(R (R Z5212 u20 20) u84 84),Z1800,Z1800⟩,⟨(R (R Z2699 u84 84) u124 124),(R (R Z6143 u40 40) u104 104),(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3645,(R (R Z7617 u40 40) u104 104),(R u65 Z232 65)⟩,⟨Z1168,(R (R Z4774 u20 20) u84 84),Z1168,Z1168⟩,⟨(R Z1946 u40 40),(R (R Z5298 u20 20) u84 84),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2870,(R (R Z6541 u40 40) u104 104),Z2870,Z2870⟩⟩,⟨⟨(R u1 Z421 1),Z3826,(R (R Z7734 u40 40) u104 104),(R u1 Z421 1)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z4968 u76 76),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2248,Z5580,Z2248,Z2248⟩,⟨Z3086,(R (R Z6759 u82 82) u108 108),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z647 79),Z4134,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1506,(R (R Z5067 u20 20) u84 84),Z1506,Z1506⟩,⟨(R u113 Z2525 113),(R Z5812 u124 124),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3257 127),(R (R Z7042 u82 82) u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3506,Z7333,(R u1 Z89 1)⟩,⟨(R Z888 u20 20),Z4538,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1833,(R (R Z5230 u20 20) u84 84),Z1833,Z1833⟩,⟨Z2750,(R (R (R Z6207 u40 40) u82 82) u104 104),Z2750,Z2750⟩⟩,⟨⟨(R Z272 u22 22),Z3697,(R Z7647 u108 108),(R Z272 u22 22)⟩,⟨Z1254,Z4850,Z1254,Z1254⟩,⟨Z2015,Z5422,Z2015,Z2015⟩,⟨(R u49 Z2920 49),(R (R Z6603 u40 40) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z481 u42 42),Z3863,(R (R (R Z7777 u40 40) u104 104) u108 108),(R Z481 u42 42)⟩,⟨Z1377,(R Z5001 u76 76),Z1377,Z1377⟩,⟨Z2339,Z5676,Z2339,Z2339⟩,⟨(R u63 Z3140 63),(R (R Z6849 u40 40) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z690,(R (R Z4194 u20 20) u84 84),Z690,Z690⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5114,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2543 49),(R Z5862 u124 124),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3292 127),(R Z7127 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z139,Z3566,(R Z7412 u94 94),Z139⟩,⟨Z969,(R Z4688 u124 124),Z969,Z969⟩,⟨Z1880,(R (R Z5254 u20 20) u84 84),Z1880,Z1880⟩,⟨(R u86 Z2783 86),(R (R Z6323 u40 40) u104 104),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u15 Z302 15),Z3741,(R Z7673 u108 108),(R u15 Z302 15)⟩,⟨Z1286,(R (R (R Z4904 u20 20) u76 76) u84 84),Z1286,Z1286⟩,⟨(R u106 Z2110 106),Z5516,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2966,(R Z6654 u108 108),Z2966,Z2966⟩⟩,⟨⟨(R u15 Z518 15),Z3903,(R (R Z7820 u40 40) u104 104),(R u15 Z518 15)⟩,⟨Z1407,(R Z5023 u76 76),Z1407,Z1407⟩,⟨Z2368,(R Z5730 u124 124),Z2368,Z2368⟩,⟨Z3194,(R (R (R Z6910 u40 40) u82 82) u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4222 u20 20) u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5147,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2594,(R Z5986 u94 94),Z2594,Z2594⟩,⟨Z3335,(R Z7176 u82 82),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3418,(R (R Z7238 u82 82) u94 94),(R u65 Z24 65)⟩,⟨Z758,Z4374,Z758,Z758⟩,⟨Z1770,(R Z5181 u124 124),Z1770,Z1770⟩,⟨Z2658,(R (R Z6075 u40 40) u104 104),Z2658,Z2658⟩⟩,⟨⟨Z194,Z3617,Z7577,Z194⟩,⟨Z1141,Z4754,Z1141,Z1141⟩,⟨Z1923,(R (R Z5276 u20 20) u84 84),Z1923,Z1923⟩,⟨(R u63 Z2826 63),(R Z6478 u110 110),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3794,(R (R (R (R Z7713 u40 40) u94 94) u104 104) u108 108),(R (R Z379 u24 24) u40 40)⟩,⟨Z1306,(R (R (R Z4929 u20 20) u76 76) u84 84),Z1306,Z1306⟩,⟨Z2204,Z5550,Z2204,Z2204⟩,⟨(R u63 Z3025 63),(R Z6727 u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z589,(R Z4084 u76 76),Z589,Z589⟩,⟨Z1490,(R (R Z5052 u76 76) u124 124),Z1490,Z1490⟩,⟨(R (R (R Z2501 u104 104) u108 108) u110 110),(R Z5784 u124 124),(R (R (R Z2501 u104 104) u108 108) u110 110),(R (R (R Z2501 u104 104) u108 108) u110 110)⟩,⟨(R u63 Z3237 63),(R (R Z6994 u40 40) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3467,(R (R (R (R Z7274 u40 40) u82 82) u104 104) u110 110),(R u1 Z42 1)⟩,⟨(R Z810 u76 76),Z4482,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1813,(R (R Z5217 u20 20) u84 84),Z1813,Z1813⟩,⟨(R u49 Z2706 49),Z6158,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3661,(R Z7635 u94 94),(R u65 Z239 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z4779 u20 20) u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z1960,(R (R Z5302 u20 20) u84 84),Z1960,Z1960⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6550 u108 108),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z440 65),Z3831,(R (R Z7748 u40 40) u104 104),(R u65 Z440 65)⟩,⟨Z1345,(R Z4973 u76 76),Z1345,Z1345⟩,⟨Z2252,Z5589,Z2252,Z2252⟩,⟨Z3093,Z6819,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z658 79),Z4148,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1513,(R (R (R Z5071 u20 20) u84 84) u124 124),Z1513,Z1513⟩,⟨(R u113 Z2529 113),Z5823,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3263 127),(R (R Z7061 u40 40) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3522,(R Z7344 u94 94),(R u1 Z100 1)⟩,⟨(R Z938 u20 20),(R Z4548 u124 124),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1848,(R (R Z5234 u20 20) u84 84),Z1848,Z1848⟩,⟨Z2761,(R (R Z6218 u82 82) u110 110),Z2761,Z2761⟩⟩,⟨⟨(R u86 Z281 86),Z3704,Z7651,(R u86 Z281 86)⟩,⟨Z1260,Z4858,Z1260,Z1260⟩,⟨(R Z2025 u104 104),Z5458,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2932 49),(R (R (R Z6634 u40 40) u104 104) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z485 u42 42),Z3873,(R (R Z7781 u40 40) u104 104),(R Z485 u42 42)⟩,⟨Z1389,(R Z5007 u76 76),Z1389,Z1389⟩,⟨(R Z2344 u110 110),(R Z5707 u124 124),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3154 127),(R (R (R Z6864 u40 40) u104 104) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z694,(R (R Z4202 u20 20) u84 84),Z694,Z694⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5127,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2547 49),(R Z5869 u124 124),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3299 127),(R Z7147 u108 108),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨Z152,Z3577,(R Z7429 u108 108),Z152⟩,⟨(R Z1046 u22 22),Z4708,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1893,(R (R Z5258 u20 20) u84 84),Z1893,Z1893⟩,⟨(R u86 Z2792 86),(R Z6406 u94 94),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u15 Z320 15),Z3747,(R Z7680 u108 108),(R u15 Z320 15)⟩,⟨Z1290,(R Z4910 u76 76),Z1290,Z1290⟩,⟨(R u106 Z2116 106),Z5522,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z2988 u42 42),Z6670,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z3982 u20 20) u84 84),(R (R (R Z7825 u40 40) u104 104) u108 108),(R u79 Z550 79)⟩,⟨Z1421,(R (R Z5027 u76 76) u124 124),Z1421,Z1421⟩,⟨(R Z2373 u42 42),Z5746,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨Z3198,(R (R Z6925 u40 40) u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4234 u20 20) u84 84),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5152,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2598 49),Z5998,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3353,(R Z7194 u82 82),Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3376,(R Z7226 u82 82),(R u1 Z5 1)⟩,⟨(R u79 Z743 79),(R (R Z4242 u20 20) u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1734 u42 42),Z5159,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2622 113),(R Z6011 u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3591,(R (R Z7461 u40 40) u104 104),(R Z165 u20 20)⟩,⟨(R u86 Z1057 86),(R (R (R Z4734 u20 20) u76 76) u84 84),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z1900,(R (R Z5264 u20 20) u84 84),Z1900,Z1900⟩,⟨(R u86 Z2797 86),(R Z6430 u108 108),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u79 Z341 79),Z3760,Z7687,(R u79 Z341 79)⟩,⟨Z1295,(R Z4916 u76 76),Z1295,Z1295⟩,⟨(R u106 Z2172 106),Z5529,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2998,(R Z6698 u110 110),Z2998,Z2998⟩⟩,⟨⟨(R Z562 u76 76),Z4016,(R (R Z7830 u40 40) u104 104),(R Z562 u76 76)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R Z5034 u76 76) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5756,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3208,(R Z6971 u94 94),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3439,(R (R Z7245 u82 82) u94 94),(R u65 Z29 65)⟩,⟨(R u15 Z763 15),Z4410,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1788,(R Z5188 u124 124),Z1788,Z1788⟩,⟨Z2679,(R Z6102 u82 82),Z2679,Z2679⟩⟩,⟨⟨(R u1 Z207 1),Z3633,(R (R Z7590 u40 40) u104 104),(R u1 Z207 1)⟩,⟨(R Z1154 u24 24),(R Z4766 u124 124),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1932,(R (R Z5282 u20 20) u84 84),Z1932,Z1932⟩,⟨(R u127 Z2847 127),(R Z6498 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u88 Z396 88),Z3810,(R (R Z7718 u94 94) u108 108),(R u88 Z396 88)⟩,⟨Z1312,(R (R (R (R Z4935 u20 20) u76 76) u84 84) u124 124),Z1312,Z1312⟩,⟨Z2235,Z5556,Z2235,Z2235⟩,⟨(R u127 Z3057 127),(R (R Z6741 u40 40) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4106 u76 76),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1495 u94 94),(R (R Z5059 u20 20) u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2511 49),Z5803,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3248 127),(R (R (R Z7018 u40 40) u104 104) u110 110),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3495,(R (R Z7284 u82 82) u108 108),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4508 u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1820,(R (R Z5222 u20 20) u84 84),Z1820,Z1820⟩,⟨(R u113 Z2732 113),(R Z6182 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z258,Z3672,(R Z7640 u94 94),Z258⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4815,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R (R Z1974 u104 104) u110 110),(R (R Z5307 u20 20) u84 84),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u88 Z2892 88),Z6566,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u65 Z450 65),Z3847,(R (R Z7753 u40 40) u104 104),(R u65 Z450 65)⟩,⟨Z1364,(R Z4978 u76 76),Z1364,Z1364⟩,⟨(R Z2263 u42 42),(R Z5623 u124 124),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3124,(R (R (R Z6832 u40 40) u94 94) u104 104),Z3124,Z3124⟩⟩,⟨⟨Z676,Z4170,Z676,Z676⟩,⟨(R Z1524 u22 22),Z5105,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u113 Z2534 113),(R Z5833 u124 124),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3268 63),(R Z7107 u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3542,(R (R Z7370 u40 40) u104 104),(R u65 Z117 65)⟩,⟨Z961,Z4604,Z961,Z961⟩,⟨(R Z1867 u104 104),(R (R Z5243 u20 20) u84 84),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2774,(R Z6230 u82 82),Z2774,Z2774⟩⟩,⟨⟨(R u86 Z289 86),Z3724,(R Z7663 u110 110),(R u86 Z289 86)⟩,⟨Z1268,Z4889,Z1268,Z1268⟩,⟨Z2095,(R Z5486 u124 124),Z2095,Z2095⟩,⟨(R u113 Z2952 113),(R (R Z6641 u40 40) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u106 Z503 106),Z3880,(R (R (R Z7799 u40 40) u104 104) u110 110),(R u106 Z503 106)⟩,⟨Z1395,(R Z5015 u76 76),Z1395,Z1395⟩,⟨Z2352,Z5717,Z2352,Z2352⟩,⟨(R u127 Z3166 127),(R Z6875 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z4212 u20 20) u84 84),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1630 u24 24),Z5137,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2568 113),Z5943,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3319,(R (R Z7156 u40 40) u104 104),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3393,(R (R (R Z7231 u40 40) u82 82) u104 104),(R u1 Z14 1)⟩,⟨(R u79 Z748 79),(R (R (R Z4247 u20 20) u84 84) u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u106 Z1749 106),Z5164,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2633 113),Z6022,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z180,Z3598,(R (R Z7479 u108 108) u110 110),Z180⟩,⟨Z1075,(R Z4742 u76 76),Z1075,Z1075⟩,⟨Z1911,(R (R Z5268 u20 20) u84 84),Z1911,Z1911⟩,⟨Z2806,(R Z6450 u94 94),Z2806,Z2806⟩⟩,⟨⟨Z349,Z3764,(R (R Z7693 u94 94) u110 110),Z349⟩,⟨Z1299,(R (R (R Z4922 u20 20) u76 76) u84 84),Z1299,Z1299⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),Z5537,(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R u106 Z3010 106),Z6713,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z579,(R (R (R Z4054 u20 20) u76 76) u84 84),(R (R Z7844 u108 108) u110 110),Z579⟩,⟨Z1455,(R Z5044 u76 76),Z1455,Z1455⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5760,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R (R Z3226 u94 94) u110 110),(R Z6978 u110 110),(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨Z35,Z3455,(R Z7254 u82 82),Z35⟩,⟨(R u15 Z767 15),Z4454,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1797,(R (R Z5209 u20 20) u84 84),Z1797,Z1797⟩,⟨(R Z2696 u84 84),(R Z6126 u94 94),(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R u65 Z225 65),Z3641,(R (R (R Z7613 u40 40) u104 104) u108 108),(R u65 Z225 65)⟩,⟨(R u88 Z1161 88),(R (R Z4771 u20 20) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1942,(R (R Z5289 u20 20) u84 84),Z1942,Z1942⟩,⟨Z2855,(R Z6522 u94 94),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z411 1),Z3816,(R (R Z7726 u94 94) u108 108),(R u1 Z411 1)⟩,⟨Z1330,(R Z4962 u76 76),Z1330,Z1330⟩,⟨(R Z2240 u108 108),Z5574,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3068 u124 124),(R Z6754 u82 82),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4121 u20 20) u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1501,(R (R Z5063 u20 20) u84 84),Z1501,Z1501⟩,⟨(R u49 Z2518 49),Z5807,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3253 127),(R (R Z7027 u108 108) u110 110),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3501,(R Z7291 u82 82),(R u65 Z70 65)⟩,⟨(R (R Z885 u20 20) u22 22),Z4524,(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1827,(R (R Z5226 u20 20) u84 84),Z1827,Z1827⟩,⟨(R u113 Z2743 113),(R Z6198 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z269,Z3684,Z7644,Z269⟩,⟨Z1239,Z4825,Z1239,Z1239⟩,⟨(R Z2001 u40 40),(R (R Z5311 u20 20) u84 84),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2906 u104 104),Z6590,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z460,Z3858,(R Z7761 u108 108),Z460⟩,⟨Z1371,(R (R Z4989 u76 76) u124 124),Z1371,Z1371⟩,⟨Z2318,Z5659,Z2318,Z2318⟩,⟨(R u63 Z3136 63),(R (R Z6841 u40 40) u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z683,Z4186,Z683,Z683⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5110,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2540 113),(R Z5858 u124 124),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3272 63),(R Z7118 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3559,(R (R Z7380 u40 40) u104 104),(R u65 Z128 65)⟩,⟨(R Z965 u84 84),Z4636,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1871,(R (R Z5247 u20 20) u84 84),Z1871,Z1871⟩,⟨(R Z2778 u22 22),Z6310,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u86 Z293 86),Z3733,(R (R Z7670 u40 40) u104 104),(R u86 Z293 86)⟩,⟨Z1282,(R Z4896 u124 124),Z1282,Z1282⟩,⟨(R Z2105 u42 42),Z5510,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2958 113),(R (R Z6647 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z512,Z3884,(R Z7810 u108 108),Z512⟩,⟨Z1401,(R (R Z5019 u76 76) u124 124),Z1401,Z1401⟩,⟨Z2362,(R Z5723 u124 124),Z2362,Z2362⟩,⟨Z3184,(R Z6896 u108 108),Z3184,Z3184⟩⟩,⟨⟨(R (R Z722 u94 94) u110 110),(R (R Z4217 u20 20) u84 84),(R (R Z722 u94 94) u110 110),(R (R Z722 u94 94) u110 110)⟩,⟨(R Z1655 u94 94),Z5143,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2573 113),(R Z5963 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3325,(R Z7165 u108 108),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3412,(R Z7235 u82 82),(R u65 Z21 65)⟩,⟨(R u79 Z752 79),Z4328,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u106 Z1756 106),(R Z5170 u124 124),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2645,Z6062,Z2645,Z2645⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3614,(R Z7573 u108 108),(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z4749 u76 76) u124 124),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z1919,(R (R Z5273 u20 20) u84 84),Z1919,Z1919⟩,⟨(R u63 Z2815 63),(R (R Z6467 u40 40) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3773,(R (R (R Z7705 u40 40) u94 94) u104 104),(R (R Z376 u24 24) u40 40)⟩,⟨Z1303,(R (R (R Z4926 u20 20) u76 76) u84 84),Z1303,Z1303⟩,⟨Z2189,Z5543,Z2189,Z2189⟩,⟨(R u63 Z3019 63),Z6721,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z586,(R Z4072 u76 76),Z586,Z586⟩,⟨Z1467,(R (R Z5049 u76 76) u124 124),Z1467,Z1467⟩,⟨Z2477,(R Z5781 u124 124),Z2477,Z2477⟩,⟨(R u63 Z3232 63),(R Z6982 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3463,(R (R (R Z7265 u40 40) u82 82) u104 104),(R u1 Z39 1)⟩,⟨(R u79 Z788 79),Z4472,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1808,(R (R Z5213 u20 20) u84 84),Z1808,Z1808⟩,⟨Z2700,Z6146,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z233 65),Z3647,(R Z7618 u108 108),(R u65 Z233 65)⟩,⟨Z1181,(R (R Z4775 u20 20) u84 84),Z1181,Z1181⟩,⟨(R Z1948 u40 40),(R (R Z5299 u20 20) u84 84),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2880 u40 40),(R (R Z6542 u40 40) u104 104),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u1 Z426 1),Z3828,(R Z7736 u108 108),(R u1 Z426 1)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z4969 u76 76),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2249,Z5581,Z2249,Z2249⟩,⟨Z3087,(R (R Z6772 u40 40) u104 104),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z648 79),Z4136,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1507,(R (R Z5068 u20 20) u84 84),Z1507,Z1507⟩,⟨(R u113 Z2526 113),Z5813,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3259 127),(R Z7043 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3517,(R (R Z7336 u40 40) u104 104),(R u1 Z90 1)⟩,⟨(R Z889 u22 22),Z4540,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1834,(R (R Z5231 u20 20) u84 84),Z1834,Z1834⟩,⟨Z2753,(R Z6210 u82 82),Z2753,Z2753⟩⟩,⟨⟨(R Z273 u22 22),Z3699,(R Z7648 u110 110),(R Z273 u22 22)⟩,⟨Z1256,Z4853,Z1256,Z1256⟩,⟨Z2016,Z5426,Z2016,Z2016⟩,⟨(R u49 Z2921 49),Z6618,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z482 u42 42),Z3864,(R (R (R Z7778 u40 40) u104 104) u110 110),(R Z482 u42 42)⟩,⟨Z1381,(R Z5002 u76 76),Z1381,Z1381⟩,⟨Z2341,Z5679,Z2341,Z2341⟩,⟨(R u127 Z3151 127),(R Z6851 u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z691,(R (R Z4195 u20 20) u84 84),Z691,Z691⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5116,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2544 49),(R Z5864 u124 124),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3293 127),(R (R Z7130 u40 40) u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z141,Z3572,(R Z7423 u94 94),Z141⟩,⟨Z1023,Z4692,Z1023,Z1023⟩,⟨Z1885,(R (R Z5255 u20 20) u84 84),Z1885,Z1885⟩,⟨Z2787,Z6338,Z2787,Z2787⟩⟩,⟨⟨(R u15 Z305 15),Z3742,Z7676,(R u15 Z305 15)⟩,⟨Z1287,(R Z4907 u76 76),Z1287,Z1287⟩,⟨(R u106 Z2112 106),Z5517,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z2978,(R Z6655 u108 108),Z2978,Z2978⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z3907 u20 20) u84 84),(R (R Z7822 u40 40) u104 104),(R u15 Z519 15)⟩,⟨Z1410,(R Z5024 u76 76),Z1410,Z1410⟩,⟨(R Z2369 u42 42),Z5738,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3195,(R (R Z6912 u82 82) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4229 u20 20) u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5148,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2595 49),Z5990,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3341,(R (R (R Z7181 u40 40) u82 82) u104 104),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3420,(R (R Z7240 u82 82) u94 94),(R u65 Z25 65)⟩,⟨(R u15 Z759 15),Z4376,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1782,Z5183,Z1782,Z1782⟩,⟨Z2664,Z6078,Z2664,Z2664⟩⟩,⟨⟨(R u1 Z199 1),Z3618,(R (R (R Z7581 u40 40) u94 94) u104 104),(R u1 Z199 1)⟩,⟨Z1142,Z4757,Z1142,Z1142⟩,⟨Z1924,(R (R Z5277 u20 20) u84 84),Z1924,Z1924⟩,⟨(R u127 Z2834 127),Z6482,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u88 Z382 88),Z3795,(R (R (R (R Z7714 u40 40) u94 94) u104 104) u110 110),(R u88 Z382 88)⟩,⟨Z1307,(R (R (R Z4931 u20 20) u76 76) u84 84),Z1307,Z1307⟩,⟨Z2212,Z5551,Z2212,Z2212⟩,⟨(R u63 Z3031 63),Z6729,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z590,(R Z4092 u76 76),Z590,Z590⟩,⟨Z1491,(R Z5053 u76 76),Z1491,Z1491⟩,⟨(R (R (R Z2502 u104 104) u108 108) u110 110),Z5785,(R (R (R Z2502 u104 104) u108 108) u110 110),(R (R (R Z2502 u104 104) u108 108) u110 110)⟩,⟨(R u63 Z3238 63),(R (R Z7002 u40 40) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3488,(R (R (R Z7275 u40 40) u82 82) u104 104),(R u1 Z43 1)⟩,⟨Z811,Z4494,Z811,Z811⟩,⟨Z1814,(R (R Z5218 u20 20) u84 84),Z1814,Z1814⟩,⟨(R u49 Z2707 49),Z6159,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z244,Z3663,(R (R (R Z7636 u40 40) u94 94) u104 104),Z244⟩,⟨(R u88 Z1216 88),(R (R Z4780 u20 20) u84 84),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z1969,(R (R Z5303 u20 20) u84 84),Z1969,Z1969⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6551 u108 108),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z441 65),Z3832,(R (R (R Z7749 u40 40) u104 104) u108 108),(R u65 Z441 65)⟩,⟨Z1355,(R Z4974 u76 76),Z1355,Z1355⟩,⟨Z2259,Z5598,Z2259,Z2259⟩,⟨Z3094,(R (R Z6822 u40 40) u104 104),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z659 79),Z4154,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1516,(R (R Z5072 u20 20) u84 84),Z1516,Z1516⟩,⟨(R u113 Z2530 113),Z5824,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3264,(R (R Z7075 u40 40) u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3524,(R (R (R Z7346 u40 40) u94 94) u104 104),(R u1 Z103 1)⟩,⟨(R Z939 u20 20),Z4550,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1854,(R (R Z5236 u20 20) u84 84),Z1854,Z1854⟩,⟨Z2764,(R Z6222 u82 82),Z2764,Z2764⟩⟩,⟨⟨(R u86 Z283 86),Z3706,(R (R Z7653 u40 40) u104 104),(R u86 Z283 86)⟩,⟨Z1262,Z4859,Z1262,Z1262⟩,⟨(R Z2027 u104 104),(R Z5462 u124 124),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2940 113),(R (R (R Z6635 u40 40) u104 104) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z491,Z3874,(R (R Z7787 u108 108) u110 110),Z491⟩,⟨Z1390,(R Z5008 u76 76),Z1390,Z1390⟩,⟨(R Z2345 u110 110),Z5713,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3162 127),(R (R (R Z6865 u40 40) u104 104) u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z695,(R (R Z4206 u20 20) u84 84),Z695,Z695⟩,⟨Z1606,Z5128,Z1606,Z1606⟩,⟨(R u49 Z2548 49),Z5870,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3300 127),(R (R Z7152 u40 40) u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨Z159,Z3578,(R Z7434 u94 94),Z159⟩,⟨(R Z1048 u22 22),(R Z4716 u124 124),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1894,(R (R Z5259 u20 20) u84 84),Z1894,Z1894⟩,⟨Z2793,Z6410,Z2793,Z2793⟩⟩,⟨⟨(R u79 Z328 79),Z3749,(R Z7681 u108 108),(R u79 Z328 79)⟩,⟨Z1291,(R Z4911 u76 76),Z1291,Z1291⟩,⟨Z2128,Z5523,Z2128,Z2128⟩,⟨(R Z2989 u42 42),(R (R Z6674 u108 108) u110 110),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z3983 u20 20) u84 84),(R (R (R Z7826 u40 40) u104 104) u108 108),(R u79 Z551 79)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5028 u76 76),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R Z2374 u42 42),Z5747,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨Z3199,Z6934,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4237 u20 20) u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5153,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2607 49),(R (R Z6002 u40 40) u104 104),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3357,(R (R (R Z7195 u40 40) u82 82) u104 104),Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3378,(R (R Z7227 u82 82) u94 94),(R u1 Z8 1)⟩,⟨(R u79 Z744 79),(R (R Z4243 u20 20) u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1735,Z5160,Z1735,Z1735⟩,⟨(R u113 Z2623 113),(R Z6014 u110 110),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R Z166 u20 20),Z3593,(R (R (R Z7469 u40 40) u104 104) u108 108),(R Z166 u20 20)⟩,⟨(R u86 Z1058 86),(R Z4737 u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1901,(R (R Z5265 u20 20) u84 84),Z1901,Z1901⟩,⟨(R u86 Z2798 86),(R Z6434 u110 110),(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨(R u79 Z343 79),Z3761,(R Z7689 u94 94),(R u79 Z343 79)⟩,⟨Z1296,(R Z4917 u76 76),Z1296,Z1296⟩,⟨(R u106 Z2182 106),Z5531,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u106 Z3001 106),Z6702,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z567,Z4034,(R (R Z7831 u40 40) u104 104),Z567⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R Z5035 u76 76),(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5757,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3214,Z6972,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3451,(R (R Z7246 u82 82) u94 94),(R u65 Z30 65)⟩,⟨(R u15 Z764 15),Z4420,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1789,Z5189,Z1789,Z1789⟩,⟨Z2685,(R Z6103 u82 82),Z2685,Z2685⟩⟩,⟨⟨(R u1 Z211 1),Z3635,(R (R Z7598 u40 40) u104 104),(R u1 Z211 1)⟩,⟨(R u88 Z1156 88),Z4767,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1933,(R (R (R Z5283 u20 20) u84 84) u124 124),Z1933,Z1933⟩,⟨(R u127 Z2849 127),(R (R (R Z6506 u40 40) u94 94) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z401 u104 104),Z3811,(R (R (R Z7723 u94 94) u108 108) u110 110),(R Z401 u104 104)⟩,⟨Z1317,(R (R (R Z4936 u20 20) u76 76) u84 84),Z1317,Z1317⟩,⟨(R Z2236 u108 108),Z5558,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3061 127),(R Z6744 u110 110),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4108 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1496 u94 94),(R (R Z5060 u20 20) u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2512 49),Z5804,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3249 127),(R (R Z7019 u40 40) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3496,(R (R Z7285 u82 82) u108 108),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4510,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1821,(R (R Z5223 u20 20) u84 84),Z1821,Z1821⟩,⟨(R u113 Z2733 113),(R Z6186 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z260,Z3680,(R Z7641 u94 94),Z260⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4816,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z1975 u110 110),(R (R (R Z5308 u20 20) u84 84) u124 124),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u88 Z2898 88),Z6570,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u65 Z452 65),Z3848,(R Z7754 u108 108),(R u65 Z452 65)⟩,⟨Z1366,(R Z4980 u76 76),Z1366,Z1366⟩,⟨(R Z2264 u42 42),Z5653,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u63 Z3125 63),(R (R Z6835 u94 94) u110 110),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z679,Z4172,Z679,Z679⟩,⟨(R Z1525 u22 22),Z5106,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2535 113),(R Z5837 u124 124),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3269 63),Z7108,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3543,(R (R Z7377 u40 40) u104 104),(R u65 Z118 65)⟩,⟨Z962,Z4608,Z962,Z962⟩,⟨(R Z1868 u108 108),(R (R Z5244 u20 20) u84 84),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2775 u22 22),(R (R Z6266 u40 40) u104 104),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u86 Z290 86),Z3725,(R (R Z7667 u40 40) u104 104),(R u86 Z290 86)⟩,⟨Z1273,Z4890,Z1273,Z1273⟩,⟨Z2096,Z5495,Z2096,Z2096⟩,⟨(R u113 Z2953 113),(R (R Z6642 u40 40) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u106 Z504 106),Z3881,(R (R Z7800 u40 40) u104 104),(R u106 Z504 106)⟩,⟨Z1397,(R Z5016 u76 76),Z1397,Z1397⟩,⟨Z2356,Z5719,Z2356,Z2356⟩,⟨Z3175,(R Z6884 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R Z719 u110 110),(R (R Z4213 u20 20) u84 84),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R Z1631 u24 24),Z5138,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2569 113),Z5954,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3320,(R (R Z7157 u40 40) u104 104),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3395,(R Z7232 u82 82),(R u1 Z18 1)⟩,⟨(R u79 Z749 79),(R (R Z4249 u20 20) u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1751,Z5166,Z1751,Z1751⟩,⟨(R u113 Z2634 113),Z6026,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3601,(R Z7567 u94 94),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4745 u76 76),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z1912,(R (R Z5269 u20 20) u84 84),Z1912,Z1912⟩,⟨(R u63 Z2808 63),Z6454,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z353,Z3765,(R Z7695 u94 94),Z353⟩,⟨Z1300,(R (R (R Z4923 u20 20) u76 76) u84 84),Z1300,Z1300⟩,⟨(R (R u106 Z2186 106) u108 108),Z5538,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u106 Z3011 106),(R Z6714 u82 82),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z580,(R (R (R Z4055 u20 20) u76 76) u84 84),Z580,Z580⟩,⟨Z1456,(R (R Z5045 u76 76) u124 124),Z1456,Z1456⟩,⟨Z2454,Z5775,Z2454,Z2454⟩,⟨(R (R Z3227 u94 94) u110 110),Z6979,(R (R Z3227 u94 94) u110 110),(R (R Z3227 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3456,(R Z7255 u82 82),(R u1 Z36 1)⟩,⟨(R u15 Z768 15),Z4458,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1798,(R (R Z5210 u20 20) u84 84),Z1798,Z1798⟩,⟨(R (R Z2697 u84 84) u124 124),Z6130,(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z226 65),Z3642,(R (R (R Z7614 u40 40) u104 104) u110 110),(R u65 Z226 65)⟩,⟨(R u88 Z1162 88),(R (R Z4772 u20 20) u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1943,(R (R (R Z5290 u20 20) u84 84) u124 124),Z1943,Z1943⟩,⟨Z2859,Z6534,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z414 1),Z3817,(R (R Z7728 u94 94) u110 110),(R u1 Z414 1)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z4964 u76 76) u124 124),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2241,Z5577,Z2241,Z2241⟩,⟨Z3073,(R Z6755 u82 82),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4122 u20 20) u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1503,(R (R Z5064 u20 20) u84 84),Z1503,Z1503⟩,⟨(R u49 Z2519 49),(R Z5809 u124 124),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3254 127),(R Z7029 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3503,(R Z7292 u82 82),(R Z87 u82 82)⟩,⟨(R (R Z886 u20 20) u22 22),Z4532,(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z1828,(R (R Z5227 u20 20) u84 84),Z1828,Z1828⟩,⟨(R u113 Z2744 113),(R Z6202 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3686,(R (R Z7645 u40 40) u104 104),(R Z270 u22 22)⟩,⟨Z1242,Z4827,Z1242,Z1242⟩,⟨(R Z2002 u40 40),(R (R (R Z5312 u20 20) u84 84) u124 124),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2912,Z6598,Z2912,Z2912⟩⟩,⟨⟨Z471,Z3860,Z7766,Z471⟩,⟨Z1375,(R Z4991 u76 76),Z1375,Z1375⟩,⟨Z2319,(R Z5661 u124 124),Z2319,Z2319⟩,⟨(R u63 Z3137 63),(R Z6843 u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z688,Z4188,Z688,Z688⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5111,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2541,Z5859,Z2541,Z2541⟩,⟨(R u63 Z3273 63),(R (R (R Z7121 u40 40) u94 94) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3563,(R (R Z7381 u40 40) u104 104),(R u65 Z129 65)⟩,⟨(R Z966 u84 84),(R Z4644 u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1873,(R (R Z5248 u20 20) u84 84),Z1873,Z1873⟩,⟨(R Z2779 u22 22),Z6314,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨Z295,Z3735,(R (R Z7671 u40 40) u104 104),Z295⟩,⟨Z1283,(R Z4899 u124 124),Z1283,Z1283⟩,⟨(R Z2107 u42 42),Z5511,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2961,(R (R Z6650 u40 40) u104 104),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z513 15),Z3885,(R (R (R Z7818 u40 40) u104 104) u108 108),(R u15 Z513 15)⟩,⟨Z1404,(R Z5020 u76 76),Z1404,Z1404⟩,⟨Z2363,Z5724,Z2363,Z2363⟩,⟨Z3186,(R Z6905 u82 82),Z3186,Z3186⟩⟩,⟨⟨(R (R Z723 u94 94) u110 110),(R (R Z4218 u20 20) u84 84),(R (R Z723 u94 94) u110 110),(R (R Z723 u94 94) u110 110)⟩,⟨Z1659,Z5144,Z1659,Z1659⟩,⟨(R u113 Z2575 113),Z5978,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3326,(R Z7166 u108 108),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3413,(R Z7236 u82 82),(R u65 Z22 65)⟩,⟨(R u79 Z754 79),Z4336,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1761,Z5178,Z1761,Z1761⟩,⟨Z2647,Z6066,Z2647,Z2647⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3615,(R Z7574 u110 110),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R Z4750 u76 76),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z1920,(R (R Z5274 u20 20) u84 84),Z1920,Z1920⟩,⟨(R u63 Z2821 63),Z6470,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3774,(R (R Z7707 u94 94) u108 108),(R (R Z377 u24 24) u40 40)⟩,⟨Z1304,(R (R (R Z4927 u20 20) u76 76) u84 84),Z1304,Z1304⟩,⟨Z2191,Z5545,Z2191,Z2191⟩,⟨(R u63 Z3023 63),(R (R Z6724 u40 40) u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z587,(R Z4076 u76 76),Z587,Z587⟩,⟨Z1470,(R Z5050 u76 76),Z1470,Z1470⟩,⟨(R Z2478 u40 40),Z5782,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3233 63),(R (R (R Z6985 u40 40) u94 94) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3464,(R (R (R Z7272 u40 40) u82 82) u104 104),(R u1 Z40 1)⟩,⟨(R u79 Z793 79),Z4478,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1809,(R (R Z5214 u20 20) u84 84),Z1809,Z1809⟩,⟨(R u49 Z2701 49),(R Z6150 u108 108),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3649,(R (R Z7623 u108 108) u110 110),(R u65 Z237 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z4776 u20 20) u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z1956,(R (R Z5300 u20 20) u84 84),Z1956,Z1956⟩,⟨(R Z2881 u24 24),(R (R Z6543 u40 40) u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z434 65),Z3829,(R (R Z7741 u40 40) u104 104),(R u65 Z434 65)⟩,⟨Z1341,(R Z4970 u76 76),Z1341,Z1341⟩,⟨Z2250,Z5583,Z2250,Z2250⟩,⟨Z3091,(R (R Z6786 u40 40) u104 104),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z656 79),Z4142,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1510,(R (R Z5069 u20 20) u84 84),Z1510,Z1510⟩,⟨(R u113 Z2527 113),(R Z5814 u124 124),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3260 127),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3519,(R Z7339 u110 110),(R u1 Z91 1)⟩,⟨Z917,Z4542,Z917,Z917⟩,⟨Z1838,(R (R Z5232 u20 20) u84 84),Z1838,Z1838⟩,⟨Z2755,(R Z6211 u82 82),Z2755,Z2755⟩⟩,⟨⟨(R u86 Z276 86),Z3701,Z7649,(R u86 Z276 86)⟩,⟨Z1257,Z4855,Z1257,Z1257⟩,⟨Z2022,Z5427,Z2022,Z2022⟩,⟨(R u49 Z2927 49),Z6626,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z483 u42 42),Z3866,(R (R Z7779 u40 40) u104 104),(R Z483 u42 42)⟩,⟨Z1382,(R Z5003 u76 76),Z1382,Z1382⟩,⟨(R Z2342 u110 110),Z5698,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3152 127),(R (R Z6856 u40 40) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z692,(R (R Z4197 u20 20) u84 84),Z692,Z692⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5123,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2545 49),Z5865,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3294 127),(R (R Z7138 u40 40) u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨Z146,Z3574,Z7424,Z146⟩,⟨Z1038,Z4696,Z1038,Z1038⟩,⟨Z1886,(R (R (R Z5256 u20 20) u84 84) u124 124),Z1886,Z1886⟩,⟨(R u86 Z2788 86),Z6346,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u15 Z308 15),Z3745,(R (R Z7678 u108 108) u110 110),(R u15 Z308 15)⟩,⟨Z1288,(R Z4908 u76 76),Z1288,Z1288⟩,⟨(R u106 Z2113 106),Z5518,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R Z2986 u42 42),Z6662,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u15 Z524 15),Z3978,(R (R (R (R Z7823 u40 40) u104 104) u108 108) u110 110),(R u15 Z524 15)⟩,⟨Z1413,(R Z5025 u76 76),Z1413,Z1413⟩,⟨(R Z2370 u42 42),Z5743,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3196,(R Z6914 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4230 u20 20) u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5149,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2596 49),Z5991,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3351,(R Z7190 u82 82),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3432,(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),(R u65 Z26 65)⟩,⟨(R u15 Z760 15),Z4388,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1783,(R Z5185 u124 124),Z1783,Z1783⟩,⟨(R Z2669 u20 20),(R Z6082 u108 108),(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u1 Z200 1),Z3619,(R (R Z7583 u94 94) u108 108),(R u1 Z200 1)⟩,⟨(R Z1150 u24 24),Z4758,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z1929,(R (R Z5279 u20 20) u84 84),Z1929,Z1929⟩,⟨(R u127 Z2837 127),Z6486,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u88 Z385 88),Z3797,(R (R (R Z7715 u40 40) u94 94) u104 104),(R u88 Z385 88)⟩,⟨Z1308,(R (R (R Z4932 u20 20) u76 76) u84 84),Z1308,Z1308⟩,⟨Z2214,Z5553,Z2214,Z2214⟩,⟨(R u63 Z3036 63),(R Z6731 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z591,(R Z4098 u76 76),Z591,Z591⟩,⟨Z1492,(R (R Z5054 u76 76) u124 124),Z1492,Z1492⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z5788 u124 124),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u63 Z3241 63),(R (R Z7009 u40 40) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3489,(R (R (R Z7276 u40 40) u82 82) u104 104),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4498,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1815,(R (R Z5219 u20 20) u84 84),Z1815,Z1815⟩,⟨(R u49 Z2719 49),Z6162,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z247,Z3665,(R Z7637 u94 94),Z247⟩,⟨(R u88 Z1217 88),(R (R Z4781 u20 20) u84 84),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R (R Z1971 u104 104) u110 110),(R (R Z5304 u20 20) u84 84),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6554 u110 110),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z446 65),Z3842,(R (R (R Z7750 u40 40) u104 104) u110 110),(R u65 Z446 65)⟩,⟨Z1356,(R Z4975 u76 76),Z1356,Z1356⟩,⟨Z2260,Z5599,Z2260,Z2260⟩,⟨Z3095,(R Z6824 u108 108),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z660 79),Z4156,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1519,Z5094,Z1519,Z1519⟩,⟨(R u113 Z2531 113),(R Z5826 u124 124),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3265 63),(R Z7096 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3536,(R Z7351 u94 94),(R u1 Z104 1)⟩,⟨(R Z940 u20 20),Z4552,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1860,(R (R Z5237 u20 20) u84 84),Z1860,Z1860⟩,⟨Z2765,(R Z6223 u82 82),Z2765,Z2765⟩⟩,⟨⟨(R u86 Z285 86),Z3716,Z7658,(R u86 Z285 86)⟩,⟨Z1264,(R Z4866 u124 124),Z1264,Z1264⟩,⟨(R Z2028 u104 104),Z5464,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2943 113),(R (R (R Z6636 u40 40) u104 104) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u106 Z492 106),Z3875,(R Z7788 u108 108),(R u106 Z492 106)⟩,⟨Z1392,(R (R Z5010 u76 76) u124 124),Z1392,Z1392⟩,⟨Z2347,Z5714,Z2347,Z2347⟩,⟨(R u127 Z3163 127),(R (R Z6866 u40 40) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z697,(R (R Z4209 u20 20) u84 84),Z697,Z697⟩,⟨(R Z1627 u24 24),Z5129,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2549 49),(R Z5871 u124 124),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R Z3316 u124 124),(R (R (R Z7153 u40 40) u104 104) u108 108),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3579,(R (R (R Z7437 u40 40) u94 94) u104 104),(R Z162 u20 20)⟩,⟨(R u86 Z1051 86),Z4720,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1896,(R (R Z5260 u20 20) u84 84),Z1896,Z1896⟩,⟨(R u86 Z2794 86),Z6414,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u79 Z331 79),Z3756,(R Z7683 u110 110),(R u79 Z331 79)⟩,⟨Z1292,(R Z4912 u76 76),Z1292,Z1292⟩,⟨Z2135,Z5524,Z2135,Z2135⟩,⟨(R Z2990 u42 42),(R Z6678 u108 108),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z555 79),Z4002,(R (R (R Z7827 u40 40) u104 104) u110 110),(R u79 Z555 79)⟩,⟨(R (R Z1442 u84 84) u124 124),(R Z5030 u76 76),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5748 u124 124),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3200,(R (R Z6939 u40 40) u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4238 u20 20) u84 84),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5154,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2609 49),(R (R Z6003 u40 40) u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3359,(R Z7215 u82 82),Z3359,Z3359⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39494 ok39494)
